"""群典 · 精简版（标签版）

在原插件（conFess233/astrbot_plugin_iconic_quotes）基础上精简而来。

* ``入典 标签``     —— 引用一条消息（文字 / 图片 / QQ 表情 / 商城表情 / 合并转发）收录进当前会话；**必须带分类**
* ``爆典 [标签]``   —— 从本会话（或指定标签里）随机发一条
* ``目录``          —— 列出本会话所有分类及各自条数
* ``/删除``         —— 引用机器人发出的典，删除这条典
* ``典功能``        —— 列出全部操作说明
* ``改分类 旧 新``  —— 分类改名（目标已存在时提示改用合并）
* ``并分类 目标 源`` —— 把源分类并入目标分类
* ``目标 源合并``    —— 同上，目标在前（兼容 ``并分类``）
* ``删分类 名字``   —— 删除整个分类

没有默认分类，``入典`` 不带分类会被拒绝。
``典来`` 作为 ``爆典`` 的别名保留。

设计要点：
* **按会话隔离**：数据主键是 ``event.unified_msg_origin``，一个群/一个私聊各一份文件，互不相通。
* **标签分类**：每条典带一个 ``tag`` 字段，同一条消息可以同时存在于不同标签下（去重按标签）。
* **默认全部会话可用**：只有配置里拉黑（``blocked_sessions``）的会话才不理。
* 图片按内容 SHA-256 落盘去重；QQ 图片 URL 有时效，所以必须下载到本地。
* **聊天截图**：文字/图文消息渲染成「头像 + 昵称 + 气泡」的 PNG；纯图片消息直接保存原图。
* **引用删除**：爆典由插件直接调用 OneBot 发出并记录 message_id，引用那条消息发 /删除 即可删库。
* JSON 原子写入（临时文件 + os.replace），同一会话一把 asyncio 锁。
"""

from __future__ import annotations

import asyncio
import base64
import hashlib
import io
import json
import os
import random
import re
import uuid
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import httpx

try:  # 聊天截图用；缺 Pillow 时自动退回纯文本收录
    from PIL import Image as PILImage
    from PIL import ImageDraw, ImageFont, ImageOps
except ImportError:  # pragma: no cover
    PILImage = ImageDraw = ImageFont = ImageOps = None  # type: ignore[assignment]

from astrbot.api import AstrBotConfig, logger
from astrbot.api.event import AstrMessageEvent, filter
from astrbot.api.message_components import At, Face, Image, Node, Nodes, Plain, Reply
from astrbot.api.star import Context, Star, register
from astrbot.core.utils.astrbot_path import get_astrbot_plugin_data_path

try:  # 合并转发组件在部分版本里叫 Forward
    from astrbot.api.message_components import Forward
except ImportError:  # pragma: no cover
    Forward = None  # type: ignore[assignment]

PLUGIN_NAME = "astrbot_plugin_iconic_quotes"
DATA_ROOT = Path(get_astrbot_plugin_data_path()) / PLUGIN_NAME
SESS_DIR = DATA_ROOT / "sessions"
IMG_DIR = DATA_ROOT / "images"
OUT_FILE = DATA_ROOT / "outgoing.json"

# 由插件自己通过 OneBot API 发出、已经无需再交给框架发送的标记
_HANDLED = object()

TZ = timezone(timedelta(hours=8))
SCHEMA_VERSION = 2

# 合并转发的节点上限，超了 QQ 大概率拒收
MAX_FORWARD_NODES = 99


# --------------------------------------------------------------------------- #
# 小工具
# --------------------------------------------------------------------------- #
def _now_str() -> str:
    return datetime.now(TZ).strftime("%Y-%m-%d %H:%M")


def _safe_name(session_key: str) -> str:
    return re.sub(r"[^0-9A-Za-z_.\-]", "_", session_key)[:120]


def _is_forward(component: Any) -> bool:
    if Forward is not None and isinstance(component, Forward):
        return True
    return type(component).__name__.lower() == "forward"


def _fingerprint(parts: list[dict], forward: list[dict] | None) -> str:
    blob = json.dumps(
        {"p": parts, "f": forward or []}, ensure_ascii=False, sort_keys=True
    )
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


def _sniff_ext(data: bytes, content_type: str = "") -> str:
    if data[:3] == b"\xff\xd8\xff":
        return "jpg"
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "png"
    if data[:6] in (b"GIF87a", b"GIF89a"):
        return "gif"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "webp"
    ct = (content_type or "").lower()
    for key, ext in (("jpeg", "jpg"), ("png", "png"), ("gif", "gif"), ("webp", "webp")):
        if key in ct:
            return ext
    return "jpg"


def _iter_images(record: dict):
    for part in record.get("parts") or []:
        if part.get("t") == "image" and part.get("f"):
            yield part["f"]
    for child in record.get("forward") or []:
        for part in child.get("parts") or []:
            if part.get("t") == "image" and part.get("f"):
                yield part["f"]


# --------------------------------------------------------------------------- #
@register(
    PLUGIN_NAME,
    "local",
    "群典：入典 / 爆典 / 分类管理（按会话隔离，精简版）",
    "2.7.0",
)
class IconicQuotesPlugin(Star):
    def __init__(
        self,
        context: Context,
        config: AstrBotConfig | dict[str, Any] | None = None,
    ) -> None:
        super().__init__(context, config)
        try:
            self.config: dict[str, Any] = dict(config or {})  # type: ignore[arg-type]
        except Exception:  # noqa: BLE001 - 配置对象不可转 dict 时退回空配置
            self.config = {}
        SESS_DIR.mkdir(parents=True, exist_ok=True)
        IMG_DIR.mkdir(parents=True, exist_ok=True)
        self._locks: dict[str, asyncio.Lock] = {}
        # 记录每个会话/分类上一次抽到的典，避免连续重复
        self._last_pick: dict[str, str] = {}
        # 记录「爆典」发出的消息 id -> 典的 id，供引用删除使用
        self._out_lock = asyncio.Lock()

    # ---------------- 配置 ----------------
    def _cfg(self, key: str, default: Any) -> Any:
        value = self.config.get(key, default)
        if value is None:
            return default
        if isinstance(value, str) and not value.strip():
            return default
        return value

    def _kw(self, key: str, default: str) -> str:
        value = str(self._cfg(key, default)).strip()
        return value or default

    def _kw_list(self, key: str, default: str) -> list[str]:
        """关键词字段支持逗号分隔的多个别名。"""
        raw = str(self._cfg(key, default)).replace("，", ",")
        items = [x.strip() for x in raw.split(",") if x.strip()]
        return items or [default]

    @staticmethod
    def _item_tag(item: dict) -> str:
        """取一条典的标签；老数据没有 tag 字段时为空（会被当作旧未分类数据）。"""
        return str(item.get("tag") or "").strip()

    @staticmethod
    def _clean_tag(raw: str) -> str:
        """标签只留单行，最长 20 字。"""
        return " ".join(str(raw or "").split())[:20]

    # 紧跟指令、但其实是普通语气的字，用来避免「典来了」被当成「爆典 + 标签 了」
    _TAG_STOP_CHARS = "了的是吧啊吗呢我你他她它们这那就还都也又"

    def _split_command(
        self, text: str, keywords: list[str]
    ) -> tuple[str | None, str]:
        """把 ``入典 梗`` 拆成 (``入典``, ``梗``)。

        * 指令单独出现：无标签
        * 指令 + 空格 / 全角空格 + 标签：标签
        * 指令直接接标签（``入典梗``）：也认，但后面紧跟虚词或太长时不认，
          避免把「典来了」「入典了这个」这类普通句子误判成指令。
        """
        for kw in sorted(keywords, key=len, reverse=True):
            if not text.startswith(kw):
                continue
            tail = text[len(kw):]
            rest = tail.strip()
            if not rest:
                return kw, ""
            if tail[:1] in (" ", "\u3000", "\t"):
                return kw, self._clean_tag(rest)
            if rest[0] in self._TAG_STOP_CHARS or len(rest) > 10:
                continue
            return kw, self._clean_tag(rest)
        return None, ""

    @staticmethod
    def _split_arrow(rest: str) -> tuple[str, str] | None:
        for sep in ("->", "→", "=>", "⇒"):
            if sep in rest:
                left, right = rest.split(sep, 1)
                return left.strip(), right.strip()
        return None

    def _parse_tag_pair(self, rest: str) -> tuple[str, str] | None:
        """解析「第一个分类 第二个分类」；分类名含空格时用「A -> B」。"""
        arrow = self._split_arrow(rest)
        if arrow is not None:
            first, second = arrow
            return (first, second) if first and second else None
        tokens = rest.split()
        if len(tokens) != 2:
            return None
        first, second = tokens
        return (first, second) if first and second else None

    def _parse_merge_suffix(self, text: str) -> tuple[str, str] | None:
        """解析「目标分类 源分类合并」，返回 (目标, 源)。"""
        if not text.endswith("合并"):
            return None
        body = text[: -len("合并")].strip()
        if not body:
            return None
        arrow = self._split_arrow(body)
        if arrow is not None:
            target, source = arrow
            return (target, source) if target and source else None
        tokens = body.split()
        if len(tokens) != 2:
            return None
        target, source = tokens
        return (target, source) if target and source else None

    def _parse_command_tail(
        self, text: str, keywords: list[str]
    ) -> tuple[bool, str]:
        """解析「指令 [参数]」，返回 (是否匹配, 参数)。"""
        for kw in sorted(keywords, key=len, reverse=True):
            if not text.startswith(kw):
                continue
            tail = text[len(kw):]
            if not tail:
                return True, ""
            if tail[:1].isspace():
                return True, tail.strip()
        return False, ""

    def _match_manage_command(
        self, text: str, keywords: list[str]
    ) -> tuple[str | None, str]:
        """匹配分类管理指令；指令后必须是空白或直接结束。"""
        for kw in sorted(keywords, key=len, reverse=True):
            if not text.startswith(kw):
                continue
            tail = text[len(kw):]
            if not tail:
                return kw, ""
            if tail[:1].isspace():
                return kw, tail.strip()
        return None, ""

    def _lock(self, session_key: str) -> asyncio.Lock:
        lock = self._locks.get(session_key)
        if lock is None:
            lock = asyncio.Lock()
            self._locks[session_key] = lock
        return lock

    # ---------------- 存储 ----------------
    def _sess_file(self, session_key: str) -> Path:
        return SESS_DIR / f"{_safe_name(session_key)}.json"

    def _load(self, session_key: str) -> dict[str, Any]:
        path = self._sess_file(session_key)
        if not path.exists():
            return {"session": session_key, "version": SCHEMA_VERSION, "items": []}
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(data, dict) or not isinstance(data.get("items"), list):
                raise ValueError("结构异常")
            data.setdefault("session", session_key)
            return data
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 读取 %s 失败，按空处理：%s", path.name, exc)
            return {"session": session_key, "version": SCHEMA_VERSION, "items": []}

    def _save(self, session_key: str, data: dict[str, Any]) -> None:
        path = self._sess_file(session_key)
        tmp = path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
        os.replace(tmp, path)

    def _img_path(self, name: str) -> Path:
        return IMG_DIR / name

    def _move_items_tag(
        self, items: list[dict], source_tags: set[str], target_tag: str
    ) -> tuple[int, int, set[str]]:
        """把 source_tags 里的典移到 target_tag。

        开启去重时，目标分类里已有同样内容（同 fp）的源记录会被丢掉，
        返回 (移动条数, 丢弃的重复条数, 被丢记录引用的图片名)。
        """
        dedup = bool(self._cfg("dedup", True))
        seen: set[str] = set()
        if dedup:
            for item in items:
                if self._item_tag(item) == target_tag and item.get("fp"):
                    seen.add(str(item["fp"]))

        kept: list[dict] = []
        moved = 0
        skipped = 0
        removed_images: set[str] = set()
        for item in items:
            if self._item_tag(item) not in source_tags:
                kept.append(item)
                continue
            fp = str(item.get("fp") or "")
            if dedup and fp and fp in seen:
                skipped += 1
                removed_images.update(_iter_images(item))
                continue
            moved += 1
            item["tag"] = target_tag
            if dedup and fp:
                seen.add(fp)
            kept.append(item)

        if moved or skipped:
            items[:] = kept
        return moved, skipped, removed_images

    def _referenced_images(self) -> set[str]:
        """扫描所有会话文件，拿到仍被任何一条典引用的图片文件名。"""
        alive: set[str] = set()
        for path in SESS_DIR.glob("*.json"):
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:  # noqa: BLE001
                continue
            if not isinstance(data, dict):
                continue
            for record in data.get("items") or []:
                if isinstance(record, dict):
                    alive.update(_iter_images(record))
        return alive

    def _prune_images(self, candidates: set[str]) -> None:
        """只删除已经没有任何会话引用的图片，避免误删别的群在用的图。"""
        if not candidates:
            return
        alive = self._referenced_images()
        for name in candidates:
            if name in alive:
                continue
            try:
                self._img_path(name).unlink(missing_ok=True)
            except Exception:  # noqa: BLE001
                pass

    # ---------------- 爆典消息 -> 典 的映射 ----------------
    def _load_outgoing(self) -> dict[str, Any]:
        if not OUT_FILE.exists():
            return {"version": 1, "sessions": {}}
        try:
            data = json.loads(OUT_FILE.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 读取 outgoing.json 失败，按空处理：%s", exc)
            return {"version": 1, "sessions": {}}
        if not isinstance(data, dict) or not isinstance(data.get("sessions"), dict):
            return {"version": 1, "sessions": {}}
        return data

    def _save_outgoing(self, data: dict[str, Any]) -> None:
        tmp = OUT_FILE.with_suffix(".json.tmp")
        tmp.write_text(
            json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8"
        )
        os.replace(tmp, OUT_FILE)

    async def _remember_sent(
        self, session_key: str, message_id: str | None, record_id: str
    ) -> None:
        if not message_id or not record_id:
            return
        async with self._out_lock:
            data = self._load_outgoing()
            sessions = data.setdefault("sessions", {})
            if not isinstance(sessions, dict):
                sessions = {}
                data["sessions"] = sessions
            mapping = sessions.get(session_key)
            if not isinstance(mapping, dict):
                mapping = {}
                sessions[session_key] = mapping
            mapping[str(message_id)] = {
                "record_id": str(record_id),
                "ts": datetime.now(TZ).isoformat(timespec="seconds"),
            }
            # 每个会话只保留最近 2000 条，防止映射文件无限增长
            if len(mapping) > 2000:
                ordered = sorted(
                    mapping.items(), key=lambda kv: str(kv[1].get("ts", ""))
                )
                for key, _ in ordered[:-2000]:
                    mapping.pop(key, None)
            self._save_outgoing(data)

    async def _lookup_sent(self, session_key: str, message_id: str) -> str | None:
        if not message_id:
            return None
        data = self._load_outgoing()
        mapping = (data.get("sessions") or {}).get(session_key)
        if not isinstance(mapping, dict):
            return None
        entry = mapping.get(str(message_id))
        if isinstance(entry, dict):
            return str(entry.get("record_id") or "") or None
        if isinstance(entry, str):
            return entry or None
        return None

    async def _forget_sent(self, session_key: str, message_id: str) -> None:
        """撤回了某条消息后，把它的发送映射也删掉。"""
        if not message_id:
            return
        async with self._out_lock:
            data = self._load_outgoing()
            sessions = data.get("sessions") or {}
            mapping = sessions.get(session_key)
            if isinstance(mapping, dict) and str(message_id) in mapping:
                mapping.pop(str(message_id), None)
                if not mapping:
                    sessions.pop(session_key, None)
                data["sessions"] = sessions
                self._save_outgoing(data)

    def _all_record_ids(self) -> set[str]:
        ids: set[str] = set()
        for path in SESS_DIR.glob("*.json"):
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:  # noqa: BLE001
                continue
            if not isinstance(data, dict):
                continue
            for record in data.get("items") or []:
                if isinstance(record, dict) and record.get("id"):
                    ids.add(str(record["id"]))
        return ids

    async def _prune_outgoing(self) -> None:
        """删掉已经不存在的典对应的消息映射。"""
        alive = self._all_record_ids()
        async with self._out_lock:
            data = self._load_outgoing()
            sessions = data.get("sessions") or {}
            changed = False
            for session_key, mapping in list(sessions.items()):
                if not isinstance(mapping, dict):
                    continue
                for message_id, entry in list(mapping.items()):
                    record_id = (
                        entry.get("record_id")
                        if isinstance(entry, dict)
                        else entry
                    )
                    if str(record_id or "") not in alive:
                        mapping.pop(message_id, None)
                        changed = True
                if not mapping:
                    sessions.pop(session_key, None)
                    changed = True
            if changed:
                data["sessions"] = sessions
                self._save_outgoing(data)

    # ---------------- 图片落盘 ----------------
    async def _store_image(self, source: str) -> str | None:
        """把图片存到本地，返回 ``<sha256>.<ext>``；失败返回 None。"""
        source = str(source or "").strip()
        if not source:
            return None
        limit = max(1, int(self._cfg("max_image_mb", 20))) * 1024 * 1024
        try:
            data: bytes | None = None
            local = Path(source)
            if local.is_file():  # NapCat 有时直接给本地路径
                if local.stat().st_size > limit:
                    logger.info("[群典] 图片超过上限，跳过")
                    return None
                data = local.read_bytes()
            elif re.match(r"^https?://", source):
                async with httpx.AsyncClient(
                    timeout=30, follow_redirects=True
                ) as client:
                    resp = await client.get(source)
                    if resp.status_code != 200:
                        logger.info("[群典] 图片下载失败：HTTP %s", resp.status_code)
                        return None
                    data = resp.content
            else:
                return None

            if not data or len(data) > limit:
                return None
            digest = hashlib.sha256(data).hexdigest()
            ext = _sniff_ext(data)
            target = self._img_path(f"{digest}.{ext}")
            if not target.exists():
                target.write_bytes(data)
            return target.name
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 图片处理失败：%s", exc)
            return None

    # ---------------- 聊天截图 ----------------
    CARD_FONT_CANDIDATES = (
        "wqy-microhei.ttc",
        "/usr/share/fonts/wqy-microhei/wqy-microhei.ttc",
        "/usr/share/fonts/truetype/wqy/wqy-microhei.ttc",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    )

    def _card_font(self, size: int):
        if ImageFont is None:
            return None
        raw = str(self._cfg("card_font", "wqy-microhei.ttc"))
        for name in (raw, *self.CARD_FONT_CANDIDATES):
            path = Path(name)
            if not path.is_absolute():
                path = Path(__file__).with_name(name)
            if not path.exists():
                continue
            try:
                return ImageFont.truetype(str(path), size)
            except Exception:  # noqa: BLE001
                continue
        return None

    async def _fetch_avatar(self, uin: str) -> bytes | None:
        uin = str(uin or "").strip()
        if not uin.isdigit():
            return None
        url = f"https://q1.qlogo.cn/g?b=qq&nk={uin}&s=100"
        try:
            async with httpx.AsyncClient(timeout=8, follow_redirects=True) as client:
                resp = await client.get(url)
                if resp.status_code == 200 and resp.content:
                    return resp.content
        except Exception as exc:  # noqa: BLE001
            logger.debug("[群典] 头像下载失败 %s：%s", uin, exc)
        return None

    @staticmethod
    def _wrap_text(text: str, font, max_w: float) -> list[str]:
        lines: list[str] = []
        for raw in text.splitlines() or [""]:
            if not raw:
                lines.append("")
                continue
            cur = ""
            for ch in raw:
                if not cur or font.getlength(cur + ch) <= max_w:
                    cur += ch
                else:
                    lines.append(cur)
                    cur = ch
            lines.append(cur)
        return lines or [""]

    async def _render_card(
        self, author_id: str, author_name: str, parts: list[dict]
    ) -> str | None:
        """把一条消息渲染成「头像 + 昵称 + 气泡」的聊天截图，返回文件名。

        这样收录下来的是图片而不是纯文本，转发/展示时更像原聊天记录。
        """
        if PILImage is None:
            return None

        texts: list[str] = []
        image_names: list[str] = []
        for part in parts or []:
            kind = part.get("t")
            if kind == "text":
                texts.append(str(part.get("v") or ""))
            elif kind == "face":
                texts.append("[表情]")
            elif kind == "image":
                name = str(part.get("f") or "")
                if name:
                    image_names.append(name)
        body = "".join(texts).strip()
        if not body and not image_names:
            return None

        scale = 3
        font = self._card_font(17 * scale)
        name_font = self._card_font(12 * scale)
        if font is None:
            logger.warning("[群典] 找不到中文字体，跳过聊天截图")
            return None

        max_text_w = 380 * scale
        line_h = int(24 * scale)
        lines = self._wrap_text(body, font, max_text_w) if body else []
        text_w = max((font.getlength(line) for line in lines), default=0)

        photos = []
        for name in image_names[:3]:
            path = self._img_path(name)
            if not path.exists():
                continue
            try:
                im = PILImage.open(path)
                im = ImageOps.exif_transpose(im).convert("RGB")
                if im.width > 200 * scale:
                    new_h = int(im.height * (200 * scale) / im.width)
                    im = im.resize((200 * scale, new_h))
                photos.append(im)
            except Exception:  # noqa: BLE001
                continue

        pad = 14 * scale
        avatar_sz = 42 * scale
        gap = 10 * scale
        name_h = int(16 * scale)
        name_gap = 6 * scale
        bpad_x = 14 * scale
        bpad_y = 11 * scale
        photo_w = max((p.width for p in photos), default=0)
        inner_w = max(text_w, photo_w, 30 * scale)
        bubble_w = int(inner_w + bpad_x * 2)
        text_h = len(lines) * line_h
        photo_h = sum(p.height for p in photos) + max(0, len(photos) - 1) * 8 * scale
        bubble_h = int(bpad_y * 2 + text_h + (photo_h + 10 * scale if photos else 0))

        width = int(pad + avatar_sz + gap + bubble_w + pad)
        height = int(pad + name_h + name_gap + bubble_h + pad)
        canvas = PILImage.new("RGB", (max(width, 120), max(height, 60)), (242, 243, 245))
        draw = ImageDraw.Draw(canvas)

        bubble_x = pad + avatar_sz + gap
        bubble_y = pad + name_h + name_gap

        # 头像（下载失败时画一个带首字的灰色圆）
        avatar = await self._fetch_avatar(author_id)
        if avatar:
            try:
                av = PILImage.open(io.BytesIO(avatar)).convert("RGB")
                av = ImageOps.fit(av, (avatar_sz, avatar_sz), PILImage.LANCZOS)
                mask = PILImage.new("L", (avatar_sz, avatar_sz), 0)
                ImageDraw.Draw(mask).ellipse(
                    (0, 0, avatar_sz - 1, avatar_sz - 1), fill=255
                )
                canvas.paste(av, (pad, pad), mask)
            except Exception:  # noqa: BLE001
                avatar = None
        if not avatar:
            draw.ellipse(
                (pad, pad, pad + avatar_sz - 1, pad + avatar_sz - 1),
                fill=(208, 212, 218),
            )
            if name_font is not None and author_name:
                ch = author_name.strip()[:1] or "?"
                bb = name_font.getbbox(ch)
                tw, th = bb[2] - bb[0], bb[3] - bb[1]
                draw.text(
                    (pad + (avatar_sz - tw) / 2, pad + (avatar_sz - th) / 2 - bb[1]),
                    ch,
                    font=name_font,
                    fill=(255, 255, 255),
                )

        # 昵称
        if name_font is not None:
            draw.text(
                (bubble_x, pad),
                (author_name or author_id or "未知")[:24],
                font=name_font,
                fill=(138, 143, 153),
            )

        # 气泡
        draw.rounded_rectangle(
            (bubble_x, bubble_y, bubble_x + bubble_w, bubble_y + bubble_h),
            radius=14 * scale,
            fill=(255, 255, 255),
            outline=(229, 230, 235),
            width=max(1, scale),
        )

        ty = bubble_y + bpad_y
        for line in lines:
            if line:
                draw.text((bubble_x + bpad_x, ty), line, font=font, fill=(26, 26, 26))
            ty += line_h

        if photos:
            py = bubble_y + bpad_y + text_h + (10 * scale if body else 0)
            for im in photos:
                canvas.paste(im, (int(bubble_x + bpad_x), int(py)))
                py += im.height + 8 * scale

        canvas = canvas.resize(
            (max(1, width // scale), max(1, height // scale)), PILImage.LANCZOS
        )

        digest = hashlib.sha256(
            json.dumps(
                {"a": author_id, "n": author_name, "t": body, "i": image_names},
                ensure_ascii=False,
                sort_keys=True,
            ).encode("utf-8")
        ).hexdigest()
        filename = f"card_{digest[:24]}.png"
        target = self._img_path(filename)
        if not target.exists():
            buf = io.BytesIO()
            canvas.save(buf, format="PNG", optimize=True)
            target.write_bytes(buf.getvalue())
        return filename

    # ---------------- 消息解析 ----------------
    async def _parts_from_chain(
        self, chain: list[Any], bot: Any
    ) -> tuple[list[dict], list[dict] | None]:
        parts: list[dict] = []
        forward: list[dict] | None = None
        for comp in chain:
            if isinstance(comp, Plain):
                text = comp.text or ""
                if text.strip():
                    parts.append({"t": "text", "v": text})
            elif isinstance(comp, Face):
                parts.append({"t": "face", "v": str(getattr(comp, "id", "") or "")})
            elif isinstance(comp, Image):
                name = await self._store_image(
                    str(getattr(comp, "url", "") or getattr(comp, "file", "") or "")
                )
                if name:
                    parts.append({"t": "image", "f": name})
            elif isinstance(comp, At):
                label = getattr(comp, "name", "") or getattr(comp, "qq", "")
                if label:
                    parts.append({"t": "text", "v": f"@{label} "})
            elif _is_forward(comp):
                forward = await self._fetch_forward(
                    str(getattr(comp, "id", "") or ""), bot
                )
            # 语音 / 视频 / 文件 等不收录
        return parts, forward

    async def _segments_to_parts(
        self, segments: Any, bot: Any
    ) -> tuple[list[dict], list[dict] | None]:
        """OneBot 消息段数组 -> (parts, forward)。"""
        parts: list[dict] = []
        forward: list[dict] | None = None
        if not isinstance(segments, list):
            return parts, forward
        for seg in segments:
            if not isinstance(seg, dict):
                continue
            typ = seg.get("type")
            data = seg.get("data") if isinstance(seg.get("data"), dict) else {}
            if typ == "text":
                text = str(data.get("text") or "")
                if text.strip():
                    parts.append({"t": "text", "v": text})
            elif typ == "face":
                parts.append({"t": "face", "v": str(data.get("id") or "")})
            elif typ in ("image", "mface"):
                name = await self._store_image(
                    str(data.get("url") or data.get("file") or "")
                )
                if name:
                    parts.append({"t": "image", "f": name})
            elif typ == "at":
                label = data.get("name") or data.get("qq") or ""
                if label:
                    parts.append({"t": "text", "v": f"@{label} "})
            elif typ == "forward":
                forward = await self._fetch_forward(
                    str(data.get("id") or data.get("res_id") or data.get("resid") or ""),
                    bot,
                )
        return parts, forward

    async def _fetch_forward(self, forward_id: str, bot: Any) -> list[dict] | None:
        """取合并转发的节点内容（只展一层，嵌套转发不递归）。"""
        if not forward_id or bot is None:
            return None
        payload: Any = None
        try:
            payload = await bot.api.call_action("get_forward_msg", message_id=forward_id)
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 读取合并转发失败：%s", exc)
            return None
        if not isinstance(payload, dict):
            return None
        if isinstance(payload.get("data"), dict):
            payload = payload["data"]
        nodes = payload.get("messages") or payload.get("nodes") or []
        result: list[dict] = []
        for node in nodes:
            if not isinstance(node, dict):
                continue
            sender = node.get("sender") if isinstance(node.get("sender"), dict) else {}
            content = node.get("content") or node.get("message") or []
            parts, _ = await self._segments_to_parts(content, bot)
            if not parts:
                continue
            result.append(
                {
                    "name": str(sender.get("card") or sender.get("nickname") or "")[:40],
                    "uin": str(sender.get("user_id") or ""),
                    "parts": parts,
                }
            )
            if len(result) >= MAX_FORWARD_NODES:
                break
        return result or None

    async def _quoted_record(
        self, event: AstrMessageEvent
    ) -> tuple[list[dict], list[dict] | None, str, str] | None:
        """从被引用的消息里解析出 (parts, forward, 作者QQ, 作者昵称)。"""
        reply = next((c for c in event.get_messages() if isinstance(c, Reply)), None)
        if reply is None:
            return None

        bot = getattr(event, "bot", None)
        chain = getattr(reply, "chain", None)
        if chain:
            parts, forward = await self._parts_from_chain(list(chain), bot)
            if parts or forward:
                return (
                    parts,
                    forward,
                    str(getattr(reply, "sender_id", "") or ""),
                    str(getattr(reply, "sender_nickname", "") or ""),
                )

        # AstrBot 没展开引用内容 -> 自己调 get_msg
        message_id = str(getattr(reply, "id", "") or "")
        payload: dict | None = None
        candidates: list[Any] = []
        if message_id:
            candidates.append(message_id)
            if message_id.isdigit():
                candidates.append(int(message_id))
        for value in candidates:
            for key in ("message_id", "id"):
                try:
                    got = await bot.api.call_action("get_msg", **{key: value})
                except Exception as exc:  # noqa: BLE001
                    logger.debug("[群典] get_msg(%s=%s) 失败：%s", key, value, exc)
                    continue
                if isinstance(got, dict):
                    if isinstance(got.get("data"), dict):
                        got = got["data"]
                    if got.get("message"):
                        payload = got
                        break
            if payload:
                break
        if not payload:
            return None

        parts, forward = await self._segments_to_parts(payload.get("message"), bot)
        sender = payload.get("sender") if isinstance(payload.get("sender"), dict) else {}
        return (
            parts,
            forward,
            str(
                sender.get("user_id")
                or payload.get("user_id")
                or getattr(reply, "sender_id", "")
                or ""
            ),
            str(
                sender.get("card")
                or sender.get("nickname")
                or getattr(reply, "sender_nickname", "")
                or ""
            ),
        )

    # ---------------- 发送 ----------------
    def _chain_from_parts(self, parts: list[dict]) -> list[Any]:
        chain: list[Any] = []
        for part in parts:
            kind = part.get("t")
            if kind == "text":
                chain.append(Plain(str(part.get("v") or "")))
            elif kind == "face":
                chain.append(Face(id=str(part.get("v") or "")))
            elif kind == "image":
                path = self._img_path(str(part.get("f") or ""))
                if path.exists():
                    chain.append(Image.fromFileSystem(str(path)))
        return chain

    def _nodes_from_record(self, record: dict) -> list[Node]:
        author = record.get("author_name") or record.get("author_id") or "未知"
        uin = str(record.get("author_id") or "0")
        forward = record.get("forward") or []
        nodes: list[Node] = []
        if forward:
            for child in forward:
                content = self._chain_from_parts(child.get("parts") or [])
                if not content:
                    continue
                nodes.append(
                    Node(
                        content=content,
                        name=str(child.get("name") or "匿名"),
                        uin=str(child.get("uin") or "0"),
                    )
                )
        else:
            content = self._chain_from_parts(record.get("parts") or [])
            if content:
                nodes.append(Node(content=content, name=author, uin=uin))
        return nodes

    def _onebot_segments(self, parts: list[dict]) -> list[dict]:
        """把记录里的 parts 转成 OneBot v11 消息段，图片用 base64 发送。"""
        segments: list[dict] = []
        for part in parts:
            kind = part.get("t")
            if kind == "text":
                text = str(part.get("v") or "")
                if text:
                    segments.append({"type": "text", "data": {"text": text}})
            elif kind == "face":
                segments.append(
                    {
                        "type": "face",
                        "data": {"id": str(part.get("v") or "")},
                    }
                )
            elif kind == "image":
                path = self._img_path(str(part.get("f") or ""))
                if not path.exists():
                    continue
                try:
                    encoded = base64.b64encode(path.read_bytes()).decode("ascii")
                except Exception as exc:  # noqa: BLE001
                    logger.warning("[群典] 读取图片失败 %s：%s", path.name, exc)
                    continue
                segments.append(
                    {"type": "image", "data": {"file": f"base64://{encoded}"}}
                )
        return segments

    @staticmethod
    def _extract_message_id(resp: Any) -> str | None:
        if not isinstance(resp, dict):
            return None
        if isinstance(resp.get("data"), dict):
            resp = resp["data"]
        for key in ("message_id", "messageId", "id"):
            value = resp.get(key)
            if value not in (None, ""):
                return str(value)
        return None

    async def _send_record_direct(
        self, event: AstrMessageEvent, record: dict
    ) -> tuple[bool, str | None]:
        """直接调用 OneBot 发送一条典，并拿到消息 id。

        AstrBot 的发送链路会丢掉 send_group_msg 返回的 message_id，而引用删除
        需要这个 id，所以「爆典」由插件自己发。返回 (是否已发出, message_id)。
        """
        bot = getattr(event, "bot", None)
        api = getattr(getattr(bot, "api", None), "call_action", None)
        if api is None:
            return False, None
        group_id = str(getattr(event, "get_group_id", lambda: "")() or "")
        sender_id = str(event.get_sender_id() or "")
        self_id = str(event.get_self_id() or "")
        routing = {"self_id": self_id} if self_id else {}

        try:
            if record.get("forward"):
                nodes = self._nodes_from_record(record)
                if not nodes:
                    return False, None
                payload = await Nodes(nodes).to_dict()
                if group_id.isdigit():
                    payload["group_id"] = group_id
                    payload.update(routing)
                    resp = await api("send_group_forward_msg", **payload)
                elif sender_id.isdigit():
                    payload["user_id"] = sender_id
                    payload.update(routing)
                    resp = await api("send_private_forward_msg", **payload)
                else:
                    return False, None
            else:
                segments = self._onebot_segments(record.get("parts") or [])
                if not segments:
                    return False, None
                if group_id.isdigit():
                    resp = await api(
                        "send_group_msg",
                        group_id=int(group_id),
                        message=segments,
                        **routing,
                    )
                elif sender_id.isdigit():
                    resp = await api(
                        "send_private_msg",
                        user_id=int(sender_id),
                        message=segments,
                        **routing,
                    )
                else:
                    return False, None
            return True, self._extract_message_id(resp)
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 直接发送典失败：%s", exc)
            return False, None

    async def _recall_message(
        self, event: AstrMessageEvent, message_id: str
    ) -> bool:
        """调用 OneBot delete_msg 撤回一条消息。"""
        if not message_id:
            return False
        bot = getattr(event, "bot", None)
        api = getattr(getattr(bot, "api", None), "call_action", None)
        if api is None:
            return False
        value: int | str = (
            int(message_id) if str(message_id).isdigit() else str(message_id)
        )
        try:
            await api("delete_msg", message_id=value)
            return True
        except Exception as exc:  # noqa: BLE001
            logger.warning("[群典] 撤回消息 %s 失败：%s", message_id, exc)
            return False

    # ---------------- 主处理 ----------------
    async def _handle(self, event: AstrMessageEvent) -> Any | None:
        if not bool(self._cfg("enable", True)):
            return None

        session_key = str(event.unified_msg_origin or "")
        if not session_key:
            return None
        blocked = str(self._cfg("blocked_sessions", "") or "")
        if blocked:
            names = {x.strip() for x in blocked.replace("，", ",").split(",") if x.strip()}
            if session_key in names:
                return None

        sender = str(event.get_sender_id() or "")
        if sender and sender == str(event.get_self_id() or ""):
            return None

        text = (event.message_str or "").strip()
        if text.startswith("/"):
            text = text.lstrip("/").strip()
        if not text:
            return None

        adds = self._kw_list("keyword_add", "入典")
        randoms = self._kw_list("keyword_random", "爆典,典来")
        indexes = self._kw_list("keyword_index", "目录,分类")
        helps = self._kw_list("keyword_help", "典功能,典帮助,典说明")
        deletes = self._kw_list("keyword_delete", "删除")
        if "删除" not in deletes:
            deletes.append("删除")
        recalls = self._kw_list("keyword_recall", "撤回")
        resets = self._kw_list("keyword_reset", "重置,初始化,恢复初始")

        cmd, tag = self._split_command(text, adds + randoms + indexes + helps)

        if cmd in adds:
            return await self._do_add(event, session_key, tag)
        if cmd in randoms:
            return await self._do_random(event, session_key, tag)
        if cmd in indexes:
            return await self._do_index(event, session_key)
        if cmd in helps:
            return await self._do_help(event, session_key)

        is_delete, delete_tail = self._parse_command_tail(text, deletes)
        if is_delete:
            return await self._do_delete_by_reply(event, session_key, delete_tail)

        if text in recalls:
            return await self._do_recall_message(event, session_key)

        is_reset, reset_tail = self._parse_command_tail(text, resets)
        if is_reset:
            return await self._do_reset(event, session_key, reset_tail)

        renames = self._kw_list("keyword_tag_rename", "改分类,改标签")
        merges = self._kw_list("keyword_tag_merge", "并分类,合并分类")
        tag_deletes = self._kw_list(
            "keyword_tag_delete", "删分类,删标签,删除分类"
        )
        mcmd, mtail = self._match_manage_command(
            text, renames + merges + tag_deletes
        )
        if mcmd in renames:
            return await self._do_rename_tag(event, session_key, mtail)
        if mcmd in merges:
            return await self._do_merge_tags(event, session_key, mtail)
        if mcmd in tag_deletes:
            return await self._do_delete_tag(event, session_key, mtail)

        merge_pair = self._parse_merge_suffix(text)
        if merge_pair is not None:
            result = await self._do_merge_suffix(
                event, session_key, merge_pair[0], merge_pair[1]
            )
            if result is not None:
                return result

        if "典" in text and len(text) <= 24:
            logger.debug("[群典] 未匹配的「典」消息：%r", text)
        return None

    async def _do_add(
        self, event: AstrMessageEvent, session_key: str, tag: str = ""
    ) -> Any:
        add_kw = self._kw_list("keyword_add", "入典")[0]
        if not tag:
            return event.plain_result(
                f"入典必须带分类，格式：{add_kw} 标签。"
            )
        quoted = await self._quoted_record(event)
        if quoted is None:
            return event.plain_result(
                f"要引用一条消息再说「{add_kw} {tag}」。"
            )
        parts, forward, author_id, author_name = quoted
        if not parts and not forward:
            return event.plain_result("这条消息里没有能收录的内容（语音、视频、文件不收）。")

        # 指纹按原始内容算，保证同一条消息反复收录能去重
        fp = _fingerprint(parts, forward)

        # 纯图片消息直接保存原图；文字/图文消息仍渲染成聊天截图
        image_only = (
            bool(parts)
            and not forward
            and all(part.get("t") == "image" for part in parts)
        )
        card: str | None = None
        if (
            bool(self._cfg("render_card", True))
            and not forward
            and not image_only
        ):
            card = await self._render_card(author_id, author_name, parts)
        if card:
            parts = [{"t": "image", "f": card}]

        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            if bool(self._cfg("dedup", True)):
                for i, old in enumerate(items, start=1):
                    if old.get("fp") == fp and self._item_tag(old) == tag:
                        return event.plain_result(
                            f"这条已经在「{tag}」里了（第 {i} 条）。"
                        )
            limit = max(1, int(self._cfg("max_items", 2000)))
            if len(items) >= limit:
                return event.plain_result(
                    f"这个会话的典已经到上限（{limit} 条），先删几条吧。"
                )

            items.append(
                {
                    "id": uuid.uuid4().hex[:12],
                    "tag": tag,
                    "at": _now_str(),
                    "author_id": author_id,
                    "author_name": author_name or author_id,
                    "parts": parts,
                    "forward": forward,
                    "fp": fp,
                }
            )
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
            total = len(items)
            tagged = sum(1 for it in items if self._item_tag(it) == tag)

        logger.info("[群典] %s 新增一条（标签=%r），共 %d 条", session_key, tag, total)
        who = f"（{author_name or author_id}）" if (author_name or author_id) else ""
        where = f"「{tag}」第 {tagged} 条，共 {total} 条。"
        return event.plain_result(f"入典了{who}，{where}")

    async def _do_random(
        self, event: AstrMessageEvent, session_key: str, tag: str = ""
    ) -> Any:
        data = self._load(session_key)
        all_items: list[dict] = data["items"]
        pool = [
            (i, item)
            for i, item in enumerate(all_items)
            if not tag or self._item_tag(item) == tag
        ]
        if not pool:
            if tag:
                return event.plain_result(f"「{tag}」分类里还没有典。")
            return event.plain_result(
                f"这个会话还没有典。引用一条消息发「{self._kw_list('keyword_add', '入典')[0]}」收录。"
            )
        # 同一会话同一分类里，避免连续两次抽到同一条（只有一条时除外）
        pick_key = f"{session_key}|{tag}"
        if len(pool) > 1:
            last_id = self._last_pick.get(pick_key)
            if last_id:
                filtered = [pair for pair in pool if pair[1].get("id") != last_id]
                if filtered:
                    pool = filtered
        _, record = random.choice(pool)
        self._last_pick[pick_key] = str(record.get("id") or "")

        nodes: list[Node] | None = None
        chain: list[Any] | None = None
        if record.get("forward"):
            nodes = self._nodes_from_record(record)
            if not nodes:
                return event.plain_result("这条典的内容找不到了（图片可能被清理）。")
        else:
            chain = self._chain_from_parts(record.get("parts") or [])
            if not chain:
                return event.plain_result("这条典的内容找不到了（图片可能被清理）。")

        sent, message_id = await self._send_record_direct(event, record)
        if sent:
            if message_id:
                await self._remember_sent(
                    session_key, message_id, str(record.get("id") or "")
                )
            else:
                logger.warning(
                    "[群典] 已发出但没拿到 message_id，引用删除不可用"
                )
            return _HANDLED

        # 拿不到 OneBot API 时退回 AstrBot 框架发送（无法记录 message_id）
        if nodes is not None:
            return event.chain_result([Nodes(nodes)])
        return event.chain_result(chain or [])

    async def _do_index(self, event: AstrMessageEvent, session_key: str) -> Any:
        """列出本会话所有分类及各自条数。"""
        data = self._load(session_key)
        items: list[dict] = data["items"]
        if not items:
            return event.plain_result("这个会话还没有典。")

        counts: dict[str, int] = {}
        for item in items:
            tag = self._item_tag(item)
            counts[tag] = counts.get(tag, 0) + 1

        # 条数多的在前；条数相同按名字排
        ordered = sorted(
            counts.items(), key=lambda kv: (-kv[1], kv[0] == "", kv[0])
        )
        limit = max(1, int(self._cfg("index_max", 50)))
        lines = [
            f"· {tag or '未分类（旧）'}：{n} 条" for tag, n in ordered[:limit]
        ]
        if len(ordered) > limit:
            lines.append(f"……还有 {len(ordered) - limit} 个分类未显示")

        rand_kw = self._kw_list("keyword_random", "爆典,典来")[0]
        rename_kw = self._kw_list("keyword_tag_rename", "改分类,改标签")[0]
        merge_kw = self._kw_list("keyword_tag_merge", "并分类,合并分类")[0]
        deltag_kw = self._kw_list(
            "keyword_tag_delete", "删分类,删标签,删除分类"
        )[0]
        head = f"共 {len(items)} 条典，{len(counts)} 个分类："
        tail = (
            f"发「{rand_kw} 分类名」随机看一条；"
            f"引用爆典消息或原消息发「/删除」可删；"
            f"{rename_kw}/{merge_kw}/{deltag_kw} 可整理分类。"
        )
        return event.plain_result("\n".join([head, *lines, tail]))

    async def _do_help(self, event: AstrMessageEvent, session_key: str) -> Any:
        """列出群典的全部操作说明。"""
        add_kw = self._kw_list("keyword_add", "入典")[0]
        rand_kw = self._kw_list("keyword_random", "爆典,典来")[0]
        dir_kw = self._kw_list("keyword_index", "目录,分类")[0]
        del_kw = self._kw_list("keyword_delete", "删除")[0]
        recall_kw = self._kw_list("keyword_recall", "撤回")[0]
        reset_kw = self._kw_list(
            "keyword_reset", "重置,初始化,恢复初始"
        )[0]
        rename_kw = self._kw_list("keyword_tag_rename", "改分类,改标签")[0]
        merge_kw = self._kw_list("keyword_tag_merge", "并分类,合并分类")[0]
        deltag_kw = self._kw_list(
            "keyword_tag_delete", "删分类,删标签,删除分类"
        )[0]

        items: list[dict] = self._load(session_key)["items"]
        tags = {self._item_tag(item) for item in items}
        head = f"群典用法（本群共 {len(items)} 条典，{len(tags)} 个分类）"
        lines = [
            f"· {add_kw} [分类]：引用一条消息收录（必须带分类）",
            f"· {rand_kw} [分类]：随机发一条（连着抽不会重复），不写分类从全部里抽",
            f"· {dir_kw}：看所有分类和各自条数",
            f"· /{del_kw} [分类]：引用机器人发出的典（或当初入典的原消息）删除",
            f"· /{recall_kw}：引用机器人发出的消息，只撤回 QQ 消息，不删典",
            f"· /{reset_kw} [全部]：管理员清空群典（要加「确认」）",
            f"· {rename_kw} 旧 新：分类改名（新名已存在时用 {merge_kw}）",
            f"· {merge_kw} 目标 源：把源分类并入目标分类",
            f"· 目标 源合并：同上，目标在前",
            f"· {deltag_kw} 名字：删除整个分类",
        ]
        who = (
            "仅管理员可用"
            if bool(self._cfg("delete_admin_only", False))
            else "谁都能用"
        )
        tail = (
            f"标签写成「{add_kw} 梗」或「{add_kw}梗」都行，必须写分类；"
            f"分类名里有空格时用「A -> B」；"
            f"删除、撤回和分类管理（改/并/删分类）{who}；重置仅管理员。"
        )
        return event.plain_result("\n".join([head, "", *lines, "", tail]))

    async def _do_rename_tag(
        self, event: AstrMessageEvent, session_key: str, tail: str
    ) -> Any:
        """把一个分类改名；目标分类已存在时提示改用合并。"""
        rename_kw = self._kw_list("keyword_tag_rename", "改分类,改标签")[0]
        if bool(self._cfg("delete_admin_only", False)) and not event.is_admin():
            return event.plain_result("只有管理员能管理分类。")
        parsed = self._parse_tag_pair(tail)
        if parsed is None:
            return event.plain_result(
                f"用法：{rename_kw} 旧分类名 新分类名"
                f"（分类名带空格时用 {rename_kw} 旧名 -> 新名）。"
            )
        old_raw, new_raw = parsed
        old = self._clean_tag(old_raw)
        new = self._clean_tag(new_raw)
        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            if old == new:
                return event.plain_result("新旧分类名一样，不用改。")
            if not any(self._item_tag(it) == old for it in items):
                return event.plain_result(f"「{old}」分类里没有典。")
            if any(self._item_tag(it) == new for it in items):
                merge_kw = self._kw_list(
                    "keyword_tag_merge", "并分类,合并分类"
                )[0]
                return event.plain_result(
                    f"「{new}」已经存在，要用"
                    f"「{merge_kw} {new} {old}」合并。"
                )
            moved, skipped, removed_images = self._move_items_tag(
                items, {old}, new
            )
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
        self._prune_images(removed_images)
        logger.info(
            "[群典] %s 分类 %r 改名为 %r，移动 %d 条",
            session_key,
            old,
            new,
            moved,
        )
        return event.plain_result(
            f"已把「{old}」改名为「{new}」，移动 {moved} 条典。"
        )

    async def _do_merge_tags(
        self, event: AstrMessageEvent, session_key: str, tail: str
    ) -> Any:
        """并分类 目标 源：把源分类并入目标分类。"""
        merge_kw = self._kw_list("keyword_tag_merge", "并分类,合并分类")[0]
        parsed = self._parse_tag_pair(tail)
        if parsed is None:
            return event.plain_result(
                f"用法：{merge_kw} 目标分类 源分类"
                f"（分类名带空格时用 {merge_kw} 目标 -> 源）。"
            )
        target_raw, source_raw = parsed
        return await self._merge_categories(
            event, session_key, target_raw, source_raw
        )

    async def _do_merge_suffix(
        self, event: AstrMessageEvent, session_key: str,
        target_raw: str, source_raw: str,
    ) -> Any | None:
        """目标 源合并：目标在前，源分类并入目标分类。"""
        return await self._merge_categories(
            event,
            session_key,
            target_raw,
            source_raw,
            ignore_if_both_missing=True,
        )

    async def _merge_categories(
        self,
        event: AstrMessageEvent,
        session_key: str,
        target_raw: str,
        source_raw: str,
        *,
        ignore_if_both_missing: bool = False,
    ) -> Any | None:
        target = self._clean_tag(target_raw)
        source = self._clean_tag(source_raw)
        if not target or not source:
            return event.plain_result("分类名不能为空。")
        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            target_exists = any(self._item_tag(it) == target for it in items)
            source_exists = any(self._item_tag(it) == source for it in items)
            if ignore_if_both_missing and not target_exists and not source_exists:
                return None
            if bool(self._cfg("delete_admin_only", False)) and not event.is_admin():
                return event.plain_result("只有管理员能管理分类。")
            if target == source:
                return event.plain_result("新旧分类名一样，不用合并。")
            if not source_exists:
                return event.plain_result(f"「{source}」分类里没有典。")
            moved, skipped, removed_images = self._move_items_tag(
                items, {source}, target
            )
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
        self._prune_images(removed_images)
        await self._prune_outgoing()
        logger.info(
            "[群典] %s 分类 %r 并入 %r，移动 %d 条，跳过 %d 条重复",
            session_key,
            source,
            target,
            moved,
            skipped,
        )
        extra = f"，跳过 {skipped} 条重复" if skipped else ""
        return event.plain_result(
            f"已把「{source}」并入「{target}」，"
            f"移动 {moved} 条{extra}。"
        )

    async def _do_delete_tag(
        self, event: AstrMessageEvent, session_key: str, tail: str
    ) -> Any:
        """删除整个分类（是否仅管理员由 delete_admin_only 控制）。"""
        deltag_kw = self._kw_list(
            "keyword_tag_delete", "删分类,删标签,删除分类"
        )[0]
        target = self._clean_tag(tail)
        if not target:
            return event.plain_result(f"用法：{deltag_kw} 分类名。")
        if bool(self._cfg("delete_admin_only", False)) and not event.is_admin():
            return event.plain_result("只有管理员能管理分类。")
        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            removed = [it for it in items if self._item_tag(it) == target]
            if not removed:
                return event.plain_result(f"「{target}」分类里没有典。")
            removed_images: set[str] = set()
            for item in removed:
                removed_images.update(_iter_images(item))
            data["items"] = [it for it in items if self._item_tag(it) != target]
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
        self._prune_images(removed_images)
        await self._prune_outgoing()
        logger.info(
            "[群典] %s 删除分类 %r，共 %d 条",
            session_key,
            target,
            len(removed),
        )
        return event.plain_result(
            f"已删除「{target}」分类，共 {len(removed)} 条典。"
        )

    async def _remove_records(
        self, session_key: str, record_ids: set[str]
    ) -> tuple[list[dict], int]:
        """删掉指定 id 的记录，返回 (被删记录, 剩余条数)。"""
        if not record_ids:
            return [], len(self._load(session_key)["items"])
        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            removed = [
                item
                for item in items
                if str(item.get("id") or "") in record_ids
            ]
            if not removed:
                return [], len(items)
            data["items"] = [
                item
                for item in items
                if str(item.get("id") or "") not in record_ids
            ]
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
            total = len(data["items"])

        removed_images: set[str] = set()
        for item in removed:
            removed_images.update(_iter_images(item))
        self._prune_images(removed_images)
        await self._prune_outgoing()
        return removed, total

    async def _do_recall_message(
        self, event: AstrMessageEvent, session_key: str
    ) -> Any:
        """引用机器人发出的消息，只撤回 QQ 消息，不删典。"""
        if bool(self._cfg("delete_admin_only", False)) and not event.is_admin():
            return event.plain_result("只有管理员能撤回消息。")
        reply = next(
            (c for c in event.get_messages() if isinstance(c, Reply)), None
        )
        if reply is None:
            return event.plain_result("引用机器人发出的消息，再发 /撤回。")
        self_id = str(event.get_self_id() or "")
        reply_sender = str(getattr(reply, "sender_id", "") or "")
        if not self_id or not reply_sender or reply_sender != self_id:
            return event.plain_result("只能撤回机器人发出的消息。")
        message_id = str(getattr(reply, "id", "") or "")
        if not message_id:
            return event.plain_result("没读到要撤回的消息 id。")
        if not await self._recall_message(event, message_id):
            return event.plain_result("撤回失败（可能已经超过时限或没有权限）。")
        await self._forget_sent(session_key, message_id)
        logger.info("[群典] %s 撤回消息 %s", session_key, message_id)
        return event.plain_result("已撤回这条消息。")

    async def _do_delete_by_reply(
        self,
        event: AstrMessageEvent,
        session_key: str,
        tag_raw: str = "",
    ) -> Any:
        """引用新爆典消息直接删；老典按引用原消息的内容指纹兜底。"""
        if bool(self._cfg("delete_admin_only", False)) and not event.is_admin():
            return event.plain_result("只有管理员能删除典。")
        reply = next(
            (c for c in event.get_messages() if isinstance(c, Reply)), None
        )
        if reply is None:
            return event.plain_result(
                "引用机器人发出的典，或当初入典的原消息，再发 /删除 [分类]。"
            )
        tag = self._clean_tag(tag_raw) if tag_raw else ""
        self_id = str(event.get_self_id() or "")
        reply_sender = str(getattr(reply, "sender_id", "") or "")
        reply_is_self = bool(
            self_id and reply_sender and reply_sender == self_id
        )
        message_id = str(getattr(reply, "id", "") or "")
        record_id = await self._lookup_sent(session_key, message_id)

        if record_id:
            data = self._load(session_key)
            record = next(
                (
                    item
                    for item in data["items"]
                    if str(item.get("id") or "") == record_id
                ),
                None,
            )
            if record is None:
                return event.plain_result("这条典已经被删了。")
            record_tag = self._item_tag(record)
            if tag and record_tag != tag:
                return event.plain_result(
                    f"这条典在「{record_tag or '未分类（旧）'}」分类，"
                    f"不在「{tag}」。"
                )
            removed, total = await self._remove_records(
                session_key, {record_id}
            )
            if not removed:
                return event.plain_result("这条典已经被删了。")
            recalled = await self._recall_message(event, message_id)
            recall_note = (
                "，并已撤回这条消息" if recalled else "，但消息撤回失败"
            )
            logger.info(
                "[群典] %s 通过引用删典 %s，剩 %d 条，撤回=%s",
                session_key,
                record_id,
                total,
                recalled,
            )
            return event.plain_result(
                f"已删除这条典（分类「{record_tag or '未分类（旧）'}」）"
                f"{recall_note}，还剩 {total} 条。"
            )

        # 旧典：引用当初入典的原消息，按内容指纹找
        quoted = await self._quoted_record(event)
        if quoted is None:
            return event.plain_result(
                "没读取到引用消息的内容（不是当初入典的原消息？）。"
            )
        parts, forward, _author_id, _author_name = quoted
        if not parts and not forward:
            return event.plain_result("这条消息里没有能匹配的典。")
        fp = _fingerprint(parts, forward)

        data = self._load(session_key)
        matches = [
            item
            for item in data["items"]
            if item.get("fp") == fp
            and (not tag or self._item_tag(item) == tag)
        ]
        if not matches:
            if tag:
                return event.plain_result(f"「{tag}」分类里没有这条内容。")
            return event.plain_result(
                "没有找到这条典（可能不是当初入典的原消息，或已经被删）。"
            )

        tags = {self._item_tag(item) for item in matches}
        if not tag and len(tags) > 1:
            names = "、".join(
                f"「{name or '未分类（旧）'}」" for name in sorted(tags)
            )
            return event.plain_result(
                f"这条内容在多个分类里：{names}。"
                f"请再引用原消息发「/删除 分类名」。"
            )

        record_ids = {
            str(item.get("id") or "")
            for item in matches
            if item.get("id")
        }
        removed, total = await self._remove_records(
            session_key, record_ids
        )
        if not removed:
            return event.plain_result("这条典已经被删了。")
        recall_note = ""
        if reply_is_self:
            if await self._recall_message(event, message_id):
                recall_note = "，并已撤回这条消息"
            else:
                recall_note = "，但消息撤回失败"
        removed_tags = sorted({self._item_tag(item) for item in removed})
        where = "、".join(
            f"「{name or '未分类（旧）'}」" for name in removed_tags
        )
        logger.info(
            "[群典] %s 通过原消息指纹删除 %d 条，剩 %d 条",
            session_key,
            len(removed),
            total,
        )
        if len(removed) == 1:
            return event.plain_result(
                f"已删除这条典（分类{where}）{recall_note}，"
                f"还剩 {total} 条。"
            )
        return event.plain_result(
            f"已删除 {len(removed)} 条相同内容的典（分类{where}）"
            f"{recall_note}，还剩 {total} 条。"
        )

    def _session_stats(self, session_key: str) -> tuple[int, int]:
        items = self._load(session_key)["items"]
        return len(items), len({self._item_tag(item) for item in items})

    def _all_session_stats(self) -> tuple[int, int, int]:
        sessions = 0
        total = 0
        categories = 0
        for path in SESS_DIR.glob("*.json"):
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:  # noqa: BLE001
                continue
            if not isinstance(data, dict):
                continue
            sessions += 1
            items = data.get("items") or []
            total += len(items)
            categories += len(
                {
                    self._item_tag(item)
                    for item in items
                    if isinstance(item, dict)
                }
            )
        return sessions, total, categories

    async def _reset_session_data(self, session_key: str) -> tuple[int, int]:
        async with self._lock(session_key):
            data = self._load(session_key)
            items: list[dict] = data["items"]
            removed = len(items)
            categories = len({self._item_tag(item) for item in items})
            data["items"] = []
            data["version"] = SCHEMA_VERSION
            self._save(session_key, data)
        prefix = f"{session_key}|"
        for key in list(self._last_pick):
            if key.startswith(prefix):
                self._last_pick.pop(key, None)
        return removed, categories

    async def _reset_all_sessions_data(self) -> tuple[int, int, int]:
        sessions = 0
        removed_total = 0
        categories_total = 0
        for path in sorted(SESS_DIR.glob("*.json")):
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:  # noqa: BLE001
                continue
            if not isinstance(data, dict):
                continue
            session_key = str(data.get("session") or path.stem)
            async with self._lock(session_key):
                current = self._load(session_key)
                items: list[dict] = current["items"]
                removed_total += len(items)
                categories_total += len(
                    {self._item_tag(item) for item in items}
                )
                current["items"] = []
                current["version"] = SCHEMA_VERSION
                self._save(session_key, current)
            sessions += 1
        self._last_pick.clear()
        return sessions, removed_total, categories_total

    async def _cleanup_after_reset(self) -> None:
        candidates = (
            {path.name for path in IMG_DIR.iterdir() if path.is_file()}
            if IMG_DIR.exists()
            else set()
        )
        self._prune_images(candidates)
        await self._prune_outgoing()

    async def _do_reset(
        self, event: AstrMessageEvent, session_key: str, tail: str = ""
    ) -> Any:
        """管理员清空群典数据（不动配置、人设和其他插件）。"""
        if not event.is_admin():
            return event.plain_result("只有管理员能重置。")
        reset_kw = self._kw_list(
            "keyword_reset", "重置,初始化,恢复初始"
        )[0]
        tokens = tail.split()
        if not tokens:
            count, categories = self._session_stats(session_key)
            sessions, total, _all_categories = self._all_session_stats()
            return event.plain_result(
                f"重置会清空群典数据（不动配置、人设和其他插件）。\n"
                f"本会话：{count} 条典、{categories} 个分类。\n"
                f"所有会话：{sessions} 个会话、{total} 条典。\n"
                f"清空本会话：/{reset_kw} 确认\n"
                f"清空所有会话：/{reset_kw} 全部 确认"
            )
        if tokens == ["确认"]:
            removed, categories = await self._reset_session_data(session_key)
            await self._cleanup_after_reset()
            logger.info(
                "[群典] %s 重置本会话，删 %d 条典",
                session_key,
                removed,
            )
            return event.plain_result(
                f"已恢复初始状态：删除 {removed} 条典、{categories} 个分类。"
            )
        if tokens == ["全部"]:
            sessions, total, categories = self._all_session_stats()
            return event.plain_result(
                f"这会清空所有会话的群典数据"
                f"（{sessions} 个会话、{total} 条典、{categories} 个分类）。\n"
                f"确认请发：/{reset_kw} 全部 确认"
            )
        if tokens == ["全部", "确认"]:
            sessions, removed, categories = await self._reset_all_sessions_data()
            await self._cleanup_after_reset()
            logger.info(
                "[群典] 重置所有会话 %d 个，删 %d 条典",
                sessions,
                removed,
            )
            return event.plain_result(
                f"已恢复初始状态：清空 {sessions} 个会话、"
                f"{removed} 条典、{categories} 个分类。"
            )
        return event.plain_result(
            f"用法：/{reset_kw}（看确认提示）；"
            f"/{reset_kw} 确认（清空本会话）；"
            f"/{reset_kw} 全部 确认（清空所有会话）。"
        )

    # ---------------- 入口 ----------------
    @filter.event_message_type(filter.EventMessageType.GROUP_MESSAGE)
    async def on_group_message(self, event: AstrMessageEvent):
        result = await self._handle(event)
        if result is _HANDLED:
            event.stop_event()
            return
        if result is not None:
            event.stop_event()
            yield result

    @filter.event_message_type(filter.EventMessageType.PRIVATE_MESSAGE)
    async def on_private_message(self, event: AstrMessageEvent):
        result = await self._handle(event)
        if result is _HANDLED:
            event.stop_event()
            return
        if result is not None:
            event.stop_event()
            yield result
