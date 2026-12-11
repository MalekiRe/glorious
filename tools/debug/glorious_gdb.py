"""GDB pretty-printers for Glorious native binaries compiled with `-g`.

Auto-loaded by `tools/debug/glorious-gdb`, or manually inside GDB via:
    (gdb) source /path/to/tools/debug/glorious_gdb.py
"""

from __future__ import annotations

import re
import struct
from typing import Iterator, Optional, Tuple

import gdb
import gdb.printing

# Safety bounds so uninitialized stack memory never hangs or crashes GDB.
MAX_STRING_PREVIEW = 4096
MAX_STRING_SANITY = 1 << 28  # 256 MiB
MAX_COLLECTION_ITEMS = 10000
MAX_HASHMAP_SLOTS = 1 << 20
MAX_BTREE_DEPTH = 16
BTREE_KEY_CAP = 12
NO_NODE = (1 << 64) - 1
U64_MASK = (1 << 64) - 1
SSO_FLAG = 1 << 63


def _u64(val: gdb.Value) -> int:
    return int(val) & U64_MASK


def _strip_type_prefix(type_name: str) -> str:
    """Strip leading C/DWARF keywords and module path prefix from a type name."""
    name = type_name.strip()
    for kw in ("struct ", "class ", "enum ", "union "):
        if name.startswith(kw):
            name = name[len(kw):].strip()
    # Strip module path prefix only before any `<` generic argument list.
    angle = name.find("<")
    head = name if angle == -1 else name[:angle]
    tail = "" if angle == -1 else name[angle:]
    if "::" in head:
        head = head.rsplit("::", 1)[-1]
    return head + tail


def _extract_single_generic(type_name: str) -> str:
    angle = type_name.find("<")
    if angle != -1 and type_name.endswith(">"):
        return type_name[angle + 1:-1].strip()
    return "?"


def _escape_bytes_to_string(raw: bytes, truncated: bool = False) -> str:
    """Format UTF-8 bytes as a quoted, safely escaped Glorious string literal."""
    out = ['"']
    i = 0
    n = len(raw)
    while i < n:
        b = raw[i]
        if b == 0x22:  # '"'
            out.append('\\"')
            i += 1
        elif b == 0x5C:  # '\\'
            out.append("\\\\")
            i += 1
        elif b == 0x0A:
            out.append("\\n")
            i += 1
        elif b == 0x0D:
            out.append("\\r")
            i += 1
        elif b == 0x09:
            out.append("\\t")
            i += 1
        elif b == 0x00:
            out.append("\\0")
            i += 1
        elif 0x20 <= b <= 0x7E:
            out.append(chr(b))
            i += 1
        elif b < 0x20 or b == 0x7F:
            out.append(f"\\x{b:02x}")
            i += 1
        else:
            # Attempt to decode a valid UTF-8 sequence starting at i.
            seq_len = 0
            if (b & 0xE0) == 0xC0:
                seq_len = 2
            elif (b & 0xF0) == 0xE0:
                seq_len = 3
            elif (b & 0xF8) == 0xF0:
                seq_len = 4
            if seq_len and i + seq_len <= n:
                chunk = raw[i:i + seq_len]
                try:
                    ch = chunk.decode("utf-8")
                    if ch.isprintable():
                        out.append(ch)
                    else:
                        out.append(f"\\u{{{ord(ch):x}}}")
                    i += seq_len
                    continue
                except UnicodeDecodeError:
                    pass
            out.append(f"\\x{b:02x}")
            i += 1
    if truncated:
        out.append("...")
    out.append('"')
    return "".join(out)


def _read_inferior_bytes(addr: int, length: int) -> Optional[Tuple[bytes, bool]]:
    if length == 0:
        return b"", False
    if addr == 0 or length < 0 or length > MAX_STRING_SANITY:
        return None
    truncated = length > MAX_STRING_PREVIEW
    to_read = min(length, MAX_STRING_PREVIEW)
    try:
        mem = gdb.selected_inferior().read_memory(addr, to_read)
        return bytes(mem), truncated
    except gdb.MemoryError:
        return None
    except gdb.error:
        return None


def _format_value(val: gdb.Value) -> str:
    """Format a nested gdb.Value using registered Glorious pretty-printers."""
    try:
        printer = gdb.default_visualizer(val)
        if printer is not None:
            s = printer.to_string()
            if s is not None:
                if hasattr(printer, "children"):
                    hint = printer.display_hint() if hasattr(printer, "display_hint") else None
                    if hint == "array":
                        items = [_format_value(v) for _, v in printer.children()]
                        return f"{s} = {{{', '.join(items)}}}"
                    if hint == "map":
                        pairs = list(printer.children())
                        parts = []
                        for idx in range(0, len(pairs) - 1, 2):
                            parts.append(f"{_format_value(pairs[idx][1])} => {_format_value(pairs[idx + 1][1])}")
                        return f"{s} = {{{', '.join(parts)}}}"
                return str(s)
        return str(val)
    except Exception:
        return "<unreadable>"


def _has_field(val_type: gdb.Type, name: str) -> bool:
    try:
        for f in val_type.fields():
            if f.name == name:
                return True
    except Exception:
        pass
    return False


def _find_niche_tag_field(val_type: gdb.Type) -> Optional[Tuple[str, int]]:
    try:
        for f in val_type.fields():
            if f.name and f.name.startswith("__niche_tag_"):
                return f.name, int(f.name[len("__niche_tag_"):])
    except Exception:
        pass
    return None


class StringPrinter:
    """Pretty-printer for Glorious `String` (SSO <= 23 bytes + heap > 23 bytes)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def to_string(self) -> str:
        try:
            buf = self.val["buf"]
            w0 = _u64(buf[0])
            w1 = _u64(buf[1])
            w2 = _u64(buf[2])
        except Exception:
            return "<unreadable String>"

        if w2 & SSO_FLAG:
            length = (w2 >> 56) & 0x7F
            if length > 23:
                return f"<uninitialized String(sso_len={length})>"
            raw = struct.pack("<QQQ", w0, w1, w2)[:length]
            return _escape_bytes_to_string(raw, truncated=False)

        ptr = w0
        cap = w1
        length = w2
        if length == 0:
            return '""'
        if ptr == 0 or length > cap or length > MAX_STRING_SANITY:
            return f"<uninitialized String(len={length}, cap={cap})>"
        res = _read_inferior_bytes(ptr, length)
        if res is None:
            return f"<unreadable String(ptr=0x{ptr:x}, len={length})>"
        raw, truncated = res
        return _escape_bytes_to_string(raw, truncated=truncated)


class StrRefPrinter:
    """Pretty-printer for Glorious `StrRef` (`&str`)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def to_string(self) -> str:
        try:
            addr = _u64(self.val["at"])
            length = _u64(self.val["len"])
        except Exception:
            return "<unreadable &str>"

        if length == 0:
            return '""'
        if addr == 0 or length > MAX_STRING_SANITY:
            return f"<uninitialized &str(len={length})>"
        res = _read_inferior_bytes(addr, length)
        if res is None:
            return f"<unreadable &str(ptr=0x{addr:x}, len={length})>"
        raw, truncated = res
        return _escape_bytes_to_string(raw, truncated=truncated)


class VecPrinter:
    """Pretty-printer for Glorious `Vec<T>`."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def _validated(self) -> Optional[Tuple[gdb.Value, int, int]]:
        try:
            at = self.val["at"]
            cap = _u64(self.val["cap"])
            length = _u64(self.val["len"])
        except Exception:
            return None
        if length > cap or length > MAX_COLLECTION_ITEMS:
            return None
        if length > 0 and _u64(at) == 0:
            return None
        return at, cap, length

    def to_string(self) -> str:
        info = self._validated()
        if info is None:
            return "<uninitialized Vec>"
        _, _, length = info
        return f"Vec(len={length})"

    def display_hint(self) -> Optional[str]:
        return "array" if self._validated() is not None else None

    def children(self) -> Iterator[Tuple[str, gdb.Value]]:
        info = self._validated()
        if info is None:
            return
        at, _, length = info
        for i in range(length):
            try:
                elem = (at + i).dereference()
                yield f"[{i}]", elem
            except gdb.MemoryError:
                break


class SlicePrinter:
    """Pretty-printer for Glorious `SliceRef<T>` (`&[T]`) and `SliceMut<T>` (`&mut [T]`)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val
        tname = _strip_type_prefix(str(val.type.strip_typedefs()))
        self.is_mut = tname.startswith("SliceMut<")
        self.elem_name = _extract_single_generic(tname)

    def _validated(self) -> Optional[Tuple[gdb.Value, int]]:
        try:
            at = self.val["at"]
            length = _u64(self.val["len"])
        except Exception:
            return None
        if length > MAX_COLLECTION_ITEMS:
            return None
        if length > 0 and _u64(at) == 0:
            return None
        return at, length

    def to_string(self) -> str:
        prefix = f"&mut [{self.elem_name}]" if self.is_mut else f"&[{self.elem_name}]"
        info = self._validated()
        if info is None:
            return f"<uninitialized {prefix}>"
        _, length = info
        return f"{prefix}(len={length})"

    def display_hint(self) -> Optional[str]:
        return "array" if self._validated() is not None else None

    def children(self) -> Iterator[Tuple[str, gdb.Value]]:
        info = self._validated()
        if info is None:
            return
        at, length = info
        for i in range(length):
            try:
                elem = (at + i).dereference()
                yield f"[{i}]", elem
            except gdb.MemoryError:
                break


class BoolPrinter:
    """Pretty-printer for Glorious `Bool` stored inside aggregates (`0 = true`, `1 = false`)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def to_string(self) -> str:
        try:
            tag = int(self.val["__tag"]) & 0xFF
        except Exception:
            return "<unreadable Bool>"
        if tag == 0:
            return "true"
        if tag == 1:
            return "false"
        return f"<invalid Bool(tag={tag})>"


class OptionPrinter:
    """Pretty-printer for Glorious `Option<T>` (`NoNiche`, `NullPtr`, and `TagByte` layouts)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def to_string(self) -> str:
        vtype = self.val.type.strip_typedefs()
        try:
            if _has_field(vtype, "__tag"):
                tag = int(self.val["__tag"]) & 0xFF
                if tag == 1:
                    return "None"
                if tag == 0:
                    if _has_field(vtype, "Some"):
                        return f"Some({_format_value(self.val['Some'])})"
                    return "Some(())"
                return f"<uninitialized Option(tag={tag})>"

            if _has_field(vtype, "__niche_null_ptr"):
                ptr_val = _u64(self.val["__niche_null_ptr"])
                if ptr_val == 0:
                    return "None"
                if _has_field(vtype, "Some"):
                    return f"Some({_format_value(self.val['Some'])})"
                return "Some(())"

            niche = _find_niche_tag_field(vtype)
            if niche is not None:
                fname, base_tag = niche
                tag = int(self.val[fname]) & 0xFF
                if tag == base_tag:
                    return "None"
                if tag < base_tag:
                    if _has_field(vtype, "Some"):
                        return f"Some({_format_value(self.val['Some'])})"
                    return "Some(())"
                return f"<uninitialized Option(niche={tag})>"
        except Exception:
            return "<unreadable Option>"
        return "<unknown Option layout>"


class ResultPrinter:
    """Pretty-printer for Glorious `Result<T, E>` (`NoNiche`, `NullPtr`, and `TagByte` layouts)."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def to_string(self) -> str:
        vtype = self.val.type.strip_typedefs()
        try:
            if _has_field(vtype, "__tag"):
                tag = int(self.val["__tag"]) & 0xFF
                if tag == 0:
                    if _has_field(vtype, "Ok"):
                        return f"Ok({_format_value(self.val['Ok'])})"
                    return "Ok(())"
                if tag == 1:
                    if _has_field(vtype, "Err"):
                        return f"Err({_format_value(self.val['Err'])})"
                    return "Err(())"
                return f"<uninitialized Result(tag={tag})>"

            if _has_field(vtype, "__niche_null_ptr"):
                ptr_val = _u64(self.val["__niche_null_ptr"])
                if ptr_val == 0:
                    if _has_field(vtype, "Err"):
                        return f"Err({_format_value(self.val['Err'])})"
                    return "Err(())"
                if _has_field(vtype, "Ok"):
                    return f"Ok({_format_value(self.val['Ok'])})"
                return "Ok(())"

            niche = _find_niche_tag_field(vtype)
            if niche is not None:
                fname, base_tag = niche
                tag = int(self.val[fname]) & 0xFF
                if tag == base_tag:
                    if _has_field(vtype, "Err"):
                        return f"Err({_format_value(self.val['Err'])})"
                    return "Err(())"
                if tag < base_tag:
                    if _has_field(vtype, "Ok"):
                        return f"Ok({_format_value(self.val['Ok'])})"
                    return "Ok(())"
                return f"<uninitialized Result(niche={tag})>"
        except Exception:
            return "<unreadable Result>"
        return "<unknown Result layout>"


class HashMapPrinter:
    """Pretty-printer for Glorious `std::hash::HashMap<K, V>`."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def _validated(self) -> Optional[Tuple[int, gdb.Value, gdb.Value, int]]:
        try:
            count = _u64(self.val["count"])
            tags = self.val["tags"]
            pairs = self.val["pairs"]
            tags_at = tags["at"]
            tags_len = _u64(tags["len"])
            pairs_at = pairs["at"]
            pairs_cap = _u64(pairs["cap"])
        except Exception:
            return None

        if count > MAX_COLLECTION_ITEMS or tags_len < 8:
            return None
        slots = tags_len - 8
        if slots == 0 or (slots & (slots - 1)) != 0 or slots > MAX_HASHMAP_SLOTS:
            return None
        if count > slots or pairs_cap < slots:
            return None
        if count > 0 and (_u64(tags_at) == 0 or _u64(pairs_at) == 0):
            return None
        return count, tags_at, pairs_at, slots

    def _entries(self) -> Optional[list[Tuple[gdb.Value, gdb.Value]]]:
        info = self._validated()
        if info is None:
            return None
        count, tags_at, pairs_at, slots = info
        if count == 0:
            return []
        try:
            raw_tags = bytes(gdb.selected_inferior().read_memory(_u64(tags_at), slots))
        except Exception:
            return None
        entries: list[Tuple[gdb.Value, gdb.Value]] = []
        for i in range(slots):
            # Glorious HashMap marks occupied slots with bit 7 set (`0x80 | top7(hash)`),
            # empty slots with `0x00`.
            if (raw_tags[i] & 0x80) != 0:
                try:
                    pair = (pairs_at + i).dereference()
                    entries.append((pair["0"], pair["1"]))
                    if len(entries) >= count:
                        break
                except Exception:
                    break
        return entries

    def to_string(self) -> str:
        info = self._validated()
        if info is None:
            return "<uninitialized HashMap>"
        count = info[0]
        return f"HashMap(len={count})"

    def display_hint(self) -> Optional[str]:
        return "map" if self._validated() is not None else None

    def children(self) -> Iterator[Tuple[str, gdb.Value]]:
        entries = self._entries()
        if entries is None:
            return
        for idx, (k, v) in enumerate(entries):
            yield f"k{idx}", k
            yield f"v{idx}", v


class BTreeMapPrinter:
    """Pretty-printer for Glorious `std::collections::BTreeMap<K, V>`."""

    def __init__(self, val: gdb.Value) -> None:
        self.val = val

    def _validated(self) -> Optional[Tuple[int, int, int, gdb.Value, gdb.Value]]:
        try:
            length = _u64(self.val["len"])
            root = _u64(self.val["root"])
            used = _u64(self.val["used"])
            cap = _u64(self.val["cap"])
            knodes = self.val["knodes"]
            vals = self.val["vals"]
        except Exception:
            return None
        if length > MAX_COLLECTION_ITEMS or used > cap:
            return None
        if length == 0 or root == NO_NODE:
            return 0, NO_NODE, used, knodes, vals
        if root >= used or _u64(knodes) == 0:
            return None
        return length, root, used, knodes, vals

    def _walk(
        self,
        ni: int,
        used: int,
        knodes: gdb.Value,
        vals: gdb.Value,
        limit: int,
        depth: int,
        visited: set[int],
        out: list[Tuple[gdb.Value, gdb.Value]],
    ) -> None:
        if depth > MAX_BTREE_DEPTH or len(out) >= limit:
            return
        if ni >= used or ni in visited:
            return
        visited.add(ni)
        try:
            node = (knodes + ni).dereference()
            klen = int(node["klen"]) & 0xFFFF
            is_leaf = (int(node["is_leaf"]) & 0xFFFF) != 0
            if klen > BTREE_KEY_CAP:
                return
            keys = node["keys"]
            children = node["children"]
            has_vals = _u64(vals) != 0
            for ki in range(klen):
                if not is_leaf:
                    child_idx = int(children[ki]) & 0xFFFFFFFF
                    self._walk(child_idx, used, knodes, vals, limit, depth + 1, visited, out)
                    if len(out) >= limit:
                        return
                k_val = keys[ki]
                if has_vals:
                    v_val = (vals + (ni * BTREE_KEY_CAP + ki)).dereference()
                else:
                    v_val = gdb.Value(0)
                out.append((k_val, v_val))
                if len(out) >= limit:
                    return
            if not is_leaf:
                child_idx = int(children[klen]) & 0xFFFFFFFF
                self._walk(child_idx, used, knodes, vals, limit, depth + 1, visited, out)
        except Exception:
            return

    def to_string(self) -> str:
        info = self._validated()
        if info is None:
            return "<uninitialized BTreeMap>"
        return f"BTreeMap(len={info[0]})"

    def display_hint(self) -> Optional[str]:
        return "map" if self._validated() is not None else None

    def children(self) -> Iterator[Tuple[str, gdb.Value]]:
        info = self._validated()
        if info is None or info[0] == 0:
            return
        length, root, used, knodes, vals = info
        entries: list[Tuple[gdb.Value, gdb.Value]] = []
        self._walk(root, used, knodes, vals, length, 0, set(), entries)
        for idx, (k, v) in enumerate(entries):
            yield f"k{idx}", k
            yield f"v{idx}", v


class GloriousPrettyPrinter(gdb.printing.RegexpCollectionPrettyPrinter):
    """Top-level GDB pretty-printer collection for Glorious DWARF types."""

    def __init__(self) -> None:
        super().__init__("glorious")
        self.add_printer("String", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*String$", StringPrinter)
        self.add_printer("StrRef", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*StrRef$", StrRefPrinter)
        self.add_printer("Vec", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*Vec<.*>$", VecPrinter)
        self.add_printer("Slice", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*Slice(?:Ref|Mut)<.*>$", SlicePrinter)
        self.add_printer("Bool", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*Bool$", BoolPrinter)
        self.add_printer("Option", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*Option<.*>$", OptionPrinter)
        self.add_printer("Result", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*Result<.*>$", ResultPrinter)
        self.add_printer("HashMap", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*HashMap<.*>$", HashMapPrinter)
        self.add_printer("BTreeMap", r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*BTreeMap<.*>$", BTreeMapPrinter)

    def __call__(self, val: gdb.Value):
        vtype = val.type.strip_typedefs()
        if vtype.code != gdb.TYPE_CODE_STRUCT:
            return None
        name = vtype.tag or vtype.name
        if not name:
            return None
        for subprinter in self.subprinters:
            if subprinter.enabled and subprinter.compiled_re.search(name):
                return subprinter.gen_printer(val)
        return None


def register_printers(objfile=None) -> None:
    gdb.printing.register_pretty_printer(objfile, GloriousPrettyPrinter(), replace=True)


register_printers()
