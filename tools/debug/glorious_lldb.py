"""LLDB type summaries and synthetic children providers for Glorious native binaries.

Auto-loaded by `tools/debug/glorious-lldb`, or manually inside LLDB via:
    (lldb) command script import /path/to/tools/debug/glorious_lldb.py
"""

from __future__ import annotations

import struct
from typing import List, Optional, Tuple

MAX_STRING_PREVIEW = 4096
MAX_STRING_SANITY = 1 << 28
MAX_COLLECTION_ITEMS = 10000
MAX_HASHMAP_SLOTS = 1 << 20
MAX_BTREE_DEPTH = 16
BTREE_KEY_CAP = 12
NO_NODE = (1 << 64) - 1
U64_MASK = (1 << 64) - 1
SSO_FLAG = 1 << 63


def _u64(sbval) -> int:
    return sbval.GetValueAsUnsigned(0) & U64_MASK


def _strip_type_prefix(type_name: str) -> str:
    name = type_name.strip()
    for kw in ("struct ", "class ", "enum ", "union "):
        if name.startswith(kw):
            name = name[len(kw):].strip()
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
    out = ['"']
    i = 0
    n = len(raw)
    while i < n:
        b = raw[i]
        if b == 0x22:
            out.append('\\"')
            i += 1
        elif b == 0x5C:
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


def _read_process_bytes(sbval, addr: int, length: int) -> Optional[Tuple[bytes, bool]]:
    if length == 0:
        return b"", False
    if addr == 0 or length < 0 or length > MAX_STRING_SANITY:
        return None
    import lldb

    proc = sbval.GetProcess()
    if not proc or not proc.IsValid():
        return None
    truncated = length > MAX_STRING_PREVIEW
    to_read = min(length, MAX_STRING_PREVIEW)
    err = lldb.SBError()
    data = proc.ReadMemory(addr, to_read, err)
    if err.Fail() or data is None:
        return None
    return bytes(data), truncated


def _format_sbval(sbval) -> str:
    if not sbval or not sbval.IsValid():
        return "<invalid>"
    summary = sbval.GetSummary()
    if summary:
        return summary
    val = sbval.GetValue()
    if val is not None:
        return str(val)
    return str(sbval)


def string_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    buf = val.GetChildMemberWithName("buf")
    if not buf or not buf.IsValid() or buf.GetNumChildren() < 3:
        return "<unreadable String>"
    w0 = _u64(buf.GetChildAtIndex(0))
    w1 = _u64(buf.GetChildAtIndex(1))
    w2 = _u64(buf.GetChildAtIndex(2))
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
    res = _read_process_bytes(val, ptr, length)
    if res is None:
        return f"<unreadable String(ptr=0x{ptr:x}, len={length})>"
    raw, truncated = res
    return _escape_bytes_to_string(raw, truncated=truncated)


def strref_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    at_v = val.GetChildMemberWithName("at")
    len_v = val.GetChildMemberWithName("len")
    if not at_v.IsValid() or not len_v.IsValid():
        return "<unreadable &str>"
    addr = _u64(at_v)
    length = _u64(len_v)
    if length == 0:
        return '""'
    if addr == 0 or length > MAX_STRING_SANITY:
        return f"<uninitialized &str(len={length})>"
    res = _read_process_bytes(val, addr, length)
    if res is None:
        return f"<unreadable &str(ptr=0x{addr:x}, len={length})>"
    raw, truncated = res
    return _escape_bytes_to_string(raw, truncated=truncated)


def bool_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    tag_v = val.GetChildMemberWithName("__tag")
    if not tag_v or not tag_v.IsValid():
        return str(val.GetValue())
    tag = tag_v.GetValueAsUnsigned(255) & 0xFF
    if tag == 0:
        return "true"
    if tag == 1:
        return "false"
    return f"<invalid Bool(tag={tag})>"


def _find_niche_tag_child(val):
    for i in range(val.GetNumChildren()):
        ch = val.GetChildAtIndex(i)
        nm = ch.GetName() or ""
        if nm.startswith("__niche_tag_"):
            try:
                return ch, int(nm[len("__niche_tag_"):])
            except ValueError:
                return None
    return None


def option_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    tag_v = val.GetChildMemberWithName("__tag")
    some_v = val.GetChildMemberWithName("Some")
    if tag_v and tag_v.IsValid():
        tag = tag_v.GetValueAsUnsigned(255) & 0xFF
        if tag == 1:
            return "None"
        if tag == 0:
            if some_v and some_v.IsValid():
                return f"Some({_format_sbval(some_v)})"
            return "Some(())"
        return f"<uninitialized Option(tag={tag})>"

    nptr_v = val.GetChildMemberWithName("__niche_null_ptr")
    if nptr_v and nptr_v.IsValid():
        if _u64(nptr_v) == 0:
            return "None"
        if some_v and some_v.IsValid():
            return f"Some({_format_sbval(some_v)})"
        return "Some(())"

    niche = _find_niche_tag_child(val)
    if niche is not None:
        ch, base_tag = niche
        tag = ch.GetValueAsUnsigned(255) & 0xFF
        if tag == base_tag:
            return "None"
        if tag < base_tag:
            if some_v and some_v.IsValid():
                return f"Some({_format_sbval(some_v)})"
            return "Some(())"
        return f"<uninitialized Option(niche={tag})>"

    return "<unknown Option layout>"


def result_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    tag_v = val.GetChildMemberWithName("__tag")
    ok_v = val.GetChildMemberWithName("Ok")
    err_v = val.GetChildMemberWithName("Err")
    if tag_v and tag_v.IsValid():
        tag = tag_v.GetValueAsUnsigned(255) & 0xFF
        if tag == 0:
            return f"Ok({_format_sbval(ok_v)})" if (ok_v and ok_v.IsValid()) else "Ok(())"
        if tag == 1:
            return f"Err({_format_sbval(err_v)})" if (err_v and err_v.IsValid()) else "Err(())"
        return f"<uninitialized Result(tag={tag})>"

    nptr_v = val.GetChildMemberWithName("__niche_null_ptr")
    if nptr_v and nptr_v.IsValid():
        if _u64(nptr_v) == 0:
            return f"Err({_format_sbval(err_v)})" if (err_v and err_v.IsValid()) else "Err(())"
        return f"Ok({_format_sbval(ok_v)})" if (ok_v and ok_v.IsValid()) else "Ok(())"

    niche = _find_niche_tag_child(val)
    if niche is not None:
        ch, base_tag = niche
        tag = ch.GetValueAsUnsigned(255) & 0xFF
        if tag == base_tag:
            return f"Err({_format_sbval(err_v)})" if (err_v and err_v.IsValid()) else "Err(())"
        if tag < base_tag:
            return f"Ok({_format_sbval(ok_v)})" if (ok_v and ok_v.IsValid()) else "Ok(())"
        return f"<uninitialized Result(niche={tag})>"

    return "<unknown Result layout>"


class VecSynthProvider:
    def __init__(self, valobj, internal_dict) -> None:
        self.valobj = valobj
        self.at = None
        self.elem_type = None
        self.elem_size = 0
        self.length = 0
        self.valid = False
        self.update()

    def update(self) -> bool:
        val = self.valobj.GetNonSyntheticValue()
        at_v = val.GetChildMemberWithName("at")
        cap_v = val.GetChildMemberWithName("cap")
        len_v = val.GetChildMemberWithName("len")
        if not (at_v.IsValid() and cap_v.IsValid() and len_v.IsValid()):
            self.valid = False
            self.length = 0
            return False
        cap = _u64(cap_v)
        length = _u64(len_v)
        addr = _u64(at_v)
        if length > cap or length > MAX_COLLECTION_ITEMS or (length > 0 and addr == 0):
            self.valid = False
            self.length = 0
            return False
        self.at = at_v
        self.elem_type = at_v.GetType().GetPointeeType()
        self.elem_size = self.elem_type.GetByteSize()
        self.length = length
        self.valid = True
        return False

    def num_children(self) -> int:
        return self.length if self.valid else 0

    def has_children(self) -> bool:
        return self.valid and self.length > 0

    def get_child_index(self, name: str) -> int:
        if name.startswith("[") and name.endswith("]"):
            try:
                return int(name[1:-1])
            except ValueError:
                return -1
        return -1

    def get_child_at_index(self, index: int):
        if not self.valid or index < 0 or index >= self.length or self.at is None:
            return None
        addr = _u64(self.at) + index * self.elem_size
        return self.at.CreateValueFromAddress(f"[{index}]", addr, self.elem_type)


def vec_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    at_v = val.GetChildMemberWithName("at")
    cap_v = val.GetChildMemberWithName("cap")
    len_v = val.GetChildMemberWithName("len")
    if not (at_v.IsValid() and cap_v.IsValid() and len_v.IsValid()):
        return "<uninitialized Vec>"
    cap = _u64(cap_v)
    length = _u64(len_v)
    if length > cap or length > MAX_COLLECTION_ITEMS or (length > 0 and _u64(at_v) == 0):
        return "<uninitialized Vec>"
    return f"Vec(len={length})"


class SliceSynthProvider:
    def __init__(self, valobj, internal_dict) -> None:
        self.valobj = valobj
        self.at = None
        self.elem_type = None
        self.elem_size = 0
        self.length = 0
        self.valid = False
        self.update()

    def update(self) -> bool:
        val = self.valobj.GetNonSyntheticValue()
        at_v = val.GetChildMemberWithName("at")
        len_v = val.GetChildMemberWithName("len")
        if not (at_v.IsValid() and len_v.IsValid()):
            self.valid = False
            self.length = 0
            return False
        length = _u64(len_v)
        addr = _u64(at_v)
        if length > MAX_COLLECTION_ITEMS or (length > 0 and addr == 0):
            self.valid = False
            self.length = 0
            return False
        self.at = at_v
        self.elem_type = at_v.GetType().GetPointeeType()
        self.elem_size = self.elem_type.GetByteSize()
        self.length = length
        self.valid = True
        return False

    def num_children(self) -> int:
        return self.length if self.valid else 0

    def has_children(self) -> bool:
        return self.valid and self.length > 0

    def get_child_index(self, name: str) -> int:
        if name.startswith("[") and name.endswith("]"):
            try:
                return int(name[1:-1])
            except ValueError:
                return -1
        return -1

    def get_child_at_index(self, index: int):
        if not self.valid or index < 0 or index >= self.length or self.at is None:
            return None
        addr = _u64(self.at) + index * self.elem_size
        return self.at.CreateValueFromAddress(f"[{index}]", addr, self.elem_type)


def slice_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    tname = _strip_type_prefix(val.GetType().GetName() or "")
    prefix = f"&mut [{_extract_single_generic(tname)}]" if tname.startswith("SliceMut<") else f"&[{_extract_single_generic(tname)}]"
    at_v = val.GetChildMemberWithName("at")
    len_v = val.GetChildMemberWithName("len")
    if not (at_v.IsValid() and len_v.IsValid()):
        return f"<uninitialized {prefix}>"
    length = _u64(len_v)
    if length > MAX_COLLECTION_ITEMS or (length > 0 and _u64(at_v) == 0):
        return f"<uninitialized {prefix}>"
    return f"{prefix}(len={length})"


class HashMapSynthProvider:
    def __init__(self, valobj, internal_dict) -> None:
        self.valobj = valobj
        self.entries: List = []
        self.valid = False
        self.update()

    def update(self) -> bool:
        self.entries = []
        self.valid = False
        val = self.valobj.GetNonSyntheticValue()
        count_v = val.GetChildMemberWithName("count")
        tags_v = val.GetChildMemberWithName("tags")
        pairs_v = val.GetChildMemberWithName("pairs")
        if not (count_v.IsValid() and tags_v.IsValid() and pairs_v.IsValid()):
            return False
        count = _u64(count_v)
        tags_at = tags_v.GetChildMemberWithName("at")
        tags_len = _u64(tags_v.GetChildMemberWithName("len"))
        pairs_at = pairs_v.GetChildMemberWithName("at")
        pairs_cap = _u64(pairs_v.GetChildMemberWithName("cap"))
        if count > MAX_COLLECTION_ITEMS or tags_len < 8:
            return False
        slots = tags_len - 8
        if slots == 0 or (slots & (slots - 1)) != 0 or slots > MAX_HASHMAP_SLOTS:
            return False
        if count > slots or pairs_cap < slots:
            return False
        self.valid = True
        if count == 0:
            return False
        tags_addr = _u64(tags_at)
        pairs_addr = _u64(pairs_at)
        if tags_addr == 0 or pairs_addr == 0:
            self.valid = False
            return False
        res = _read_process_bytes(val, tags_addr, slots)
        if res is None:
            return False
        raw_tags = res[0]
        pair_type = pairs_at.GetType().GetPointeeType()
        pair_size = pair_type.GetByteSize()
        for i in range(slots):
            if (raw_tags[i] & 0x80) != 0:
                entry = pairs_at.CreateValueFromAddress(
                    f"[{len(self.entries)}]", pairs_addr + i * pair_size, pair_type
                )
                self.entries.append(entry)
                if len(self.entries) >= count:
                    break
        return False

    def num_children(self) -> int:
        return len(self.entries) if self.valid else 0

    def has_children(self) -> bool:
        return self.valid and len(self.entries) > 0

    def get_child_index(self, name: str) -> int:
        if name.startswith("[") and name.endswith("]"):
            try:
                return int(name[1:-1])
            except ValueError:
                return -1
        return -1

    def get_child_at_index(self, index: int):
        if 0 <= index < len(self.entries):
            return self.entries[index]
        return None


def hashmap_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    count_v = val.GetChildMemberWithName("count")
    tags_v = val.GetChildMemberWithName("tags")
    if not (count_v.IsValid() and tags_v.IsValid()):
        return "<uninitialized HashMap>"
    count = _u64(count_v)
    tags_len = _u64(tags_v.GetChildMemberWithName("len"))
    if count > MAX_COLLECTION_ITEMS or tags_len < 8 or count > (tags_len - 8):
        return "<uninitialized HashMap>"
    return f"HashMap(len={count})"


class BTreeMapSynthProvider:
    def __init__(self, valobj, internal_dict) -> None:
        self.valobj = valobj
        self.entries: List = []
        self.valid = False
        self.update()

    def _walk(
        self,
        ni: int,
        used: int,
        knodes_v,
        knodes_addr: int,
        knode_type,
        knode_size: int,
        vals_v,
        vals_addr: int,
        val_type,
        val_size: int,
        limit: int,
        depth: int,
        visited: set,
    ) -> None:
        if depth > MAX_BTREE_DEPTH or len(self.entries) >= limit:
            return
        if ni >= used or ni in visited:
            return
        visited.add(ni)
        node = knodes_v.CreateValueFromAddress(f"node_{ni}", knodes_addr + ni * knode_size, knode_type)
        if not node.IsValid():
            return
        klen_v = node.GetChildMemberWithName("klen")
        leaf_v = node.GetChildMemberWithName("is_leaf")
        keys_v = node.GetChildMemberWithName("keys")
        children_v = node.GetChildMemberWithName("children")
        if not (klen_v.IsValid() and leaf_v.IsValid() and keys_v.IsValid() and children_v.IsValid()):
            return
        klen = klen_v.GetValueAsUnsigned(0) & 0xFFFF
        is_leaf = (leaf_v.GetValueAsUnsigned(1) & 0xFFFF) != 0
        if klen > BTREE_KEY_CAP:
            return
        for ki in range(klen):
            if not is_leaf:
                c_idx = children_v.GetChildAtIndex(ki).GetValueAsUnsigned(0) & 0xFFFFFFFF
                self._walk(
                    c_idx, used, knodes_v, knodes_addr, knode_type, knode_size,
                    vals_v, vals_addr, val_type, val_size, limit, depth + 1, visited,
                )
                if len(self.entries) >= limit:
                    return
            k_val = keys_v.GetChildAtIndex(ki)
            idx = len(self.entries)
            if vals_addr != 0 and val_size > 0:
                v_val = vals_v.CreateValueFromAddress(
                    f"[{idx}]", vals_addr + (ni * BTREE_KEY_CAP + ki) * val_size, val_type
                )
                self.entries.append(v_val)
            else:
                self.entries.append(k_val)
            if len(self.entries) >= limit:
                return
        if not is_leaf:
            c_idx = children_v.GetChildAtIndex(klen).GetValueAsUnsigned(0) & 0xFFFFFFFF
            self._walk(
                c_idx, used, knodes_v, knodes_addr, knode_type, knode_size,
                vals_v, vals_addr, val_type, val_size, limit, depth + 1, visited,
            )

    def update(self) -> bool:
        self.entries = []
        self.valid = False
        val = self.valobj.GetNonSyntheticValue()
        len_v = val.GetChildMemberWithName("len")
        root_v = val.GetChildMemberWithName("root")
        used_v = val.GetChildMemberWithName("used")
        cap_v = val.GetChildMemberWithName("cap")
        knodes_v = val.GetChildMemberWithName("knodes")
        vals_v = val.GetChildMemberWithName("vals")
        if not (len_v.IsValid() and root_v.IsValid() and used_v.IsValid() and cap_v.IsValid() and knodes_v.IsValid()):
            return False
        length = _u64(len_v)
        root = _u64(root_v)
        used = _u64(used_v)
        cap = _u64(cap_v)
        if length > MAX_COLLECTION_ITEMS or used > cap:
            return False
        self.valid = True
        if length == 0 or root == NO_NODE:
            return False
        knodes_addr = _u64(knodes_v)
        if root >= used or knodes_addr == 0:
            self.valid = False
            return False
        knode_type = knodes_v.GetType().GetPointeeType()
        knode_size = knode_type.GetByteSize()
        vals_addr = _u64(vals_v) if vals_v.IsValid() else 0
        val_type = vals_v.GetType().GetPointeeType() if vals_v.IsValid() else None
        val_size = val_type.GetByteSize() if val_type is not None else 0
        self._walk(
            root, used, knodes_v, knodes_addr, knode_type, knode_size,
            vals_v, vals_addr, val_type, val_size, length, 0, set(),
        )
        return False

    def num_children(self) -> int:
        return len(self.entries) if self.valid else 0

    def has_children(self) -> bool:
        return self.valid and len(self.entries) > 0

    def get_child_index(self, name: str) -> int:
        if name.startswith("[") and name.endswith("]"):
            try:
                return int(name[1:-1])
            except ValueError:
                return -1
        return -1

    def get_child_at_index(self, index: int):
        if 0 <= index < len(self.entries):
            return self.entries[index]
        return None


def btreemap_summary(valobj, internal_dict) -> str:
    val = valobj.GetNonSyntheticValue()
    len_v = val.GetChildMemberWithName("len")
    used_v = val.GetChildMemberWithName("used")
    cap_v = val.GetChildMemberWithName("cap")
    if not (len_v.IsValid() and used_v.IsValid() and cap_v.IsValid()):
        return "<uninitialized BTreeMap>"
    length = _u64(len_v)
    if length > MAX_COLLECTION_ITEMS or _u64(used_v) > _u64(cap_v):
        return "<uninitialized BTreeMap>"
    return f"BTreeMap(len={length})"


def __lldb_init_module(debugger, internal_dict) -> None:
    cat = "glorious"
    mod = __name__
    cmds = [
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*String$" -F {mod}.string_summary',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*StrRef$" -F {mod}.strref_summary',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Bool$" -F {mod}.bool_summary',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Option<.*>$" -F {mod}.option_summary',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Result<.*>$" -F {mod}.result_summary',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Vec<.*>$" -F {mod}.vec_summary',
        f'type synthetic add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Vec<.*>$" -l {mod}.VecSynthProvider',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Slice(?:Ref|Mut)<.*>$" -F {mod}.slice_summary',
        f'type synthetic add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*Slice(?:Ref|Mut)<.*>$" -l {mod}.SliceSynthProvider',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*HashMap<.*>$" -F {mod}.hashmap_summary',
        f'type synthetic add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*HashMap<.*>$" -l {mod}.HashMapSynthProvider',
        f'type summary add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*BTreeMap<.*>$" -F {mod}.btreemap_summary',
        f'type synthetic add -w {cat} -x "^(?:[A-Za-z_][A-Za-z0-9_]*::)*BTreeMap<.*>$" -l {mod}.BTreeMapSynthProvider',
        f"type category enable {cat}",
    ]
    for cmd in cmds:
        debugger.HandleCommand(cmd)
