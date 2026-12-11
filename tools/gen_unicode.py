#!/usr/bin/env python3
"""Writes src/unicode_tables.clvr: the Unicode data of Rust's regex-syntax, as compact
constant tables for Clever.

The data is not derived from the UCD here: it is read from the generated tables of the
exact regex-syntax version the oracle pins (tests/oracle/Cargo.lock), so every class is
bit for bit the one Rust regex 1.13.2 uses (Unicode 16.0.0 for regex-syntax 0.8.12).

    tools/gen_unicode.py [REGEX_SYNTAX_SRC_DIR]

Tables written (all sorted, so lookups binary search):
  U_RANGES     every range set, concatenated: per range, varint(lo - prev), varint(hi - lo),
               prev = hi + 1 of the range before (0 first). Deltas make every set sorted
               and disjoint by construction.
  U_SET_OFF    per set: its first byte in U_RANGES; U_SET_LEN its number of ranges
  U_NAMES      the normalized names (UAX44-LM3, regex-syntax's symbolic_name_normalize)
  U_BIN_*      binary queries (\\pL, \\p{Greek}, \\p{Alphabetic}): normalized key -> result
  U_PROP_*     property names of \\p{name=value}: normalized key -> property id
  U_VAL_*      (property id, normalized value) -> result
  U_CF_*       simple case folding: key -> the other members of its equivalence class
  U_WORD_*     the \\w ranges (PERL_WORD) as plain arrays, for word boundaries at search time
  U_UCPWORD_*  the same for PCRE mode's \\w (PCRE2 with UCP: L, N, Mn, Pc)

A result (U16) is kind << 12 | id: 1 set id, 2 ages 0..id (union, chronological),
3 Any, 4 ASCII, 5 the complement of set id (Assigned). 0: not found (an error).
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def syntax_dir():
    if len(sys.argv) > 1:
        return sys.argv[1]
    lock = open(os.path.join(ROOT, "tests", "oracle", "Cargo.lock")).read()
    m = re.search(r'name = "regex-syntax"\nversion = "([^"]+)"', lock)
    ver = m.group(1)
    reg = os.path.expanduser("~/.cargo/registry/src")
    for idx in sorted(os.listdir(reg)):
        d = os.path.join(reg, idx, f"regex-syntax-{ver}", "src")
        if os.path.isdir(d):
            return d
    sys.exit(f"regex-syntax {ver} not in {reg}: run `cargo fetch` in tests/oracle")


SRC = syntax_dir()
TAB = os.path.join(SRC, "unicode_tables")

# ---------------------------------------------------------------- a small Rust tokenizer

TOK = re.compile(r"""
    (?P<ws>\s+|//[^\n]*)
  | (?P<chr>'(?:\\u\{[0-9A-Fa-f]+\}|\\x[0-9A-Fa-f]{2}|\\.|[^'\\])')
  | (?P<str>"(?:\\.|[^"\\])*")
  | (?P<id>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<p>&'static|[\[\]\(\)\{\},;:=&<>])
""", re.X)


def tokens(src):
    out, i = [], 0
    while i < len(src):
        m = TOK.match(src, i)
        if not m:
            raise SystemExit(f"tokenizer stuck at {src[i:i + 40]!r}")
        i = m.end()
        k = m.lastgroup
        if k == "ws":
            continue
        out.append((k, m.group(k)))
    return out


def char_value(lit):
    s = lit[1:-1]
    if s.startswith("\\u{"):
        return int(s[3:-1], 16)
    if s.startswith("\\x"):
        return int(s[2:], 16)
    esc = {"\\0": 0, "\\t": 9, "\\n": 10, "\\r": 13, "\\'": 39, "\\\\": 92, '\\"': 34}
    if s in esc:
        return esc[s]
    if len(s) != 1:
        raise SystemExit(f"bad char literal {lit}")
    return ord(s)


def parse_consts(path):
    """pub const NAME: TYPE = VALUE; -> {NAME: value}, values as nested Python data."""
    toks = tokens(open(path, encoding="utf-8").read())
    consts, i = {}, 0
    while i < len(toks):
        if toks[i] == ("id", "pub") and toks[i + 1] == ("id", "const"):
            name = toks[i + 2][1]
            j = i + 3
            while toks[j] != ("p", "="):
                j += 1
            val, j = value(toks, j + 1)
            if toks[j] != ("p", ";"):
                raise SystemExit(f"{path}: expected ; after {name}")
            consts[name] = val
            i = j + 1
        else:
            i += 1
    return consts


def value(toks, j):
    k, t = toks[j]
    if t == "&":
        return value(toks, j + 1)
    if t == "[":
        items, j = [], j + 1
        while toks[j] != ("p", "]"):
            v, j = value(toks, j)
            items.append(v)
            if toks[j] == ("p", ","):
                j += 1
        return items, j + 1
    if t == "(":
        items, j = [], j + 1
        while toks[j] != ("p", ")"):
            v, j = value(toks, j)
            items.append(v)
            if toks[j] == ("p", ","):
                j += 1
        return tuple(items), j + 1
    if k == "chr":
        return ("char", char_value(t)), j + 1
    if k == "str":
        return ("str", t[1:-1]), j + 1
    if k == "id":
        return ("ref", t), j + 1
    raise SystemExit(f"unexpected token {t}")


def ranges_of(v, consts):
    if isinstance(v, tuple) and len(v) == 2 and v[0] == "ref":
        v = consts[v[1]]
    out = []
    for (a, b) in v:
        assert a[0] == "char" and b[0] == "char"
        out.append((a[1], b[1]))
    return out


def by_name(fname):
    consts = parse_consts(os.path.join(TAB, fname))
    out = {}
    for (n, r) in consts["BY_NAME"]:
        out[n[1]] = ranges_of(r, consts)
    return out, consts


def check_set(name, rs):
    prev = -1
    for (a, b) in rs:
        if not (a > prev and b >= a and b <= 0x10FFFF):
            raise SystemExit(f"{name}: unsorted or overlapping range {a:X}-{b:X}")
        if 0xD800 <= a <= 0xDFFF or 0xD800 <= b <= 0xDFFF:
            raise SystemExit(f"{name}: a surrogate bound in {a:X}-{b:X}")
        prev = b


# ---------------------------------------------------------------- the data regex uses

# regex 1.13.2 enables every unicode-* feature, so: \w PERL_WORD, \d the general category
# Decimal_Number, \s the boolean property White_Space (unicode.rs: perl_word, perl_digit,
# perl_space)
gencat, _ = by_name("general_category.rs")
script, _ = by_name("script.rs")
scx, _ = by_name("script_extension.rs")
boolp, _ = by_name("property_bool.rs")
age, _ = by_name("age.rs")
gcb, _ = by_name("grapheme_cluster_break.rs")
wb, _ = by_name("word_break.rs")
sb, _ = by_name("sentence_break.rs")
pw = parse_consts(os.path.join(TAB, "perl_word.rs"))
PERL_WORD = ranges_of(pw["PERL_WORD"], pw)

pn = parse_consts(os.path.join(TAB, "property_names.rs"))["PROPERTY_NAMES"]
PROPERTY_NAMES = {a[1]: b[1] for (a, b) in pn}
pv = parse_consts(os.path.join(TAB, "property_values.rs"))["PROPERTY_VALUES"]
PROPERTY_VALUES = {p[1]: {a[1]: b[1] for (a, b) in vals} for (p, vals) in pv}
cfs = parse_consts(os.path.join(TAB, "case_folding_simple.rs"))["CASE_FOLDING_SIMPLE"]
CASE_FOLD = [(k[1], [c[1] for c in vs]) for (k, vs) in cfs]

AGES = ["V1_1", "V2_0", "V2_1", "V3_0", "V3_1", "V3_2", "V4_0", "V4_1", "V5_0", "V5_1",
        "V5_2", "V6_0", "V6_1", "V6_2", "V6_3", "V7_0", "V8_0", "V9_0", "V10_0", "V11_0",
        "V12_0", "V12_1", "V13_0", "V14_0", "V15_0", "V15_1", "V16_0"]
assert sorted(AGES) == sorted(age.keys()), "unicode.rs's AGES list is out of sync"

# ---------------------------------------------------------------- sets

sets, set_ids = [], {}


def set_id(key, rs):
    if key not in set_ids:
        check_set(key, rs)
        set_ids[key] = len(sets)
        sets.append(rs)
    return set_ids[key]


S_WORD = set_id("perl:word", PERL_WORD)
S_DIGIT = set_id("gc:Decimal_Number", gencat["Decimal_Number"])
S_SPACE = set_id("bool:White_Space", boolp["White_Space"])
AGE_IDS = [set_id("age:" + a, age[a]) for a in AGES]
for n in sorted(gencat):
    set_id("gc:" + n, gencat[n])
for n in sorted(script):
    set_id("sc:" + n, script[n])
for n in sorted(scx):
    set_id("scx:" + n, scx[n])
for n in sorted(boolp):
    set_id("bool:" + n, boolp[n])
for n in sorted(gcb):
    set_id("gcb:" + n, gcb[n])
for n in sorted(wb):
    set_id("wb:" + n, wb[n])
for n in sorted(sb):
    set_id("sb:" + n, sb[n])


def union(*sets_):
    out = []
    for (a, b) in sorted(r for rs in sets_ for r in rs):
        if out and a <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


# PCRE mode's \w (flag 128 with Unicode): PCRE2 with PCRE2_UCP, as ripgrep -P uses it, has
# \w = [\p{L}\p{N}\p{Mn}\p{Pc}] (pcre2_internal.h, ucp_gentype checks of PCRE2 10.43 on)
UCP_WORD = union(gencat["Letter"], gencat["Number"], gencat["Nonspacing_Mark"], gencat["Connector_Punctuation"])
S_UCPWORD = set_id("pcre:word", UCP_WORD)

K_SET, K_AGE, K_ANY, K_ASCII, K_NEG = 1, 2, 3, 4, 5


def res(kind, i=0):
    assert i < 4096
    return kind << 12 | i


# ---------------------------------------------------------------- resolution (unicode.rs)

def canonical_gencat(v):
    if v == "any":
        return "Any"
    if v == "assigned":
        return "Assigned"
    if v == "ascii":
        return "ASCII"
    return PROPERTY_VALUES["General_Category"].get(v)


def gencat_result(name):
    if name == "Decimal_Number":
        return res(K_SET, S_DIGIT)
    if name == "ASCII":
        return res(K_ASCII)
    if name == "Any":
        return res(K_ANY)
    if name == "Assigned":
        return res(K_NEG, set_ids["gc:Unassigned"])
    if name in gencat:
        return res(K_SET, set_ids["gc:" + name])
    return 0


def bool_result(name):
    if name == "Decimal_Number":
        return res(K_SET, S_DIGIT)
    if name == "White_Space":
        return res(K_SET, S_SPACE)
    if name in boolp:
        return res(K_SET, set_ids["bool:" + name])
    return 0


def canonical_binary(norm):
    if norm not in ("cf", "sc", "lc"):
        canon = PROPERTY_NAMES.get(norm)
        if canon is not None:
            return bool_result(canon)
    g = canonical_gencat(norm)
    if g is not None:
        return gencat_result(g)
    s = PROPERTY_VALUES["Script"].get(norm)
    if s is not None:
        return res(K_SET, set_ids["sc:" + s]) if s in script else 0
    return 0


bin_keys = set(PROPERTY_NAMES) | set(PROPERTY_VALUES["General_Category"]) | {"any", "assigned", "ascii"}
bin_keys |= set(PROPERTY_VALUES["Script"])
BIN = {k: canonical_binary(k) for k in bin_keys}
BIN = {k: v for k, v in BIN.items() if v != 0}

P_GC, P_SC, P_SCX, P_AGE, P_GCB, P_WB, P_SB = 1, 2, 3, 4, 5, 6, 7
PROP_OF = {"General_Category": P_GC, "Script": P_SC, "Script_Extensions": P_SCX, "Age": P_AGE,
           "Grapheme_Cluster_Break": P_GCB, "Word_Break": P_WB, "Sentence_Break": P_SB}
PROP = {}
for k, canon in PROPERTY_NAMES.items():
    if canon in PROP_OF:
        PROP[k] = PROP_OF[canon]
VAL = {}
for k, v in PROPERTY_VALUES["General_Category"].items():
    VAL[(P_GC, k)] = gencat_result(v)
for k in ("any", "assigned", "ascii"):
    VAL[(P_GC, k)] = gencat_result(canonical_gencat(k))
for k, v in PROPERTY_VALUES["Script"].items():
    VAL[(P_SC, k)] = res(K_SET, set_ids["sc:" + v]) if v in script else 0
for k, v in PROPERTY_VALUES.get("Script_Extensions", {}).items():
    VAL[(P_SCX, k)] = res(K_SET, set_ids["scx:" + v]) if v in scx else 0
for k, v in PROPERTY_VALUES["Age"].items():
    VAL[(P_AGE, k)] = res(K_AGE, AGES.index(v)) if v in AGES else 0
for (pid, tab, name) in ((P_GCB, gcb, "Grapheme_Cluster_Break"), (P_WB, wb, "Word_Break"), (P_SB, sb, "Sentence_Break")):
    for k, v in PROPERTY_VALUES[name].items():
        pre = {P_GCB: "gcb:", P_WB: "wb:", P_SB: "sb:"}[pid]
        VAL[(pid, k)] = res(K_SET, set_ids[pre + v]) if v in tab else 0
VAL = {k: v for k, v in VAL.items() if v != 0}

# ---------------------------------------------------------------- encoding


def varint(x, out):
    while x >= 0x80:
        out.append(0x80 | (x & 0x7F))
        x >>= 7
    out.append(x)


ranges = bytearray()
set_off, set_len = [], []
for rs in sets:
    set_off.append(len(ranges))
    set_len.append(len(rs))
    prev = 0
    for (a, b) in rs:
        varint(a - prev, ranges)
        varint(b - a, ranges)
        prev = b + 1
assert max(set_len) < 65536

names = bytearray()
name_at = {}


def name_ref(s):
    b = s.encode()
    assert len(b) < 256 and all(c < 128 for c in b)
    if s not in name_at:
        name_at[s] = len(names)
        names.extend(b)
    return name_at[s] << 8 | len(b)


# sorted by bytes (the parser compares bytes)
bin_sorted = sorted(BIN.items(), key=lambda kv: kv[0].encode())
prop_sorted = sorted(PROP.items(), key=lambda kv: kv[0].encode())
val_sorted = sorted(VAL.items(), key=lambda kv: (kv[0][0], kv[0][1].encode()))
bin_key = [name_ref(k) for k, _ in bin_sorted]
prop_key = [name_ref(k) for k, _ in prop_sorted]
val_key = [name_ref(k[1]) for k, _ in val_sorted]

cf_key, cf_start, cf_val = [], [], []
prev = -1
for (k, vs) in CASE_FOLD:
    assert k > prev and 1 <= len(vs) <= 3
    prev = k
    cf_key.append(k)
    cf_start.append(len(cf_val))
    cf_val.extend(vs)
cf_start.append(len(cf_val))


def getter(name, n):
    # a guarded read: out of range reads 0, so no bounds trap is left (mem.clvr's rule)
    g = "t" + "".join(w.capitalize() for w in name[2:].lower().split("_"))
    return f"inline fun {g}(i: U64): U64 = if (i < {n}u64) {{ {name}[i].toU64() }} else {{ 0u64 }}\n\n"


def arr(name, ty, vals, per=16):
    rows = []
    for i in range(0, len(vals), per):
        rows.append("  " + ", ".join(f"{v}{ty.lower()}" for v in vals[i:i + per]))
    return f"const {name}: Array<{ty}, {len(vals)}> = [\n" + ",\n".join(rows) + "\n]\n" + getter(name, len(vals))


def hexarr(name, ty, vals, per=12):
    rows = []
    for i in range(0, len(vals), per):
        rows.append("  " + ", ".join(f"0x{v:X}{ty.lower()}" for v in vals[i:i + per]))
    return f"const {name}: Array<{ty}, {len(vals)}> = [\n" + ",\n".join(rows) + "\n]\n" + getter(name, len(vals))


ver = os.path.basename(os.path.dirname(SRC))
uver = re.search(r"Unicode version: ([0-9]+(?:\.[0-9]+)*)", open(os.path.join(TAB, "perl_word.rs")).read()).group(1)
out = [f"""package regex

// GENERATED by tools/gen_unicode.py from {ver}'s unicode_tables (Unicode {uver}); do not edit.
// The data is from the Unicode Character Database (docs/LICENSE-UNICODE), as generated for
// regex-syntax by ucd-generate. {len(sets)} sets, {sum(set_len)} ranges, {len(CASE_FOLD)} case folding entries.

const U_NSETS: U64 = {len(sets)}u64
const U_SET_WORD: U64 = {S_WORD}u64
const U_SET_UCPWORD: U64 = {S_UCPWORD}u64
const U_SET_DIGIT: U64 = {S_DIGIT}u64
const U_SET_SPACE: U64 = {S_SPACE}u64
const U_SET_AGE0: U64 = {AGE_IDS[0]}u64
const U_SET_ALPHA: U64 = {set_ids['bool:Alphabetic']}u64
const U_SET_NUMBER: U64 = {set_ids['gc:Number']}u64
const U_NAGES: U64 = {len(AGES)}u64
const U_RANGES_LEN: U64 = {len(ranges)}u64
const U_NBIN: U64 = {len(bin_key)}u64
const U_NPROP: U64 = {len(prop_key)}u64
const U_NVAL: U64 = {len(val_key)}u64
const U_NCF: U64 = {len(cf_key)}u64
const U_NCFV: U64 = {len(cf_val)}u64
const U_NWORD: U64 = {len(PERL_WORD)}u64
const U_NUCPWORD: U64 = {len(UCP_WORD)}u64
const U_NNAMES: U64 = {len(names)}u64
const UR_SET: U64 = {K_SET}u64
const UR_AGE: U64 = {K_AGE}u64
const UR_ANY: U64 = {K_ANY}u64
const UR_ASCII: U64 = {K_ASCII}u64
const UR_NEG: U64 = {K_NEG}u64
"""]
for k, v in PROP_OF.items():
    out.append(f"const UP_{ {'General_Category':'GC','Script':'SC','Script_Extensions':'SCX','Age':'AGE','Grapheme_Cluster_Break':'GCB','Word_Break':'WB','Sentence_Break':'SB'}[k] }: U64 = {v}u64\n")
out.append("\n")
out.append(arr("U_RANGES", "U8", list(ranges), 24))
out.append(arr("U_SET_OFF", "U32", set_off))
out.append(arr("U_SET_LEN", "U16", set_len))
out.append(arr("U_NAMES", "U8", list(names), 24))
out.append(hexarr("U_BIN_KEY", "U32", bin_key))
out.append(hexarr("U_BIN_VAL", "U16", [v for _, v in bin_sorted]))
out.append(hexarr("U_PROP_KEY", "U32", prop_key))
out.append(arr("U_PROP_VAL", "U8", [v for _, v in prop_sorted]))
out.append(hexarr("U_VAL_KEY", "U32", val_key))
out.append(arr("U_VAL_PROP", "U8", [k[0] for k, _ in val_sorted]))
out.append(hexarr("U_VAL_VAL", "U16", [v for _, v in val_sorted]))
out.append(hexarr("U_CF_KEY", "U32", cf_key))
out.append(arr("U_CF_START", "U16", cf_start))
out.append(hexarr("U_CF_VAL", "U32", cf_val))
bmp = [0] * 1024
for (a, b) in PERL_WORD:
    for c in range(a, min(b, 0xFFFF) + 1):
        bmp[c >> 6] |= 1 << (c & 63)
out.append(hexarr("U_WORD_BMP", "U64", bmp, 6))
out.append(hexarr("U_WORD_LO", "U32", [a for a, _ in PERL_WORD]))
out.append(hexarr("U_WORD_HI", "U32", [b for _, b in PERL_WORD]))
bmp = [0] * 1024
for (a, b) in UCP_WORD:
    for c in range(a, min(b, 0xFFFF) + 1):
        bmp[c >> 6] |= 1 << (c & 63)
out.append(hexarr("U_UCPWORD_BMP", "U64", bmp, 6))
out.append(hexarr("U_UCPWORD_LO", "U32", [a for a, _ in UCP_WORD]))
out.append(hexarr("U_UCPWORD_HI", "U32", [b for _, b in UCP_WORD]))
open(os.path.join(ROOT, "src", "unicode_tables.clvr"), "w").write("".join(out))

# a listing for the table checks (tests/oracle reads it): every query the tables resolve
with open(os.path.join(ROOT, "tests", "cases", "uclass.lst"), "w") as f:
    f.write("# GENERATED by tools/gen_unicode.py: every \\p{..} query the tables resolve, and\n")
    f.write("# a sample of the ones they reject (the oracle checks each class exactly)\n")
    for k, _ in bin_sorted:
        f.write(f"\\p{{{k}}}\n")
    inv_prop = {}
    for k, p in prop_sorted:
        inv_prop.setdefault(p, k)
    for (p, k), _ in val_sorted:
        f.write(f"\\p{{{inv_prop[p]}={k}}}\n")
    # simple case folding: every key alone, folded ranges (windows over the keys, every
    # 7th key to the 9th after), folded properties and their negations, nested classes
    for (k, _) in CASE_FOLD:
        f.write(f"(?i)\\x{{{k:x}}}\n")
    for i in range(0, len(CASE_FOLD) - 9, 7):
        a, b = CASE_FOLD[i][0], CASE_FOLD[i + 9][0]
        f.write(f"(?i)[\\x{{{a:x}}}-\\x{{{b:x}}}]\n")
        f.write(f"(?i)[^\\x{{{a:x}}}-\\x{{{b:x}}}]\n")
    for q in ["Lu", "Ll", "Lt", "L", "Greek", "Cyrillic", "Latin", "Armenian", "Cherokee", "Deseret", "Glagolitic",
              "Uppercase", "Lowercase", "Cased", "Changes_When_Casefolded", "sc=Coptic", "gc=Lt", "age=1.1"]:
        f.write(f"(?i)\\p{{{q}}}\n(?i)\\P{{{q}}}\n(?i)[\\p{{{q}}}&&\\p{{Ll}}]\n(?i)[^\\p{{{q}}}a-z]\n")
    for q in ["[k-s]", "[K]", "[ſ]", "[σς]", "[Σ]", "[ǅ]", "[İı]", "[ß]", "[ẞ]", "[\\x{212a}-\\x{212b}]", "[a-z&&[^k]]",
              "[\\w--[a-z]]", "[^\\W\\d]", "[α-ωα-ω]", "[\\x{10400}-\\x{1044f}]", "[[:alpha:]]", "[[:^upper:]]",
              "[\\x{1e9e}]", "[\\x{1c4}-\\x{1cc}]", "[\\x{100}-\\x{17f}~~\\x{120}-\\x{1ff}]"]:
        f.write(f"(?i){q}\n{q}\n")
    f.write("\\w\n\\W\n\\d\n\\D\n\\s\n\\S\n.\n(?s).\n(?i)\\w\n(?i)\\W\n[\\w\\s]\n[^\\w\\s]\n")
print(f"{ver} (Unicode {uver}): {len(sets)} sets, {sum(set_len)} ranges in {len(ranges)} bytes; "
      f"{len(bin_key)} binary keys, {len(prop_key)} property keys, {len(val_key)} values; "
      f"{len(CASE_FOLD)} folds ({len(cf_val)} values); names {len(names)} bytes")
