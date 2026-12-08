"""heap_fields.py ROOT: the heap-field gate (CONN-EVCAP2, docs/rca/2026-12-08-conn-events-capacity.md, class C10).

Every field of quic's `Connection` (crates/quic/src/conn/mod.rs) and `Streams` (crates/quic/src/streams/mod.rs) is a
row of tools/heap-fields.tsv: `struct  field  capacity  mem-term`. A field that owns no heap memory has `-` in both.
A field that does names (i) its capacity: an identifier that must occur in quic's src/ (the constant or spec fn its
wf bounds it by), and (ii) its term in `lemma_conn_mem_parts` (crates/quic/src/api/cost.rs): a phrase that must occur
in that lemma's doc comment. Either may instead be `carryover:<id>` naming an open docs/carryovers.tsv row (a known
gap). Fails on a field with no row, a row naming no field, a capacity or term not found, or a carryover not open.

Limits (carryover sc-mem-parts-fields, which replaces this script by a Verus obligation): it is syntactic. It reads
the two structs' top-level fields only, not their field types' own fields; whether a field owns heap memory is the
row's word, not checked; a capacity or term is checked to occur, not to be the one wf proves or the sum counts.
"""
import re
import sys

STRUCTS = {
    "Connection": "crates/quic/src/conn/mod.rs",
    "Streams": "crates/quic/src/streams/mod.rs",
}
COST = "crates/quic/src/api/cost.rs"
TABLE = "tools/heap-fields.tsv"


def die(msg):
    print("heap-fields: " + msg)
    sys.exit(1)


def read(root, p):
    try:
        return open(root + "/" + p, encoding="utf-8").read()
    except OSError:
        die("cannot read " + p)


def fields(text, name, path):
    m = re.search(r"^pub struct %s \{\n(.*?)^\}" % name, text, re.S | re.M)
    if not m:
        die("no `pub struct %s {` in %s" % (name, path))
    return re.findall(r"^    (?:pub(?:\([a-z]+\))? )?([a-z_0-9]+):", m.group(1), re.M)


def main(root):
    import os
    src = ""
    for d, _, fs in os.walk(root + "/crates/quic/src"):
        for f in sorted(fs):
            if f.endswith(".rs"):
                src += open(os.path.join(d, f), encoding="utf-8").read()
    cost = read(root, COST)
    m = re.search(r"((?:^///.*\n)+)pub proof fn lemma_conn_mem_parts\(", cost, re.M)
    if not m:
        die("no doc-commented `lemma_conn_mem_parts` in " + COST)
    doc = " ".join(l[3:].strip() for l in m.group(1).split("\n"))
    open_rows = set()
    for l in read(root, "docs/carryovers.tsv").split("\n")[1:]:
        f = l.split("\t")
        if len(f) >= 3 and f[2] == "open":
            open_rows.add(f[0])
    rows = {}
    for i, l in enumerate(read(root, TABLE).split("\n"), 1):
        if not l or l.startswith("#"):
            continue
        f = l.split("\t")
        if len(f) != 4:
            die("%s:%d: expected 4 tab-separated columns" % (TABLE, i))
        if (f[0], f[1]) in rows:
            die("%s:%d: %s.%s listed twice" % (TABLE, i, f[0], f[1]))
        rows[(f[0], f[1])] = (i, f[2], f[3])
    errs = []
    seen = set()
    for name, path in STRUCTS.items():
        for fld in fields(read(root, path), name, path):
            seen.add((name, fld))
            if (name, fld) not in rows:
                errs.append("%s.%s (%s) has no row in %s" % (name, fld, path, TABLE))
    for (name, fld), (i, cap, term) in sorted(rows.items(), key=lambda r: r[1][0]):
        where = "%s:%d: %s.%s" % (TABLE, i, name, fld)
        if (name, fld) not in seen:
            errs.append(where + " names no field of " + STRUCTS.get(name, "a gated struct"))
            continue
        if (cap == "-") != (term == "-"):
            errs.append(where + ": capacity and term must be both `-` (no heap) or both given")
            continue
        for kind, v in (("capacity", cap), ("term", term)):
            if v == "-":
                continue
            if v.startswith("carryover:"):
                if v[len("carryover:"):] not in open_rows:
                    errs.append("%s: %s cites %s, not an open carryover row" % (where, kind, v))
            elif kind == "capacity" and not re.search(r"\b%s\b" % re.escape(v), src):
                errs.append("%s: capacity `%s` does not occur in crates/quic/src" % (where, v))
            elif kind == "term" and v not in doc:
                errs.append("%s: term `%s` is not in lemma_conn_mem_parts' doc comment" % (where, v))
    if errs:
        die("\n".join(errs))
    print("heap-fields: %d fields, %d owning heap" % (len(seen), sum(1 for r in rows.values() if r[1] != "-")))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else ".")
