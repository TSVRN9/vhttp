#!/usr/bin/env python3
"""Generate crates/h3/src/qpack/static_sum.rs from static_table.rs (an unverified generator: the Verus proof in the
output, by the byte automata of req_machine.rs, carries the claim). Run: python3 -I scripts/gen_static_sum.py [--check]
--check writes nothing and fails when the committed file differs from what the script generates
(docs/rca/2026-12-09-generated-check-unwired.md)."""
import re, sys, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
src = (root / "crates/h3/src/qpack/static_table.rs").read_text()
ents = []
for m in re.finditer(r"if i == (\d+) \{[^\n]*\n\s*Some\(\(seq!\[([^\]]*)\], seq!\[([^\]]*)\]\)\)", src):
    f = lambda s: bytes(int(x.strip()[:-2]) for x in s.split(",") if x.strip())
    assert int(m.group(1)) == len(ents)
    ents.append((f(m.group(2)), f(m.group(3))))
assert len(ents) == 99
NC = ["", ":method", ":scheme", ":authority", ":path", "connection", "keep-alive", "proxy-connection",
      "transfer-encoding", "upgrade", "te", "content-length", "cookie", "host"]
NCN = ["OTHER", "METHOD", "SCHEME", "AUTHORITY", "PATH", "CONNECTION", "KEEP_ALIVE", "PROXY_CONNECTION",
       "TRANSFER_ENCODING", "UPGRADE", "TE", "CONTENT_LENGTH", "COOKIE", "HOST"]
tchar = set([33,35,36,37,38,39,42,43,45,46,94,95,96,124,126]) | set(range(48,58)) | set(range(97,123))
vchar = lambda b: 0x21 <= b <= 0x7e or b >= 0x80
def valid_value(v):
    return len(v) == 0 or (vchar(v[0]) and vchar(v[-1]) and all(vchar(b) or b in (32, 9) for b in v))
def af(v):
    d = 0
    while d < len(v) and 48 <= v[-1-d] <= 57: d += 1
    return 64 not in v and d > 0 and d + 2 <= len(v) and v[len(v)-d-1] == 58
def auth(v):  # RFC 3986 section 3.2; no value of the table holds an IP literal's bracket
    assert 91 not in v
    n = rb"(?:[A-Za-z0-9._~!$&'()*+,;=-]|%[0-9A-Fa-f]{2})"
    return re.fullmatch(rb"(?:(?:" + n + rb"|:)*@)?" + n + rb"*(?::[0-9]*)?", v, re.S) is not None
def sch(v): return re.fullmatch(rb"[A-Za-z][A-Za-z0-9+.-]*", v) is not None
def ci(v, lit): return v.lower() == lit if all(b < 128 for b in v) else False
def pch(v): return all(0x21 <= b <= 0x7e and b not in b'"#<>' for b in v)
def b(x): return "true" if x else "false"
arms = []
for i, (n, v) in enumerate(ents):
    cls = NC.index(n.decode()) if n.decode() in NC[1:] else 0
    arms.append(f"        LineSum {{ class: NC_{NCN[cls]}, name_ok: {b(len(n)>0 and all(c in tchar for c in n))}, "
        f"pseudo: {b(n[:1]==b':')}, value_ok: {b(valid_value(v))}, no_at: {b(64 not in v)}, af: {b(af(v) and auth(v))}, "
        f"trailers: {b(v==b'trailers')}, connect: {b(v==b'CONNECT')}, http: {b(ci(v,b'http'))}, "
        f"https: {b(ci(v,b'https'))}, cl: {b(len(v)>0 and v.isdigit() and int(v)<2**64)}, eq_prev: true, "
        f"tok: {b(len(v)>0 and all(c in tchar or 65 <= c <= 90 for c in v))}, auth: {b(auth(v))}, sch: {b(sch(v))}, "
        f"pch: {b(pch(v))} }}")
spec = "".join(("    if" if i == 0 else " else if") + f" i == {i} {{\n{a}\n    }}" for i, a in enumerate(arms)) + \
    " else {\n" + arms[0] + "\n    }\n"
ex = "".join(f"        {i} => {a.strip()},\n" for i, a in enumerate(arms))
tmpl = (root / "scripts/static_sum.rs.in").read_text()
out = tmpl.replace("@SPEC@", spec).replace("@EXEC@", ex)
dst = root / "crates/h3/src/qpack/static_sum.rs"
if "--check" in sys.argv[1:]:
    if dst.read_text() != out:
        print("gen_static_sum: crates/h3/src/qpack/static_sum.rs is not what scripts/gen_static_sum.py generates")
        sys.exit(1)
    print("gen_static_sum: ok (1 file)")
else:
    dst.write_text(out)
