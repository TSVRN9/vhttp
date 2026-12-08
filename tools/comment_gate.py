"""Comment gate (COMMENT-FIX; docs/rca/2026-12-08-comment-deferral-template.md). Usage: python3 -I tools/comment_gate.py ROOT
A sanity gate on text: it carries no guarantee (CLAUDE.local.md rule 10). It stops the template that wrote a gap into a
comment with no tracker. Over every tracked crates/**.rs, tools/** and scripts/** file (not this file, its allowlist, the
gate-demos fixtures or scripts/gate-demos.sh), a comment block is the consecutive `//` lines (`//=` and `//#` RFC quotes
end a block) of a .rs file, or, in any other file, the line with the two lines either side. A block "cites" a row when it says
`carryover` and names an id that docs/carryovers.tsv has with status open. Fails on:
  ban        a block with `ponytail:`, `shortcut:`, `raise if`, `if profiling`, `accepted until` or `sanity check
             accepted` that cites no open row (one that names only closed rows fails too, as a reason gone stale; plain
             citations of closed rows in crates/*/src are tools/carryovers.py's);
  exception  a `//= reason=` of a duvet exception that mentions Phase, TRUSTED, until or kernel and cites neither an open
             carryover id nor `TRUSTED.md "<text>"` with that text in TRUSTED.md;
  shift      `.remove(0)`, `.insert(0, ..)`, `.split_off(` or `.drain(..k)` on a statement of exec code (not an assert,
             comparison or spec) in crates/{quic,h3,tls,quictls,server}/src, outside api/ and api_spec/;
  unproved   a block with `not proved`, `checked by test` or `by review` that has neither `TRUSTED.md` nor an open id;
  accepted   a block saying `accepted` in a tools or scripts file whose name TRUSTED.md mentions on a line saying
             `Open work` (a citation does not help: the two texts contradicted each other: cost_charge.py, 2026-12-07).
tools/comment-allow.txt lists the findings that stay for now: `kind<TAB>path<TAB>snippet<TAB>id` (a tab-separated line;
snippet is a substring of the finding's text, id an open row); an entry that matches no finding, or names a row that is not
open, fails."""
import ast
import io
import re
import subprocess
import tokenize
import sys

BAN = re.compile(r"ponytail:|shortcut:|raise if|if profiling|accepted until|sanity check accepted")
UNPROVED = re.compile(r"not proved|checked by test|by review")
EXC = re.compile(r"\bPhase\b|TRUSTED|\buntil\b|kernel")
SHIFT = re.compile(r"^\s*(let (?!ghost)[\w(), ]+ = )?[\w.\[\]]+\.(remove\(0\)|insert\(0,|split_off\(|drain\(\.\.[^)])")
SHIFT_DIRS = tuple("crates/%s/src/" % c for c in ("quic", "h3", "tls", "quictls", "server"))
SHIFT_SKIP = ("/api/", "/api_spec/")
SELF = {"tools/comment_gate.py", "tools/comment-allow.txt", "scripts/gate-demos.sh"}


def sh(root, *a):
    return subprocess.run(a, cwd=root, capture_output=True, check=True).stdout


def rows(root):
    out = {}
    for l in open(root + "/docs/carryovers.tsv", encoding="utf-8").read().split("\n")[1:]:
        f = l.split("\t")
        if len(f) >= 3:
            out[f[0]] = f[2]
    return out


def blocks(path, text):
    """(line, text the citation is looked for in, text the phrases are looked for in): a .rs comment block, or a line of any
    other file with the two lines either side."""
    ls = text.split("\n")
    res = []
    if path.endswith(".rs"):
        cur = None
        for i, l in enumerate(ls, 1):
            s = l.strip()
            if s.startswith("//") and not s.startswith("//=") and not s.startswith("//#"):
                if cur is None:
                    cur = [i, []]
                cur[1].append(s)
                continue
            if cur is not None:
                res.append((cur[0], "\n".join(cur[1]), "\n".join(cur[1])))
                cur = None
            m = re.search(r"[^:\"]//(?![=#/!]) ?(.*)$", l)
            if m and not s.startswith("//"):
                res.append((i, m.group(1), m.group(1)))
        if cur is not None:
            res.append((cur[0], "\n".join(cur[1]), "\n".join(cur[1])))
    else:
        keep = set()
        if path.endswith(".py"):
            try:
                for t in tokenize.generate_tokens(io.StringIO(text).readline):
                    if t.type == tokenize.COMMENT:
                        keep.add(t.start[0])
                for n in ast.walk(ast.parse(text)):
                    for x in getattr(n, "body", []) if isinstance(getattr(n, "body", None), list) else []:
                        if isinstance(x, ast.Expr) and isinstance(x.value, ast.Constant) and isinstance(x.value.value, str):
                            keep.update(range(x.lineno, x.end_lineno + 1))
            except (SyntaxError, tokenize.TokenError):
                keep = set(range(1, len(ls) + 1))
        else:
            keep = {i for i, l in enumerate(ls, 1) if re.search(r"(^|\s)#", l)}
        for i in sorted(keep):
            res.append((i, "\n".join(x.strip() for x in ls[max(0, i - 3):i + 2]), ls[i - 1]))
    return res


def cited(block, st):
    """(open ids named, closed ids named) when the block says `carryover`."""
    if "carryover" not in block:
        return [], []
    toks = set(re.findall(r"[A-Za-z0-9][A-Za-z0-9-]*[A-Za-z0-9]", block))
    return [t for t in toks if st.get(t) == "open"], [t for t in toks if st.get(t) == "closed"]


def main(root):
    st = rows(root)
    trusted = open(root + "/TRUSTED.md", encoding="utf-8").read()
    open_work = [l.lower() for l in trusted.split("\n") if "Open work" in l]
    allow = []
    try:
        atext = open(root + "/tools/comment-allow.txt", encoding="utf-8").read()
    except FileNotFoundError:
        atext = ""  # an absent allowlist is an empty one
    for n, l in enumerate(atext.split("\n"), 1):
        if l.strip() and not l.startswith("#"):
            f = l.split("\t")
            if len(f) != 4 or not all(f):
                return ["tools/comment-allow.txt:%d: want kind<TAB>path<TAB>snippet<TAB>id" % n]
            if st.get(f[3]) != "open":
                return ["tools/comment-allow.txt:%d: %s is not an open carryover row" % (n, f[3])]
            allow.append(f + [False])
    errs = []

    def found(kind, path, line, text, msg):
        for a in allow:
            if a[0] == kind and a[1] == path and a[2] in text:
                a[4] = True
                return
        errs.append("%s:%d: %s" % (path, line, msg))

    files = [f for f in sh(root, "git", "ls-files", "-z", "crates", "tools", "scripts").decode().split("\0") if f]
    for path in files:
        if path in SELF or path.startswith("tools/gate-demos/") or not re.search(r"\.(rs|py|sh|txt)$", path):
            continue
        if path.startswith("crates/") and not path.endswith(".rs"):
            continue
        try:
            text = open(root + "/" + path, encoding="utf-8").read()
        except (OSError, UnicodeDecodeError):
            continue
        stem = re.sub(r"\.\w+$", "", path.rsplit("/", 1)[-1]).replace("_", "-").lower()
        for ln, w, b in blocks(path, text):
            op, cl = cited(w, st)
            if BAN.search(b) and not op:
                found("ban", path, ln, b, "`%s` with no open `carryover <id>` in the comment%s: file the gap in docs/carryovers.tsv and cite it, or state the fact without the tag" % (BAN.search(b).group(0), " (it cites only the closed row(s) " + ", ".join(cl) + ")" if cl else ""))
            if UNPROVED.search(b) and not op and "TRUSTED.md" not in b:
                found("unproved", path, ln, b, "`%s` with neither TRUSTED.md nor an open `carryover <id>` in the comment" % UNPROVED.search(b).group(0))
            if path.endswith((".py", ".sh")) and path.startswith(("tools/", "scripts/")) and re.search(r"(?<!not )\baccepted\b", b, re.I):
                if any(stem in l or stem.replace("-", "_") in l for l in open_work):
                    found("accepted", path, ln, b, "says `accepted` about %s, which TRUSTED.md lists as Open work" % stem)
        if not path.endswith(".rs"):
            continue
        ls = text.split("\n")
        for i, l in enumerate(ls, 1):
            m = re.match(r"\s*//= reason=(.*)$", l)
            if m and EXC.search(m.group(1)):
                r = m.group(1)
                op, _ = cited(r, st)
                q = re.search(r'TRUSTED\.md "([^"]+)"', r)
                if not op and not (q and q.group(1) in trusted):
                    found("exception", path, i, r, "exception reason `%s...` names Phase/TRUSTED/until/kernel but cites no open `carryover <id>` or `TRUSTED.md \"<text>\"` that exists" % r[:60])
            s = l.strip()
            if (path.startswith(SHIFT_DIRS) and not any(d in path for d in SHIFT_SKIP) and SHIFT.search(l)
                    and not s.startswith("//") and s.endswith(";")
                    and not re.search(r"assert|==|=~=|\{.*\}|requires|ensures|invariant", l)):
                found("shift", path, i, l, "`%s` on exec code: a front shift is O(n) in a call bounded by O(d + log n) (rule 7); use a queue with O(1) pop, or allowlist it with the open row that owns the fix" % SHIFT.search(l).group(2))
    for a in allow:
        if not a[4]:
            errs.append("tools/comment-allow.txt: stale entry (no %s finding in %s contains %r)" % (a[0], a[1], a[2]))
    return errs


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: comment_gate.py ROOT", file=sys.stderr)
        sys.exit(1)
    e = main(sys.argv[1])
    for x in e:
        print("comment-gate: " + x, file=sys.stderr)
    if e:
        sys.exit(1)
    print("comment-gate: ok")
