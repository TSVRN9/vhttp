"""Allocation-report check of the byte meter (row mem-ask-sites, docs/areas/cl-membound2.md).
Usage: python3 -I tools/ask_sites.py ROOT [--print]

byteq::budget::Budget::asked counts the bytes a fn reports with `ask` or `ask_slots`. Verus proves the sum over calls, and
cannot see a buffer made with no report. An exec fn's contract speaks of the bytes if its ensures names `asked()` or `owed(`.
In such a fn each step that may allocate must have its report:
  - a std call that allocates: vec!, with_capacity, Box::new, to_vec, slice_to_vec, clone, extend_from_slice, reserve, append,
    collect, or a push that is no workspace fn's (a Vec may grow);
  - a call of a quiet workspace fn: an exec fn that takes no Budget and may allocate, itself or through another quiet fn. (One
    that takes the Budget and says nothing of the bytes needs no rule: its caller's clause does not prove.)
A report is an `ask` or `ask_slots` in the innermost block around the step (its `proof` block included), and answers for one step,
or for k with `ask(bud, k * ..)`; `CapVec::new(0)` asks for none. The size it gives is for review: the message names the fn, not the number. An unsettled call counts for every fn it may mean.
Items under `#[cfg(feature = "test-support")]` are not in the shipped build and are left out.
The gate is an unproved script over text and carries no guarantee. --print lists the fns with a clause and their steps.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rust_names  # noqa: E402

CLAUSE = re.compile(r'\basked\s*\(\s*\)|\bowed\s*\(\s*\*')
STD = re.compile(r'\bvec!\s*[\[(]|\b(?:with_capacity|slice_to_vec)\s*(?:::<[^>]*>)?\s*\(|\bBox\s*::\s*new\s*\(|'
                 r'\.\s*(?:to_vec|clone|extend_from_slice|reserve|reserve_exact|append|collect|into_boxed_slice)\s*(?:::<[^>]*>)?\s*\(')
PUSH = re.compile(r'\.\s*(?:push|insert|resize)\s*\(')
ASK = re.compile(r'\b(?:Budget\s*::\s*)?(?:ask|ask_slots)\s*\((?:\s*\w+\s*,\s*(\d+)\s*\*)?')
NONE = re.compile(r'new\s*\(\s*0\s*\)')
GHOST_STMT = re.compile(r'\blet\s+(?:ghost|tracked)\b|\bassert(?:_\w+)?\b\s*(?:forall\b|\(|!)|\bassume\b|\b(?:reveal|hide)\s*\(|\bbroadcast\s+use\b')
SPEC = re.compile(r'\b(?:invariant|invariant_except_break|ensures|decreases)\b')
TEST_ONLY = re.compile(r'#\s*\[\s*cfg\s*\(\s*feature\s*=\s*"test-support"\s*\)\s*\]')
SPEC_FN = re.compile(r'\b(?:spec|uninterp|axiom)\b')


def exec_text(f, a, b):
    """f's text from a to b with what is erased (proof blocks, ghost statements, loop specs, Ghost(..)) blanked; reports kept."""
    s = f.s
    out = list(s[a:b])

    def wipe(i, j):
        for k in range(max(i, a), min(j, b)):
            if out[k - a] != '\n':
                out[k - a] = ' '

    def end_of_stmt(i):
        while i < b:
            if i in f.match:
                j = f.match[i]
                if s[i] == '{' and re.match(r'\s*(?!;|by\b|\.|else\b|[&|=+\-,)])', s[j + 1:j + 40]):
                    return j + 1
                i = j + 1
            elif s[i] == ';':
                return i + 1
            elif s[i] in ')]}':
                return i
            else:
                i += 1
        return b
    for m in re.finditer(r'\bproof\s*\{', s[a:b]):
        i = a + m.end() - 1
        wipe(a + m.start(), f.match[i] + 1)
    for m in GHOST_STMT.finditer(s, a, b):
        wipe(m.start(), end_of_stmt(m.start()))
    for m in SPEC.finditer(s, a, b):
        i = m.end()   # a loop's clauses end at the body's brace, the first after a comma or a new line
        while i < b and s[i] != ';':
            if s[i] == '{' and re.search(r'[,\n]\s*$', s[a:i]):
                break
            i = f.match[i] + 1 if i in f.match else i + 1
        wipe(m.start(), i)
    for m in re.finditer(r'\b(?:Ghost|Tracked)\s*\(', s[a:b]):
        i = a + m.end() - 1
        wipe(i, f.match[i] + 1)
    return ''.join(out)


def test_only(d):
    """Whether d is, or is inside, an item under exactly `#[cfg(feature = "test-support")]`."""
    f = d.file
    if not hasattr(f, 'test_spans'):
        f.test_spans = []
        for m in TEST_ONLY.finditer(open(os.path.join(ROOT, f.rel), encoding='utf-8').read()):
            i = m.end()
            while i < len(f.s) and f.s[i] != ';' and f.s[i] != '{':
                i = f.match[i] + 1 if i in f.match else i + 1
            if i < len(f.s):
                f.test_spans.append((m.start(), f.match.get(i, i)))
    return any(a <= d.pos <= b for a, b in f.test_spans)


def body(d):
    """The start of d's body, the last brace group of its text, or None for a declaration."""
    s, i, got = d.file.s, d.pos, None
    while i < d.end and s[i] not in rust_names.CLOSE:
        if i in d.file.match:
            if s[i] == '{':
                got = i
            i = d.file.match[i]
        elif s[i] == ';':
            got = None
        i += 1
    return got


def block(f, p, top):
    """The start of the innermost brace block around p."""
    best = top
    for i, j in f.match.items():
        if f.s[i] == '{' and best < i < p < j:
            best = i
    return best


def main(argv):
    global ROOT
    if not argv or len(argv) > 2 or argv[1:] not in ([], ['--print']):
        sys.exit('usage: ask_sites.py ROOT [--print]')
    try:
        t = rust_names.Tree(argv[0])
        ROOT = argv[0]
    except rust_names.Fail as e:
        sys.exit('ask-sites: %s' % e)
    ex = {}
    for d in t.defs:
        mods = rust_names.MODS.search(d.file.s[max(0, d.pos - 200):d.pos]).group()
        if not d.proof and not SPEC_FN.search(mods) and not test_only(d):
            d.top = body(d)
            if d.top is not None:
                ex[d] = None
    std, calls = {}, {}
    for d in ex:
        x = ex[d] = exec_text(d.file, d.top, d.file.match[d.top])
        std[d] = [d.top + m.start() for m in STD.finditer(x)]
    names = {d.name for d in ex}
    grown = {}
    for c in t.calls(names, False, lambda n, by: by in ex):
        by = c.inside[0]
        if ex[by][c.pos - by.top:c.pos - by.top + len(c.name)] != c.name:
            continue   # in ghost text
        hits = {h for h in c.hits if h in ex}
        if hits and not NONE.match(c.file.s, c.pos):
            calls.setdefault(by, []).append((c, hits))
            grown.setdefault(by, set()).add(c.pos)
    for d in ex:   # a push that is no workspace fn's
        for m in PUSH.finditer(ex[d]):
            p = d.top + m.start() + re.compile(r'\.\s*').match(m.group()).end()
            if p not in grown.get(d, ()):
                std[d].append(p)
    budget = {d for d in ex if re.search(r'\bBudget\b', d.file.s[d.pos:d.top])}
    quiet = {d for d in ex if std[d] and d not in budget}
    while True:
        more = {d for d in ex if d not in quiet and d not in budget and any(h & quiet for _, h in calls.get(d, ()))}
        if not more:
            break
        quiet |= more
    bad, n, k = [], 0, 0
    for d in sorted(ex, key=lambda d: d.path):
        ens = d.file.s[d.pos:d.top].partition('ensures')[2]
        if not CLAUSE.search(ens):
            continue
        n += 1
        f = d.file
        steps = [(p, 'std') for p in std[d]]
        steps += [(c.pos, '|'.join(sorted(h.path for h in hs & quiet))) for c, hs in calls.get(d, ()) if hs & quiet]
        asks = sorted(m.start() for m in ASK.finditer(f.s, d.top, d.end) for _ in range(int(m.group(1) or 1)))
        k += len(steps)
        for p, what in sorted(steps):
            i = block(f, p, d.top)
            hit = next((a for a in asks if i <= a < f.match[i]), None)
            at = '%s:%d' % (f.rel, f.line(p))
            if argv[1:]:
                print('%s\t%s\t%s\t%s' % (d.path, at, what, 'reported' if hit is not None else 'NO REPORT'))
            if hit is None:
                bad.append('%s: %s may allocate (%s) and reports no bytes (Budget::ask, ask_slots)' % (at, d.path, what))
            else:
                asks.remove(hit)
    if argv[1:]:
        return
    if not n:
        sys.exit('ask-sites: no fn whose ensures names the bytes asked')
    if bad:
        sys.exit('ask-sites: ' + '\nask-sites: '.join(bad))
    print('ask-sites: ok (%d fns with a clause, %d steps that may allocate, each reported)' % (n, k))


if __name__ == '__main__':
    main(sys.argv[1:])
