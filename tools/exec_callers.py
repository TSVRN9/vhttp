"""Uncalled-exec-method gate (C9, docs/rca/2026-12-22-burst-never-reset.md). Usage: python3 -I tools/exec_callers.py ROOT [--print]

An API trait's exec method is a step some caller owes. Verus checks the method's own contract and says nothing when the
caller never takes the step: `RecoveryApi::burst_reset` was proved, documented as the connection's to call, and called by
nothing, so the burst limit bounded a connection's life. This lists every exec `fn` of a `trait` in ROOT/crates/*/src
that nothing calls, and fails unless tools/exec-uncalled.txt lists it as `crate::Trait::method<TAB>reason`. Fails if:
  - an uncalled method is not listed;
  - a listed key has a caller now, or names no exec trait method, or is listed twice, or has no reason;
  - the list has more than MAX_UNCALLED lines (lower it in the commit that deletes lines; raise it only with the lines
    that need it, for review).
A call is `.name(` or `::name(` in crates/*/src code (comments, strings and `#[cfg(test)]` items blanked) outside the
method's own family: the fns named `name`, or `name` with one of FAMILY's suffixes, wherever they are, which are its impl
and what the impl delegates to. A caller may call the family instead of the trait's method (quic::conn calls
`RecSpaces::burst_reset_b`), so a call to a family fn from outside the family counts too.
Limits: names, not resolved calls. A method that shares its name with a called one of another type counts as called, and
a caller that is itself uncalled counts. The gate carries no guarantee; the `ensures` of the composed step does (the
allowance is stated in `conn_step_on_datagram` and `conn_step_on_timeout`). It puts each uncalled step in front of review.
--print lists the uncalled keys with file:line and exits 0.
"""
import bisect
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from proof_callers import blank  # noqa: E402

MAX_UNCALLED = 18  # lower this in the commit that deletes lines
FAMILY = ('', '_b', '_core', '_body', '_body_b', '_core_b')

TRAIT = re.compile(r'\btrait\s+(\w+)')
FN = re.compile(r'\bfn\s+(\w+)')
CALL = re.compile(r'(?:\.|::)\s*(\w+)\s*(?:::\s*<[^<>()]*>\s*)?\(')
GHOST = re.compile(r'\b(?:spec|proof|axiom)(?:\s*\([^()]*\))?\s+$')
TEST = re.compile(r'#\[cfg\(test\)\]')


def die(msg):
    print('exec-callers: ' + msg, file=sys.stderr)
    sys.exit(1)


def block_end(s, i):
    """The end of the item starting at i: past its first brace block at bracket depth 0, or past a `;` before one."""
    d = 0
    while i < len(s):
        c = s[i]
        if c in '([':
            d += 1
        elif c in ')]':
            d -= 1
        elif c == ';' and d == 0:
            return i + 1
        elif c == '{' and d == 0:
            e = 0
            while i < len(s):
                e += (s[i] == '{') - (s[i] == '}')
                i += 1
                if e == 0:
                    # A brace block in a contract (`&&& {..}`, `match r {..}`) is followed by more of it; a body is not.
                    k = i
                    while k < len(s) and s[k].isspace():
                        k += 1
                    if k < len(s) and (s[k] in ',{&|=)+-<>.' or s.startswith('is ', k)):
                        break
                    return i
            continue
        i += 1
    return len(s)


def strip_tests(s):
    for m in reversed(list(TEST.finditer(s))):
        e = block_end(s, m.end())
        s = s[:m.start()] + re.sub(r'[^\n]', ' ', s[m.start():e]) + s[e:]
    return s


def family(name):
    return {name + x for x in FAMILY}


def scan(root):
    """({key: (method, file:line)} of exec trait methods, [(callee, the fn it is in)])."""
    base = os.path.join(root, 'crates')
    if not os.path.isdir(base):
        die('no crates/ under %s' % root)
    keys, calls, n = {}, set(), 0
    for cr in sorted(os.listdir(base)):
        for d, _, fs in os.walk(os.path.join(base, cr, 'src')):
            for f in sorted(fs):
                if not f.endswith('.rs'):
                    continue
                n += 1
                p = os.path.join(d, f)
                try:
                    s = strip_tests(blank(open(p, encoding='utf-8').read()))
                except (OSError, UnicodeDecodeError) as e:
                    die('cannot read %s: %s' % (p, e))
                fns = [(m.start(), m.group(1), bool(GHOST.search(s[max(0, m.start() - 40):m.start()]))) for m in FN.finditer(s)]
                starts = [x[0] for x in fns]
                for t in TRAIT.finditer(s):
                    e = s.find('{', t.end())
                    if e < 0:
                        continue
                    dep, z = 0, e
                    while z < len(s):
                        dep += (s[z] == '{') - (s[z] == '}')
                        z += 1
                        if dep == 0:
                            break
                    for a, nm, ghost in fns:
                        if e < a < z and not ghost:
                            keys['%s::%s::%s' % (cr, t.group(1), nm)] = (
                                nm, '%s:%d' % (os.path.relpath(p, root), s.count('\n', 0, a) + 1))
                for c in CALL.finditer(s):
                    i = bisect.bisect(starts, c.start()) - 1
                    calls.add((c.group(1), fns[i][1] if i >= 0 else ''))
    if not n:
        die('no .rs files under %s' % base)
    if not keys:
        die('no exec trait method found under %s' % base)
    return keys, calls


def uncalled_of(keys, calls):
    out = set()
    for k, (nm, _) in keys.items():
        fam = family(nm)
        if not any(c in fam and by not in fam for c, by in calls):
            out.add(k)
    return out


def main(argv):
    if not argv or len(argv) > 2 or (len(argv) == 2 and argv[1] != '--print'):
        die('usage: exec_callers.py ROOT [--print]')
    root = argv[0]
    keys, calls = scan(root)
    uncalled = uncalled_of(keys, calls)
    if len(argv) == 2:
        for k in sorted(uncalled):
            print('%s\t%s' % (k, keys[k][1]))
        return
    lst = os.path.join(root, 'tools', 'exec-uncalled.txt')
    try:
        lines = open(lst, encoding='utf-8').read().split('\n')
    except OSError as e:
        die('cannot read %s: %s' % (lst, e))
    listed, bad = set(), []
    for n, l in enumerate(lines, 1):
        if not l.strip() or l.startswith('#'):
            continue
        at = 'tools/exec-uncalled.txt:%d: ' % n
        f = l.split('\t')
        if len(f) != 2 or not f[1].strip():
            bad.append(at + 'not `crate::Trait::method<TAB>reason`'); continue
        if f[0] in listed:
            bad.append(at + '%s listed twice' % f[0]); continue
        listed.add(f[0])
        if f[0] not in keys:
            bad.append(at + '%s names no exec trait method (delete the line)' % f[0])
        elif f[0] not in uncalled:
            bad.append(at + '%s has a caller now (delete the line, lower MAX_UNCALLED)' % f[0])
    for k in sorted(uncalled - listed):
        bad.append('%s (%s): an exec trait method nothing calls (a step a caller owes: call it and state it in the '
                   "caller's ensures, delete it, or list it in tools/exec-uncalled.txt with why it stays)" % (k, keys[k][1]))
    if len(listed) > MAX_UNCALLED:
        bad.append('tools/exec-uncalled.txt has %d lines, more than MAX_UNCALLED = %d' % (len(listed), MAX_UNCALLED))
    if bad:
        die('\n'.join(bad))
    print('exec-callers: ok (%d exec trait methods, %d listed uncalled)' % (len(keys), len(listed)))


if __name__ == '__main__':
    main(sys.argv[1:])
