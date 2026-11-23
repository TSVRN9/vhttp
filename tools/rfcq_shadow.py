"""rfc-quantity shadow resolver (9b4 Task 3; Task 4 deletes it when rfc_quantity.py switches to VIR). Run via
scripts/rfcq-shadow.sh, which writes the VIR logs first.

Usage: python3 -I tools/rfcq_shadow.py [--root DIR] [--logs DIR] [--explained FILE]

Per root of tools/rfc-quantity-allow.txt, compares two item sets over this tree:
  - 9b2's: the items 9b2's text resolver hashes into the root's digest (tools/rfc_quantity.py and tools/acceptance.py
    read from commit PIN of phase-9b2; its walk replayed as its main() does it, its digest() run with fn_text, const_of
    and const_at recorded; the digest itself is not compared, so 9b2's digest and allowlist gates are skipped);
  - VIR's: tools/vir.py's reach(root, pins) over the logs LOGS/<crate>/crate.vir of CRATES.
An item is keyed by where it sits: a 9b2 item (a fn's `fn` offset, a constant's item start) is the innermost VIR item
whose text range (vir.py range()) holds it. Every difference must have a line in the explained file
(tools/gate-demos/vir/diff-explained.txt), `ROOT<TAB>SIDE<TAB>ITEM<TAB>EXPLANATION`, SIDE `text-only` or `vir-only`, ITEM
the VIR display path (9b2's own label when no VIR item holds it). An explanation's first word is its class (CLASSES),
and the class's claim is checked: `comment:` (every occurrence of the name in the fn texts through which 9b2 resolved it
is inside a comment or a string), `type-length:` (every other occurrence is an array length `[T; NAME]`), `view:` (the
VIR item implements vstd's View::view), `impl-path:` (the item is a fn of a workspace impl that a reached fn's call runs
through, named only in `:impl_paths`), `9b2-miss:` (9b2's callees_any, replayed on every 9b2-hashed VIR caller of the
item, does not name it, though 9b2 scans a fn of that name). Exit 1 on an unexplained difference, a stale explained
line, a class that is unknown or does not hold, or any Fail from either resolver (vir.py's range() also checks each
reached item's text: a body ends in `}`, a constant holds `=`).

Limit: this compares two resolvers, so it shows only where they differ. An item both miss is no difference and passes
here; it was so for the workspace impls run inside vstd generics (KeyShareEntry's DeepView under ClientHello::view's
`self.key_shares.deep_view()`), which neither reached until vir.py read `:impl_paths` (fix round 1, RCA
docs/rca/2026-11-16-rfcq-resolver-gaps.md). Completeness rests on vir.py's fail-closed classification of every node and
atom that names a workspace path, not on this comparison.
"""
import importlib.util, os, re, subprocess, sys

# phase-9b2, the last commit changing the resolver's code (tools/rfc_quantity.py or tools/acceptance.py); a later one,
# 3d6820c, changes only rfc_quantity.py's ALLOW_DIGEST line, which the shadow does not use
PIN = '40d3b46e6a163b396fd458e85b64bb30d8cd6d63'
CRATES = ('quic', 'quictls', 'h3', 'tls')  # the brief's three, and tls: a root reaches tls's View impl, whose body only tls's own log holds
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import vir  # noqa: E402


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def load_9b2(root):
    """9b2's acceptance and rfc_quantity modules, written from commit PIN under target/rfcq-shadow/PIN/."""
    d = os.path.join(root, 'target', 'rfcq-shadow', PIN)
    os.makedirs(d, exist_ok=True)
    for f in ('acceptance.py', 'rfc_quantity.py'):
        src = subprocess.run(['git', '-C', root, 'show', '%s:tools/%s' % (PIN, f)], capture_output=True, text=True)
        if src.returncode != 0: raise vir.Fail('git show %s:tools/%s failed: %s' % (PIN, f, src.stderr.strip()))
        open(os.path.join(d, f), 'w', encoding='utf-8').write(src.stdout)
    acc = module('acceptance_9b2', os.path.join(d, 'acceptance.py'))
    if not hasattr(acc, 'all_rs_files'): raise vir.Fail('%s:tools/acceptance.py is not 9b2\'s (no all_rs_files)' % PIN)
    rq = module('rfc_quantity_9b2', os.path.join(d, 'rfc_quantity.py'))
    rq.acc_ = acc  # chain() reads it; main() sets it
    return acc, rq


def text_items(g, rq, rp, rsite, calls, pins):
    """9b2's hashed items for root rp: [(file, offset, label, kind, by)]; by is, for a constant, the fn sites whose
    text named it, and for a fn, whether 9b2 followed its calls (a walked fn) or only hashed its text (a pin)."""
    rc = {k: False for k in calls}
    seen, work, walked, unf = {rp}, [rsite], [], []
    while work:  # rfc_quantity.py main()'s walk
        st = work.pop()
        _, callees, allowed = g.analyse(st, rc, rp)
        walked.append(st)
        unf += allowed
        for t in callees:
            if t[2] not in seen:
                seen.add(t[2])
                work.append(t)
    ps = []
    for p in sorted(pins):
        x = [y for y in g.allsites if y[2] == p]
        if len(x) != 1: raise rq.Fail('pin %s names %d fns' % (p, len(x)))
        ps.append(x[0])
    fns, consts = {}, {}
    ft, co, ca, cx, expanded = g.fn_text, g.const_of, g.const_at, g.callees_any, set()

    def rec(d, name, f, off):
        if d is not None: consts.setdefault(d[2], (name, []))[1].append((f, off))
        return d
    g.fn_text = lambda site: (fns.setdefault((site[0], site[1]), site[2]), ft(site))[1]
    g.callees_any = lambda site: (expanded.add((site[0], site[1])), cx(site))[1]  # the fns whose calls 9b2 follows (not pins)
    g.const_of = lambda name, f, off: rec(co(name, f, off), name, f, off)
    g.const_at = lambda name, f, off, segs: rec(ca(name, f, off, segs), name, f, off)
    try:
        g.digest(rp, walked, unf, ps)
    finally:
        del g.fn_text, g.const_of, g.const_at, g.callees_any
    out = [(f, off, p, 'fn', (f, off) in expanded) for (f, off), p in fns.items()]
    out += [(k[0], k[1], n, 'const', sites) for k, (n, sites) in consts.items()]
    return out


def code_uses(g, acc, name, sites):
    """(line text before, line text after) each occurrence of name outside comments and strings in the fn texts at
    sites."""
    out = []
    for f, off in set(sites):
        raw = g.fn_text(next(x for x in g.allsites if x[0] == f and x[1] == off))
        st = acc.strip(raw)
        for m in re.finditer(r'(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])' % re.escape(name), st):
            out.append((st[:m.start()].rsplit('\n', 1)[-1], st[m.end():].split('\n', 1)[0]))
    return out


# an explanation's class (its first word) and, where it is mechanical, the claim checked
CLASSES = {
    'comment:': 'a constant 9b2 hashes because its name appears only in a comment or string of a hashed fn text',
    'type-length:': 'a constant named only as an array length (`[T; NAME]`): VIR keeps the type as `ConstInt N`, the name erased',
    'view:': 'the View impl an implicit `@` on a workspace type calls: no name in the text, so 9b2 never hashes it',
    'impl-path:': 'a fn of a workspace impl that runs inside a vstd generic (named only in a call\'s `:impl_paths`)',
    '9b2-miss:': 'an item 9b2\'s name-based resolution does not reach (a 9b2 defect, closed by the switch to VIR)',
}


def holds(cls, side, kind, label, by, g, acc, v):
    if cls == 'impl-path:':
        return side == 'vir-only' and any(label.startswith(i + '::') for q in by[0] for i in v.fns()[q].impls)
    if cls == '9b2-miss:':
        vset, site_of = by
        name = v.display(label, os.path.normpath(os.path.join(HERE, '..')))
        callers = [q for q in vset if label in v.fns()[q].callees and q in site_of]
        return side == 'vir-only' and callers != [] and any(x[2] == name for x in g.sites) and \
            all(name not in {x[2] for x in g.callees_any(site_of[q])} for q in callers)
    if cls == 'comment:': return side == 'text-only' and kind == 'const' and code_uses(g, acc, label, by) == []
    if cls == 'type-length:':
        u = code_uses(g, acc, label, by)
        return side == 'text-only' and kind == 'const' and u != [] and all(re.search(r'\[[^\[\]]*;\s*$', a) and re.match(r'\s*\]', b) for a, b in u)
    if cls == 'view:': return side == 'vir-only' and v.fns()[label].implements == 'vstd::view::View::view'
    return False


def main(argv):
    root = os.path.normpath(os.path.join(HERE, '..'))
    logs = expl = None
    while argv:
        if argv[0] in ('--root', '--logs', '--explained') and len(argv) > 1:
            if argv[0] == '--root': root = argv[1]
            elif argv[0] == '--logs': logs = argv[1]
            else: expl = argv[1]
            argv = argv[2:]
        else:
            print('rfcq-shadow: unknown argument %s' % argv[0], file=sys.stderr)
            return 2
    logs = logs or os.path.join(root, 'target', 'vir')
    expl = expl or os.path.join(root, 'tools', 'gate-demos', 'vir', 'diff-explained.txt')
    fail, diffs = [], {}
    try:
        acc, rq = load_9b2(root)
        g = rq.Gate(acc, root)
        roots, pins, calls = [], {}, {}
        for n, l in rq.read_list(os.path.join(root, 'tools', 'rfc-quantity-allow.txt'), 'allowlist'):
            f = l.split('\t')
            if f[0] == 'root': roots.append(f[1])
            elif f[0] == 'pin': pins.setdefault(f[1], set()).add(f[2])
            elif f[0] == 'call': calls.setdefault(f[1], set()).add((f[2], f[3]))
        sites = {}
        for f, off, name in g.apos:
            x = g.site_of_pred(f, off, name)
            sites[x[2]] = x
        v = vir.combine([vir.load(os.path.join(logs, c, 'crate.vir'), crate=c, root=root) for c in CRATES])
        bounds = v.bounds(root)
        rel = lambda f: os.path.relpath(f, root)
        for rp in roots:
            try:
                if rp not in sites: raise rq.Fail('no predicate %s in the tree' % rp)
                txt = text_items(g, rq, rp, sites[rp], calls.get(rp, ()), pins.get(rp, ()))
            except rq.Fail as e:
                fail.append('%s: 9b2\'s resolver fails: %s' % (rp, e))
                continue
            try:
                vset = v.reach(v.find(rp, root), [v.find(p, root) for p in sorted(pins.get(rp, ()))])
                for p in sorted(vset): v.range(p, root)  # its text checks (vir.py range())
            except vir.Fail as e:
                fail.append('%s: the VIR resolver fails: %s' % (rp, e))
                continue
            hit, site_of = set(), {}
            for f, off, label, kind, by in txt:
                inner = [x for x in bounds.get(rel(f), []) if x[0] <= off < x[1]]
                p = min(inner, key=lambda x: x[1] - x[0])[2] if inner else None
                if p in vset:
                    hit.add(p)
                    if kind == 'fn' and by: site_of[p] = next(x for x in g.allsites if x[0] == f and x[1] == off)
                    continue
                item = v.display(p, root) if p else '%s@%s:%d' % (label, rel(f), g.line(f, off))
                diffs[(rp, 'text-only', item)] = (kind, label, by)
            for p in sorted(vset - hit):
                diffs[(rp, 'vir-only', v.display(p, root))] = ('vir', p, (vset, site_of))
            print('rfcq-shadow: %s: 9b2 %d items, VIR %d, agreeing %d, text-only %d, vir-only %d' % (
                rp, len(txt), len(vset), len(hit), sum(1 for k in diffs if k[0] == rp and k[1] == 'text-only'),
                len(vset - hit)))
        explained = {}
        for n, l in rq.read_list(expl, 'explained differences'):
            f = l.split('\t')
            if len(f) != 4 or f[1] not in ('text-only', 'vir-only') or not all(x.strip() for x in f):
                raise vir.Fail('%s:%d: not `ROOT<TAB>text-only|vir-only<TAB>ITEM<TAB>EXPLANATION`' % (expl, n))
            if tuple(f[:3]) in explained: fail.append('%s:%d: duplicate line' % (expl, n))
            explained[tuple(f[:3])] = f[3]
        for k in sorted(diffs):
            e = explained.get(k)
            kind, label, by = diffs[k]
            cls = e.split()[0] if e else None
            if e is None:
                fail.append('unexplained difference: %s\t%s\t%s\t(%s %s)' % (k + (kind, label)))
            elif cls not in CLASSES:
                fail.append('explanation without a class (%s): %s\t%s\t%s' % (', '.join(CLASSES), *k))
            elif not holds(cls, k[1], kind, label, by, g, acc, v):
                fail.append('the `%s` explanation does not hold: %s\t%s\t%s' % ((cls,) + k))
            else:
                print('rfcq-shadow: explained %s\t%s\t%s: %s' % (k + (e,)))
        for k in sorted(set(explained) - set(diffs)):
            fail.append('stale explained line, no such difference: %s\t%s\t%s' % k)
    except Exception as e:  # vir.Fail or 9b2's Fail (its own class)
        if type(e).__name__ != 'Fail': raise
        fail.append(str(e))
    for f in fail: print('rfcq-shadow: %s' % f, file=sys.stderr)
    if fail: return 1
    print('rfcq-shadow: ok (%d roots, %d differences, each explained)' % (len(roots), len(diffs)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
