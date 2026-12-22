"""Shell-call gate (C9, docs/rca/catalog.md). Usage: python3 -I tools/shell_calls.py ROOT

Verus checks a callee's `requires` at every call made in verified code, and trusts an implemented trait's `ensures`
only where it checked the impl. Neither holds in the plain-Rust adapter ROOT/crates/os: a `requires` there is met by
nobody, and an `ensures` of a trait it implements is assumed. So, over crates/os/src (its `#[cfg(test)]` module cut):
  - a call that names a fn of a workspace crate (by path, through `use`, or `Type::f`) must resolve to exec fns of
    that crate's `verus!` blocks, none with a `requires`;
  - a method call `.f(..)` must not have the name of an exec fn with a `requires` in a crate the adapter depends on
    (its receiver's type is not resolved, so the name decides);
  - a workspace trait it implements (`impl T for ..`) must have no `requires` and no `ensures` on any fn.
A `use` that renames (`as`) or globs a workspace path fails: the gate would not see the name. Limits: names, not types;
`<S>::f(..)`, a fn passed as a value and a trait's `requires` reached through `Type::f` are missed. Those are held by
tools/ct-driver/expected-forward.txt, which names every callee, and crates/shell/src/entry.rs, which calls them unconditionally;
a call inside a macro's arguments is seen, one a macro generates is not. The gate carries no guarantee of its own.
"""
import importlib.util
import os
import re
import sys


def die(msg):
    print('shell-calls: ' + msg, file=sys.stderr)
    sys.exit(1)


def load(name):
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location(name, os.path.join(os.path.dirname(os.path.abspath(__file__)), name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


acc = load('acceptance')


def use_tree(t, pre=()):
    """Every path a `use` tree imports, as a tuple of segments."""
    t = t.strip()
    m = re.match(r'(.*?)\{(.*)\}$', t, re.S)
    if m:
        p = pre + tuple(x for x in m.group(1).split('::') if x.strip())
        for x in acc.split_top(m.group(2)):
            if x.strip():
                yield from use_tree(x, p)
    else:
        yield pre + tuple(x.strip() for x in t.split('::'))


def main(argv):
    if len(argv) != 1:
        die('usage: shell_calls.py ROOT')
    root = argv[0]
    crates = {c.replace('-', '_') for c in os.listdir(os.path.join(root, 'crates'))} - {'os'}
    fns = {}  # crate -> [(owner type, trait or '', fn, clauses)] of exec fns
    for crate, rel, full in acc.rs_files(root):
        if crate == 'os':
            continue
        s = acc.strip(open(full, encoding='utf-8').read())
        for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', s):
            e = acc.match_brace(s, m.end() - 1)
            if e < 0:
                die('%s: unbalanced verus! block' % full)
            for p, _, cl, ex, k in acc.fns(s, m.end(), e - 1, ''):
                if ex:
                    seg = p.split('::')
                    # rustc keeps the adapter from a private free or inherent fn; a trait's fns carry no `pub`
                    head = s[max(s.rfind(c, 0, k) for c in ';{}]') + 1:k]
                    if 'pub' not in head.split() and ' as ' not in seg[-2] and not re.search(r'\btrait\s+%s\b' % re.escape(seg[-2]), s):
                        continue
                    fns.setdefault(crate.replace('-', '_'), []).append((seg[-2].split(' as ')[0], seg[-1], cl))
    toml = open(os.path.join(root, 'crates', 'os', 'Cargo.toml'), encoding='utf-8').read()
    dep_sec = re.search(r'^\[dependencies\]\n(.*?)(?=^\[|\Z)', toml, re.S | re.M)
    deps = {d.replace('-', '_') for d in re.findall(r'^([\w-]+)', dep_sec.group(1) if dep_sec else '', re.M)} & crates
    if not deps:
        die('crates/os depends on no workspace crate: nothing to check')
    req = {f for d in deps for _, f, cl in fns.get(d, []) if re.search(r'\brequires\b', cl)}
    bad, seen, files = [], 0, [(rel, full) for c, rel, full in acc.rs_files(root) if c == 'os']
    if not files:
        die('no crates/os/src')
    for rel, full in files:
        s = acc.strip(open(full, encoding='utf-8').read())
        t = re.search(r'#\[cfg\(test\)\]\s*mod\s+\w+\s*\{', s)
        while t:
            e = acc.match_brace(s, t.end() - 1)
            if e < 0:
                die('%s: unbalanced test module' % full)
            s = s[:t.start()] + re.sub(r'[^\n]', ' ', s[t.start():e]) + s[e:]
            t = re.search(r'#\[cfg\(test\)\]\s*mod\s+\w+\s*\{', s)
        names = {}
        for m in re.finditer(r'(?<![A-Za-z0-9_])use\s+([^;]*);', s):
            at = 'crates/os/%s:%d' % (rel, s.count('\n', 0, m.start()) + 1)
            for p in use_tree(m.group(1)):
                if p[0] not in crates:
                    continue
                if p[-1] == '*' or ' ' in p[-1]:
                    bad.append('%s: `use %s` globs or renames a workspace path' % (at, '::'.join(p)))
                names[p[-2] if p[-1] == 'self' else p[-1]] = p[:-1] if p[-1] == 'self' else p
        # generic arguments out of the way, innermost first; offsets move only within a line
        while True:
            s2 = re.sub(r'::<[^<>()]*>', '', re.sub(r"(?<=[\w>])<[\w:', &]*>(?=[,>]| *>)", '', s))
            if s2 == s:
                break
            s = s2
        for m in re.finditer(r'(\.\s*)?(?<![\w:])((?:\w+::)*\w+)\s*\(', s):
            at = 'crates/os/%s:%d' % (rel, s.count('\n', 0, m.start()) + 1)
            p = tuple(m.group(2).split('::'))
            if m.group(1):
                if p[-1] in req:
                    bad.append('%s: method call `.%s(..)`: a fn of that name has a requires, which nothing checks here' % (at, p[-1]))
                continue
            p = names.get(p[0], p[:1]) + p[1:]
            if p[0] not in crates or p[-1][0].isupper():
                continue
            owner = p[-2] if p[-2][0].isupper() else None
            hits = [cl for o, f, cl in fns.get(p[0], []) if f == p[-1] and (o == owner if owner else not o[:1].isupper())]
            seen += 1
            if not hits:
                bad.append('%s: `%s` resolves to no verified exec fn' % (at, '::'.join(p)))
            elif any(re.search(r'\brequires\b', cl) for cl in hits):
                bad.append('%s: `%s` has a requires, which nothing checks here' % (at, '::'.join(p)))
        for m in re.finditer(r'(?<![A-Za-z0-9_])impl\b[^{};]*?([\w:]+)(?:<[^{};]*?>)?\s+for\s', s):
            p = tuple(m.group(1).split('::'))
            p = names.get(p[0], p[:1]) + p[1:]
            if p[0] not in crates:
                continue
            tr = [(f, cl) for o, f, cl in fns.get(p[0], []) if o == p[-1]]
            if not tr:
                bad.append('crates/os/%s: implements `%s`, which has no exec fn in a verus! block' % (rel, '::'.join(p)))
            seen += 1
            for f, cl in tr:
                if re.search(r'\b(requires|ensures)\b', cl):
                    bad.append('crates/os/%s: implements `%s`, whose `%s` has a contract nothing checks here' % (rel, '::'.join(p), f))
    if bad:
        die('\n  '.join(['the unverified adapter meets no contract:'] + bad))
    if not seen:
        die('no workspace call or trait found in crates/os/src: the scan is broken')
    print('shell-calls: %d workspace calls and traits in crates/os, none with an unchecked contract' % seen)


if __name__ == '__main__':
    main(sys.argv[1:])
