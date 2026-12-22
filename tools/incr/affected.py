"""affected.py [-w] ROOT BASE: which modules' Verus queries a change since commit BASE can alter, for scripts/ready.sh (a guess on names,
no gate: what it misses the batch gate, which runs every crate whole, finds; no claim rests on it).
Prints one line per workspace crate with any, dependencies first: `CRATE all` (more than 2 in 5 of its modules, or -w) or
`CRATE MOD..` (the root module is `-`).

A module's queries come from its own text and from the DECLARATIONS it can reach: specs, types, consts, signatures, requires and
ensures. The body of an exec or proof fn is read by its own module only. So, from the token streams (no comments, no layout) of
BASE's files and the work tree's:
  - a module whose tokens changed is affected;
  - a declaration that was changed, added or removed names its fn, type, const or trait (a trait's impl: the type; anything that is
    none of these: every identifier in it), and so does, over and over, each declaration that mentions such a name;
  - a module that mentions such a name is affected.
Names are identifiers. A method whose name other types have too (LIB, or two owners here) counts only in a file that says its type's name,
or calls it on a field declared with that type. A changed view or type invariant stands for its type. A change this file cannot read
(a file with no fn-shaped items, Cargo.toml, the toolchain) affects the whole crate and what depends on it."""
import collections
import json
import os
import re
import subprocess
import sys

TOKEN = re.compile(r'''
    (?P<skip>\s+|//[^\n]*)|(?P<block>/\*)
    |(?P<raw>b?c?r(?P<h>\#*)".*?"(?P=h))
    |(?P<str>[bc]?"(?:[^"\\]|\\.)*")
    |(?P<chr>b?'(?:[^'\\\n]|\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.))')
    |(?P<life>'[A-Za-z_]\w*)
    |(?P<id>(?:r\#)?[A-Za-z_]\w*)|(?P<num>[0-9]\w*)|(?P<p>.)''', re.X | re.S)
OPEN, CLOSE = {'(': ')', '[': ']', '{': '}'}, {')', ']', '}'}
QUAL = {'pub', 'open', 'closed', 'spec', 'proof', 'exec', 'broadcast', 'const', 'unsafe', 'extern', 'async', 'uninterp', 'axiom', 'default',
        'tracked', 'ghost', 'checked'}
ITEM = QUAL | {'fn', 'impl', 'trait', 'struct', 'enum', 'union', 'type', 'static', 'use', 'mod', 'macro_rules', 'global', 'assume_specification',
               'verus', '#', '}', None}
WORDS = QUAL | ITEM | set('''as break continue crate else for if in let loop match move mut ref return self Self super where while true false
    requires ensures decreases invariant invariant_except_break returns recommends forall exists choose assert assume by implies is has matches group
    old final final_ u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize int nat bool str char Seq Set Map Option Some None Ok Err Result Ghost
    Tracked Vec Box no_unwind opens_invariants any none when via decreases_by trigger auto verifier derive inline result r x'''.split())

# method names vstd's own types have too: the word alone says nothing
LIB = set('''new len view push take index get set insert remove contains first last clone from into eq skip add drop empty wf inv spec_index dom
    cmp fold map filter'''.split())


def tokens(s):
    out, i, n = [], 0, len(s)
    while i < n:
        m = TOKEN.match(s, i)
        i = m.end()
        k = m.lastgroup if m.lastgroup != 'h' else 'raw'
        if m['block']:
            d = 1
            while d and i < n:
                j = min((x for x in (s.find('/*', i), s.find('*/', i)) if x >= 0), default=-1)
                if j < 0:
                    i = n
                    break
                d, i = d + (1 if s.startswith('/*', j) else -1), j + 2
        elif k != 'skip':
            out.append(m[0])
    return out


def group(t, i):
    """the index after the bracket group that opens at i"""
    d = 0
    while i < len(t):
        d += (t[i] in OPEN) - (t[i] in CLOSE)
        i += 1
        if d == 0:
            break
    return i


def item(t, i):
    """(end, head, name, kind, body) of the item at i: head its tokens without an exec or proof fn's body; body: the range of a
    trait's, impl's, mod's or verus!'s contents"""
    s = i
    while i < len(t) and t[i] == '#':  # attributes
        i += 1 + (t[i + 1:i + 2] == ['!'])
        i = group(t, i)
    q = set()
    while i < len(t) and t[i] in QUAL and not (t[i] == 'const' and t[i + 1:i + 2] not in (['fn'], ['unsafe'], ['exec'], ['proof'], ['spec'])):
        q.add(t[i])
        i += 1
        if t[i:i + 1] == ['('] and t[i - 1] in ('pub', 'open', 'spec'):
            i = group(t, i)
        if t[i - 1] == 'extern' and t[i][0] == '"':
            i += 1
    if i >= len(t):
        return i, t[s:i], None, None, None
    k = t[i]
    if k == 'verus' and t[i + 1:i + 2] == ['!']:
        e = group(t, i + 2)
        return e, [], None, 'verus', (i + 3, e - 1)
    if k in ('impl', 'trait', 'mod'):
        j = i + 1
        while j < len(t) and t[j] not in ('{', ';'):
            j = group(t, j) if t[j] in OPEN else j + 1
        if t[j:j + 1] != ['{']:
            return j + 1, t[s:j], t[i + 1], k, None
        e = group(t, j)
        return e, t[s:j], (t[i + 1] if k != 'impl' else None), k, (j + 1, e - 1)
    if k == 'fn':
        j, last = i + 1, None
        while j < len(t):
            if t[j] == ';':
                return j + 1, t[s:j], t[i + 1], 'fn', None
            if t[j] in CLOSE:
                return j, t[s:j], t[i + 1], 'fn', None
            if t[j] in OPEN:
                e = group(t, j)
                if t[j] == '{' and (e >= len(t) or t[e] in ITEM):
                    last = j
                    break
                j = e
            else:
                j += 1
        if last is None:
            return j, t[s:j], t[i + 1], 'fn', None
        e = group(t, last)
        # a body that is read outside its module: a spec's, a const fn's, an `impl Trait` result's, one that holds impls or macros
        keep = q & {'spec', 'const'} or 'impl' in t[s:last] or {'impl', 'macro_rules', 'auto_spec'} & set(t[s:e])
        return e, t[s:e] if keep else t[s:last], t[i + 1], 'fn', None
    j = i
    while j < len(t) and t[j] != ';':
        if t[j] in CLOSE:
            return max(j, s + 1), t[s:j], None, None, None
        g = t[j] == '{'
        j = group(t, j) if t[j] in OPEN else j + 1
        if g and k != 'use' and (j >= len(t) or t[j] in ITEM):  # `const X: T = S { .. };` goes on, a struct ends
            break
    else:
        j += 1
    return j, t[s:j], t[i + 1] if k in ('struct', 'enum', 'union', 'type', 'const', 'static') and i + 1 < len(t) else None, k, None


def refs(ts):
    return {x for x in ts if x[0].isalpha() or x[0] == '_' and x != '_'}


def names(ts):
    """what an item of no known shape may declare"""
    return {x for x in ts if (x[0].isalpha() or x[0] == '_') and x not in WORDS and len(x) > 1}


def owner(ctx):
    """the type (or trait) of the innermost impl or trait block of CTX, or None"""
    for h in reversed(ctx):
        k = next((x for x in h if x in ('impl', 'trait', 'mod')), None)
        if k == 'trait':
            return h[h.index(k) + 1]
        if k == 'impl':
            i, d, start = h.index(k) + 1, 0, None
            for j in range(i, len(h)):
                d += (h[j] == '<') - (h[j] == '>' and h[j - 1] not in ('-', '='))
                if h[j] == 'where':
                    break
                if d == 0 and h[j] == 'for':  # the type, not the trait
                    start = None
                elif d == 0 and start is None and h[j][0].isalpha() and h[j] not in ('dyn', 'mut', 'crate', 'super') and h[j + 1:j + 2] != (':',):
                    start = h[j]
            return start
    return None


def decls(t, a, b, ctx, out):
    """out[(context, head)] = the names it declares"""
    while a < b:
        e, head, name, kind, body = item(t, a)
        if body:
            c = ctx + (tuple(head),) if kind != 'verus' else ctx
            w = owner((tuple(head),)) if kind in ('impl', 'trait') else None
            if w and (kind == 'trait' or 'for' in head):  # an inherent impl's header declares nothing, a trait's its type
                out[c, ()] |= {w}
            decls(t, body[0], body[1], c, out)
        elif kind not in ('use', 'mod') and head:
            out[ctx, tuple(head)] |= {name} - {'_'} if name else names(head)
            # users write `x@` or `use_type_invariant(&x)`, not the fn's name: the type stands for it
            if 'type_invariant' in head or 'spec' in head and ctx and 'for' in ctx[-1] and 'impl' in ctx[-1]:
                out[ctx, tuple(head)] |= {owner(ctx) or name}
        a = max(e, a + 1)


def calls(t):
    """(field, method) for each `.field.method`, `.field@.method` or `.field[i].method`"""
    out = set()
    for i in range(3, len(t)):
        if t[i - 1] == '.' and t[i][0].isalpha():
            j = i - 2
            while j > 0 and (t[j] == '@' or t[j] == ']'):
                if t[j] == ']':
                    d = 0
                    while j > 0:
                        d += (t[j] == ']') - (t[j] == '[')
                        j -= 1
                        if d == 0:
                            break
                else:
                    j -= 1
            if j > 0 and t[j - 1] == '.':
                out.add((t[j], t[i]))
    return out


def git(root, *a):
    return subprocess.run(['git', '-C', root] + list(a), check=True, capture_output=True).stdout.decode()


def module(p):
    m = re.fullmatch(r'crates/([^/]+)/src/(.*)\.rs', p)
    if not m:
        return None
    n = re.sub(r'(^|/)mod$', '', m[2]).replace('/', '::')
    return m[1], '-' if n in ('lib', '') else n


def inner(t, m):
    """the modules written inside file module M: `mod x { .. }`, tests apart"""
    a = (tuple(t[i:i + 3]) for i in range(len(t)) if t[i] == 'mod' and t[i + 2:i + 3] == ['{'] and
         'test' not in t[max(0, i - 7):i])
    return {x[1] if m == '-' else m + '::' + x[1] for x in a}


def main():
    every = sys.argv[1] == '-w'
    root, base = sys.argv[1 + every:]
    meta = json.loads(subprocess.run(['cargo', 'metadata', '--no-deps', '--locked', '--format-version', '1'], cwd=root, check=True, stdout=subprocess.PIPE).stdout)
    deps = {p['name']: {d['name'] for d in p['dependencies'] if d.get('path') and d['kind'] != 'dev'} for p in meta['packages']}
    now = {p for p in git(root, 'ls-files', '--cached', '--others', '--exclude-standard', 'crates').split('\n') if os.path.isfile(root + '/' + p)}
    diff = set(git(root, 'diff', '--name-only', '--no-renames', base).split()) | set(git(root, 'ls-files', '--others', '--exclude-standard').split())
    out, whole = collections.defaultdict(set), set()
    if diff & {'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'tools/verus-pin.txt', 'tools/verus-features.txt', '.cargo/config.toml'}:
        whole |= set(deps)
    whole |= {p.split('/')[1] for p in diff if re.fullmatch(r'crates/[^/]+/(Cargo\.toml|build\.rs)', p)}
    text = {p: tokens(open(root + '/' + p).read()) for p in now if module(p)}
    sees = {}  # crate -> the crates whose names it can mean

    def see(c):
        if c not in sees:
            sees[c] = {c}.union(*(see(x) for x in deps.get(c, ())))
        return sees[c]
    ds, words = [], {}  # each declaration now: (crate, module file, owner, its names, the words it reads); each file's words
    for p, t in text.items():
        d, words[p] = collections.defaultdict(set), set(t)
        decls(t, 0, len(t), (), d)
        ds += [(module(p)[0], p, owner(k[0]), ns, refs(k[1])) for k, ns in d.items() if ns]
    via = {p: calls(t) for p, t in text.items()}
    holds = collections.defaultdict(set)  # type -> the names of the fields declared with it
    for t in text.values():
        for i in range(1, len(t) - 1):
            if t[i] == ':' and t[i - 1][0].isalpha() and t[i + 1] != ':' and t[i - 2:i - 1] != [':']:
                for x in t[i + 1:i + 8]:
                    if x in (',', '}', ')', ';', '='):
                        break
                    holds[x].add(t[i - 1])
    owners = collections.defaultdict(set)
    for c, _, w, ns, _ in ds:
        for n in ns:
            owners[n].add(w)
    changed = {}  # (crate, owner, name) of each changed declaration -> why
    for p in sorted(p for p in diff if module(p)):
        try:
            old = tokens(git(root, 'show', '%s:%s' % (base, p)))
        except subprocess.CalledProcessError:
            old = []
        new = text.get(p, [])
        if old == new:
            continue
        c, m = module(p)
        if new:
            out[c].add(m)
        a, b = collections.defaultdict(set), collections.defaultdict(set)
        decls(old, 0, len(old), (), a)
        decls(new, 0, len(new), (), b)
        for k in set(a) ^ set(b):
            for n in (a.get(k) or set()) | (b.get(k) or set()):
                changed.setdefault((c, owner(k[0]), n), p)

    def means(key, c, p, w=None):
        """can the word key[2], read in crate C's file P (in owner W's block), be the declaration KEY?"""
        o, t, n = key
        return o in see(c) and (t is None or t == w or n not in LIB and len(owners[n]) < 2 or t in words[p]
                                or any((f, n) in via[p] for f in holds[t]))
    at = collections.defaultdict(list)
    for d in ds if changed else ():
        for w in d[4]:
            at[w].append(d)
    todo = list(changed)
    while todo:
        key = todo.pop()
        for c, p, w, ns, _ in at.get(key[2], ()):
            if means(key, c, p, w):
                for x in ns:
                    if (c, w, x) not in changed:
                        changed[c, w, x] = key
                        todo.append((c, w, x))
    for p in text:
        c, m = module(p)
        if any(k[2] in words[p] and means(k, c, p) for k in changed):
            out[c].add(m)
    grew = True
    while grew:
        more = {c for c, ds in deps.items() if ds & whole} - whole
        whole |= more
        grew = bool(more)
    if '-v' in os.environ.get('AFFECTED', ''):
        for n, w in changed.items():
            print('#', n, '<-', w)
    for p, t in text.items():  # Verus knows no module without a verus! block, and fails on its name
        if not any(x == 'verus' and y == '!' for x, y in zip(t, t[1:])):
            out[module(p)[0]].discard(module(p)[1])
    size = collections.Counter(module(p)[0] for p in text)
    for p, t in text.items():
        c, m = module(p)
        if m in out[c]:
            out[c] |= inner(t, m)

    def depth(c):
        return 1 + max((depth(x) for x in deps.get(c, ())), default=0)
    for c in sorted(({c for c in out if out[c]} | whole) & set(size) - {'os'}, key=lambda c: (depth(c), c)):  # os: no proofs
        print(c, 'all' if every or c in whole or 5 * len(out[c]) > 2 * size[c] else ' '.join(sorted(out[c])))


if __name__ == "__main__":
    main()
