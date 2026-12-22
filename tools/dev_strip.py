# dev_strip.py: the source cutter of scripts/dev.sh (tools/dev.py). NOT a gate: its output is for a throwaway copy only.
#   parse(text)              the items of one .rs file, from a token scan (no Rust parser): raises Odd when lost.
#   cut(files, targets)      the texts to verify TARGETS in: outside them exec and proof bodies are gone, and so is every
#                            item that no kept text names. Line numbers never move.
import re

TOK = re.compile(r'''\s+|//[^\n]*|(?P<bc>/\*)|(?P<s>b?c?r(?P<h>\#*)"(?:.|\n)*?"(?P=h)|[bc]?"(?:[^"\\]|\\(?:.|\n))*"|b?'(?:[^'\\\n]|\\(?:x[0-9a-fA-F]{2}|u\{[^}]*\}|.))')|(?P<l>'\w+)|(?P<i>(?:r\#)?[A-Za-z_]\w*)|(?P<n>\d\w*)|(?P<p>.)''')
QUAL = {'pub', 'open', 'closed', 'uninterp', 'spec', 'proof', 'exec', 'axiom', 'broadcast', 'unsafe', 'const', 'extern', 'tracked', 'ghost', 'default', 'async'}
KEY = {'fn', 'struct', 'enum', 'union', 'static', 'use', 'mod', 'impl', 'trait', 'type', 'group', 'global', 'macro_rules', 'assume_specification'}
START = QUAL | KEY  # what may follow an item's closing brace
CLOSE = {'{': '}', '(': ')', '[': ']'}


class Odd(Exception):
    pass


class Item:
    __slots__ = ('kind', 'name', 'a', 'q', 'body', 'b', 'refs', 'kids', 'spec', 'method', 'attrs', 'mod', 'of', 'leaves')

    def __init__(self, **k):
        for s in self.__slots__:
            setattr(self, s, k.get(s))


def bare(t):
    """T without its comments, every other character at its old offset (a doc comment whose item is cut would not parse)."""
    out, at = [], 0
    for a, b in lex(t)[2]:
        out += [t[at:a], re.sub(r'[^\n]', ' ', t[a:b])]
        at = b
    return ''.join(out) + t[at:]


def lex(t):
    out, com, i, n = [], [], 0, len(t)
    while i < n:
        m = TOK.match(t, i)
        if m is None:
            raise Odd('lex at %d' % i)
        k = m.lastgroup
        if m.group('bc'):
            d, j = 1, i + 2
            while d:
                x = re.compile(r'/\*|\*/').search(t, j)
                if not x:
                    raise Odd('open comment')
                d += 1 if x.group() == '/*' else -1
                j = x.end()
            com.append((i, j))
            i = j
            continue
        if t.startswith('//', i):
            com.append((i, m.end()))
        if m.group('s') is not None:
            out.append(('s', '', i, m.end()))
        elif k in ('i', 'n', 'l', 'p'):
            out.append((k, m.group(), i, m.end()))
        i = m.end()
    st, mate = [], {}
    for j, (k, x, _, _) in enumerate(out):
        if k == 'p':
            if x in CLOSE:
                st.append(j)
            elif x in ')]}':
                if not st or CLOSE[out[st[-1]][1]] != x:
                    raise Odd('unbalanced')
                mate[st.pop()] = j
    if st:
        raise Odd('unbalanced')
    return out, mate, com


def parse(t):
    """(items, tokens): the items in verus! blocks (and the use/mod lines outside them are left as plain text)."""
    toks, mate, _ = lex(t)

    def idents(i, j):
        """The names in the tokens [i, j), and `.m` for each m called as `x.m(` or `X::m(`."""
        return {x[1] for x in toks[i:j] if x[0] == 'i'} | {'.' + toks[k][1] for k in range(max(i, 1), min(j, len(toks) - 1))
                                                           if toks[k][0] == 'i' and toks[k + 1][1] in '(:' and toks[k - 1][1] in '.:'}

    def starts(j, end):
        return j >= end or toks[j][1] in START or toks[j][1] == '#' or (toks[j][0] == 'i' and j + 1 < end and toks[j + 1][1] == '!')

    def head(i, j):
        """[self type] or [self type, trait] of the impl whose tokens are [i, j); '' for a type that is not a plain path."""
        out, last, d = [], '', 0
        i += 1
        if toks[i][1] == '<':
            while True:
                d += {'<': 1, '>': -1}.get(toks[i][1], 0) if toks[i - 1][1] not in '-=' else 0
                i += 1
                if d == 0:
                    break
        while i < j and toks[i][1] != 'where':
            x = toks[i]
            if i in mate:
                last, i = '', mate[i]
            elif d == 0 and x[1] == 'for':
                out, last = [last], ''
            elif x[1] in '<>' and toks[i - 1][1] not in '-=':
                d += 1 if x[1] == '<' else -1
            elif d == 0 and x[0] == 'i':
                last = x[1]
            i += 1
        return [last] + out

    def leaves(i, e):
        """The names a `use` tree brings in, as (name, start, end); one that is renamed is left out."""
        out = []
        for x in range(i, e):
            if toks[x][0] == 'i' and toks[x + 1][1] in ',};' and toks[x - 1][1] != 'as' and toks[x][1] not in ('self', 'super', 'crate'):
                a = x
                while toks[a - 1][1] == ':' and toks[a - 3][0] == 'i':  # `a::b` goes as one
                    a -= 3
                out.append((toks[x][1], toks[a][2], toks[x][3]))
        return out

    def items(i, end, ctx, mod):
        out = []
        while i < end:
            a = i
            while toks[i][1] == '#':
                i += 1
                if toks[i][1] == '!':
                    i += 1
                i = mate[i] + 1
                if i >= end:
                    return out
            q = i
            quals = []
            while i < end and toks[i][1] in QUAL:
                x = toks[i][1]
                quals.append(x)
                i += 1
                if i < end and toks[i][1] == '(' and x in ('pub', 'spec', 'open', 'closed'):
                    i = mate[i] + 1
                elif x == 'extern' and toks[i][0] == 's':
                    i += 1
            if i >= end:
                raise Odd('item')
            kw = toks[i][1]
            attrs = t[toks[a][2]:toks[q][2]] if a != q else ''
            if kw not in KEY:
                if quals and quals[-1] == 'const':
                    kw = 'const'
                elif toks[i][0] == 'i' and toks[i + 1][1] == '!':
                    j = i + 2
                    if toks[j][0] == 'i':
                        j += 1
                    j = mate[j] + 1
                    if j < end and toks[j][1] == ';':
                        j += 1
                    out.append(Item(kind='other', a=toks[a][2], b=toks[j - 1][3], refs=idents(a, j), attrs=attrs, mod=mod))
                    i = j
                    continue
                else:
                    raise Odd('item %r at %d' % (kw, toks[i][2]))
            if kw in ('impl', 'trait', 'mod') and not (kw == 'mod' and toks[i + 2][1] == ';'):
                j = i
                while toks[j][1] != '{':
                    j = mate[j] + 1 if j in mate else j + 1
                    if j >= end:
                        raise Odd('no body')
                # `for` of a trait impl, not of a `for<'a>` bound
                isfor = any(toks[x][1] == 'for' and toks[x + 1][1] != '<' for x in range(i, j))
                c = 'trait' if kw == 'trait' else 'timpl' if kw == 'impl' and isfor else 'impl' if kw == 'impl' else ctx
                m = mod + [toks[i + 1][1]] if kw == 'mod' else mod
                of = head(i, j) if kw == 'impl' else [toks[i + 1][1]] if kw == 'trait' else []
                out.append(Item(kind=kw, a=toks[a][2], b=toks[mate[j]][3], refs=idents(a, j), attrs=attrs, mod=mod, body=toks[j][2],
                                of=of, kids=items(j + 1, mate[j], c, m)))
                for x in out[-1].kids if kw != 'mod' else ():
                    x.of = of
                i = mate[j] + 1
                continue
            j = i
            body = None
            while True:
                if j >= end:
                    raise Odd('no end of item at line %d' % (t.count('\n', 0, toks[i][2]) + 1))
                if toks[j][1] == ';' and toks[j][0] == 'p':
                    e = j
                    break
                if j in mate:
                    if toks[j][1] == '{' and starts(mate[j] + 1, end) and kw != 'use':
                        body, e = j, mate[j]
                        break
                    j = mate[j] + 1
                else:
                    j += 1
            name = toks[i][1] if kw == 'const' else toks[i + 1][1]
            kind = 'buse' if kw == 'use' and 'broadcast' in quals else kw
            spec = kw == 'fn' and ('spec' in quals or 'axiom' in quals or 'uninterp' in quals)
            strip = kw == 'fn' and not spec and body is not None and ctx != 'trait' and 'const' not in quals and not re.search('decreases_by|via_fn', attrs) \
                and not any(toks[x][1] == '>' and toks[x + 1][1] == 'impl' for x in range(i, body))
            out.append(Item(kind=kind, name=name, a=toks[a][2], q=toks[q][2], b=toks[e][3], body=toks[body][2] if strip else None,
                            refs=idents(a, body if strip else e + 1), leaves=leaves(i, e) if kw == 'use' else None, spec=spec, method=ctx, attrs=attrs, mod=mod))
            i = e + 1
        return out

    out, rest, i = [], set(), 0
    while i < len(toks):
        x = toks[i][1]
        if x == 'verus' and i + 2 < len(toks) and toks[i + 1][1] == '!' and toks[i + 2][1] == '{':
            out += items(i + 3, mate[i + 2], 'top', [])
            i = mate[i + 2]
        elif x == '#' and [y[1] for y in toks[i + 1:i + 8]] == ['[', 'cfg', '(', 'test', ')', ']', 'mod'] and i + 9 in mate:
            i = mate[i + 9]
        elif x == 'use' and toks[i][0] == 'i':
            e = i
            while toks[e][1] != ';':
                e += 1
            a = i
            while a and (toks[a - 1][1] in ('pub', 'crate', 'super', '(', ')', 'in')):
                a -= 1
            out.append(Item(kind='use', name='', a=toks[a][2], q=toks[a][2], b=toks[e][3], refs=idents(i, e), leaves=leaves(i, e), attrs='', mod=[]))
            i = e
        elif toks[i][0] == 'i':
            rest.add(x)
        i += 1
    return out, rest, idents(0, len(toks))


def nl(s):
    return '\n' * s.count('\n')


def walk(items):
    for x in items:
        yield x
        if x.kids is not None:
            yield from walk(x.kids)


def hits(x, names):
    """Item X is one of NAMES: `name` or `Type::name`."""
    return x.name in names or bool(x.of) and '%s::%s' % (x.of[0], x.name) in names


def cut(files, targets, slice=True):
    """FILES: {path: (text, bare text, parsed or None)}. TARGETS: {path: None to keep the file byte for byte, or the names of
    the items to keep whole}. Returns {path: text}. Without SLICE only bodies go, and every item stays.
    A fn, const, type, trait or broadcast group stays when a kept text names it (names only: no path is resolved, so too much
    may stay); a method also needs its type, an impl its type and its trait. A trait's items stay with it."""
    seen = {'view', 'deep_view', 'main', '_root'}
    todo, wait, keep, drop = [], {}, set(), set()
    asis = lambda p: p in targets and targets[p] is None
    whole = lambda p, x: p in targets and hits(x, targets[p])
    words = lambda s: re.findall(r'[A-Za-z_]\w*', s) + ['.' + m for m in re.findall(r'[.:]\s*(\w+)\s*[(:]', s)]

    def ref(names):
        for n in names:
            if n not in seen:
                seen.add(n)
                todo.append(n)

    own = {}  # the fns of each type's own impls
    for _, _, ps in files.values():
        for x in walk(ps[0]) if ps else ():
            if x.method == 'impl' and x.of:
                own.setdefault(x.of[0], set()).add(x.name)
    defs = set()  # the names the slice may drop
    for p, (_, t, ps) in files.items():
        for x in walk(ps[0]) if ps and slice else ():
            if x.kind in ('fn', 'const', 'group', 'struct', 'enum', 'union', 'type', 'trait') and x.method in (None, 'top', 'impl'):
                defs.add(x.of[0] if x.kind == 'trait' else x.name)

    def visit(p, its, needs):
        """Each item with the names that must all be kept for it to be."""
        for x in its:
            if 'cfg(test)' in x.attrs or x.kind == 'buse' and p not in targets:
                drop.add(id(x))
                continue
            need = list(needs)
            if x.kind in ('impl', 'trait'):
                need += [n for n in x.of if n in defs]
            elif x.kind in ('use', 'buse'):
                need = []
            elif x.kind in ('fn', 'const', 'group', 'struct', 'enum', 'union', 'type') and x.method in ('top', 'impl') \
                    and not (x.kind == 'fn' and x.name.startswith('spec_')) and 'type_invariant' not in x.attrs:
                need.append(x.name)
            if whole(p, x) or not slice:
                need = ['_root']
                ref(x.of or ())  # its impl stays too
            body = whole(p, x) and x.body is not None
            refs = set(words(t[x.a:x.b])) if body else x.refs
            if x.kind == 'use':
                refs = {n for n in x.refs if n not in defs} if x.leaves else x.refs
                refs |= {n for n in x.refs if n not in {l[0] for l in x.leaves}}
            wait_on(x, need, refs)
            if x.kind == 'impl' and len(x.of) == 2 and x.of[1] in defs:
                # `v.m()` may be the trait's m with the trait never named: imported by a glob
                for k in x.kids:
                    if k.kind == 'fn' and k.name not in own.get(x.of[0], ()):
                        wait_on(k, [n for n in (x.of[0],) if n in defs] + ['.' + k.name], {x.of[1]}, False)
            if x.kids is not None:
                visit(p, x.kids, need if x.kind != 'mod' else [])

    def wait_on(x, need, refs, item=True):
        left = [set(need) - seen, x if item else None, refs]
        if not left[0]:
            keep.add(id(left[1]))
            ref(refs)
        for n in left[0]:
            wait.setdefault(n, []).append(left)

    for p, (_, t, ps) in files.items():
        if ps is None:
            ref(words(t))
        elif asis(p):
            ref(ps[2])
        else:
            ref(ps[1])
    for p, (_, t, ps) in files.items():
        if ps is not None and not (asis(p)):
            visit(p, ps[0], [])
    while todo:
        n = todo.pop()
        for w in wait.pop(n, ()):
            w[0].discard(n)
            if not w[0]:
                keep.add(id(w[1]))
                ref(w[2])
    out = {}
    for p, (full, t, ps) in files.items():
        if ps is None or asis(p):
            out[p] = full
            continue
        buf, at = [], 0

        def emit(its):
            nonlocal at
            for x in its:
                if id(x) in drop or id(x) not in keep:
                    buf.extend((t[at:x.a], nl(t[x.a:x.b])))
                    at = x.b
                elif x.kids is not None:
                    emit(x.kids)
                elif whole(p, x):
                    buf.extend((t[at:x.a], full[x.a:x.b]))
                    at = x.b
                elif x.leaves:
                    gone = [l for l in x.leaves if l[0] in defs and l[0] not in seen]
                    if len(gone) == len(x.leaves) and '*' not in t[x.a:x.b] and ' as ' not in t[x.a:x.b] and 'self' not in t[x.a:x.b]:
                        buf.extend((t[at:x.a], nl(t[x.a:x.b])))
                        at = x.b
                    for _, a, b in gone if at != x.b else ():
                        e = b + 1 if t[b] == ',' else b
                        buf.append(t[at:a])
                        at = e
                elif x.kind == 'fn' and x.body is not None:
                    buf.extend((t[at:x.q], '#[verifier::external_body] ', t[x.q:x.body], '{ unimplemented!() }', nl(t[x.body:x.b])))
                    at = x.b
        emit(ps[0])
        buf.append(t[at:])
        out[p] = ''.join(buf)
    return out
