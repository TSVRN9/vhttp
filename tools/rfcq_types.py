"""Receiver types for the RFC-quantity gate (tools/rfc_quantity.py; carryovers r9a2-resolver, sc-rfcq-resolve).

A method call `x.m(..)`, a view `x@` and a `x.deep_view()` name no item of their own: what runs depends on x's type.
Types.of(site) gives, for a fn's body, the type of each receiver the text decides, and None for every other. The one
rule the callers rely on: a type is only ever used to NARROW a candidate set (rfc_quantity.py Gate.methods), and a None
narrows nothing, so a receiver this file cannot type costs over-inclusion (a digest over more text), never a missed
body. So every doubt is a None: a name two bindings can reach (shadowing), a generic parameter, a type alias, a
`use .. as` alias, a struct declared twice, an associated type, a head that is neither a declared type of ours nor in EXT.

A type is (head, args): head a type's last path segment, `[]` for an array or slice (args [T]), `()` for a tuple; an
argument may be None (unknown). References, Box, Rc and Arc are dropped: they view and dispatch as what they hold.
"""
import re

W = r'[A-Za-z_][A-Za-z0-9_]*'
NW = r'(?<![A-Za-z0-9_])'
PRIM = {'u8', 'u16', 'u32', 'u64', 'u128', 'usize', 'i8', 'i16', 'i32', 'i64', 'i128', 'isize', 'int', 'nat', 'bool', 'char', 'str'}
SEQS, MAPS, SETS = {'Seq'}, {'Map', 'IMap'}, {'Set', 'ISet'}
EXT = PRIM | SEQS | MAPS | SETS | {'Multiset', 'Option', 'Result', 'Vec', 'VecDeque', 'String', 'Ghost', 'Tracked', '[]', '()'}
PTR = {'Box', 'Rc', 'Arc'}
SAME = {'Seq': {'skip', 'take', 'subrange', 'push', 'drop_first', 'drop_last', 'insert', 'remove', 'update', 'add', 'filter', 'reverse'},
        'Map': {'insert', 'remove', 'union_prefer_right', 'remove_keys', 'restrict'},
        'Set': {'insert', 'remove', 'union', 'intersect', 'difference', 'filter'}}
NAT = {'len', 'count'}
BOOL = {'contains', 'contains_key', 'contains_value', 'contains_pair', 'is_empty', 'is_prefix_of', 'is_suffix_of', 'all', 'any', 'subset_of', 'submap_of'}


def fwd(b, i):
    while i < len(b) and b[i].isspace(): i += 1
    return i


def close(b, i):
    """Index just past the bracket matching the one at i, any of ( [ {; -1 if none."""
    d = 0
    for j in range(i, len(b)):
        if b[j] in '([{': d += 1
        elif b[j] in ')]}':
            d -= 1
            if d == 0: return j + 1
    return -1


def angle(t, i):
    """Index just past the `>` matching the `<` at i (`->` is no bracket); -1 if none."""
    d = 0
    for j in range(i, len(t)):
        if t[j] == '<': d += 1
        elif t[j] == '>' and t[j - 1] != '-':
            d -= 1
            if d == 0: return j + 1
    return -1


def commas(t):
    """t split at its commas outside every bracket, `<..>` included (type and parameter lists)."""
    out, d, a = [], 0, 0
    for j, c in enumerate(t):
        if c in '([{<': d += 1
        elif c in ')]}' or (c == '>' and t[j - 1:j] not in ('-', '=')): d -= 1
        elif c == ',' and d == 0:
            out.append(t[a:j]); a = j + 1
    out.append(t[a:])
    return [x.strip() for x in out if x.strip()]


def generic_list(t):
    """The parameter names, lifetimes left out, of a generics list `<'a, T: X, const N: usize>` at the front of t."""
    t = t.lstrip()
    if not t.startswith('<'): return []
    e = angle(t, 0)
    if e < 0: return re.findall(W, t)
    return [m.group(1) for m in (re.match(r'(?:const\s+)?(%s)' % W, p) for p in commas(t[1:e - 1])) if m]


def generic_names(t):
    return set(generic_list(t))


def words(ty, out=None):
    """Every head in ty; None among them when a part is unknown."""
    out = set() if out is None else out
    if ty is None: out.add(None)
    else:
        out.add(ty[0])
        for a in ty[1]: words(a, out)
    return out


class Types:
    def __init__(self, gate, spans, chain):
        """gate: rfc_quantity.py's Gate; spans, chain: its pattern_spans(b) and chain(b, j)."""
        self.g, self.spans, self.chain = gate, spans, chain
        self.structs, self.enums, self.traits, self.aliases, self.renamed = {}, {}, set(), set(), set()
        self.memo, self.blocks, self.impl_args = {}, {}, {}
        for _, _, f in gate.acc.rs_files(gate.root):
            s = gate.src(f)
            for u in re.finditer(NW + r'use\b([^;]*);', s):
                self.renamed |= set(re.findall(r'\bas\s+(%s)' % W, u.group(1)))
            for m in re.finditer(NW + r'(struct|enum|union|trait|type)\s+(%s)' % W, s):
                kind, nm = m.groups()
                if kind == 'trait': self.traits.add(nm)
                elif kind == 'type':
                    if not gate.block_at(f, m.start()): self.aliases.add(nm)  # an associated `type V = ..` names no type by itself
                elif kind == 'enum': self.enums.setdefault(nm, []).append(self.variants(s, m.end()) + (f,))
                else: self.structs.setdefault(nm, []).append(self.fields(s, m.end()))
        self.ours = set(self.structs) | set(self.enums)

    @staticmethod
    def fields(s, i):
        """([generics], {field or position: type text}) of the struct whose name ends at i."""
        gen, i = generic_list(s[i:]), fwd(s, i)
        if s[i:i + 1] == '<':
            i = angle(s, i)
            if i < 0: return gen, {}
        while i < len(s) and s[i] not in '({;': i += 1
        if s[i:i + 1] not in ('(', '{'): return gen, {}
        e = close(s, i)
        out = {}
        for n, p in enumerate(commas(s[i + 1:e - 1])):
            p = re.sub(r'#\s*\[[^\]]*\]', ' ', p).strip()
            p = re.sub(r'^pub(\s*\([^)]*\))?\s+', '', p)
            p = re.sub(r'^(?:ghost|tracked)\s+', '', p)
            if s[i] == '(': out[str(n)] = p
            else:
                m = re.match(r'(%s)\s*:(?!:)(.*)$' % W, p, re.S)
                if m: out[m.group(1)] = m.group(2)
        return gen, out

    @classmethod
    def variants(cls, s, i):
        """(generics, {variant: {field or position: type text}}) of the enum whose name ends at i."""
        gen, i = generic_names(s[i:]), s.find('{', i)
        e = close(s, i) if i >= 0 else -1
        if e < 0: return gen, {}
        out = {}
        for p in commas(s[i + 1:e - 1]):
            m = re.match(r'(?:#\s*\[[^\]]*\]\s*)*(%s)\s*(?=[({]|$)' % W, p)
            if m: out[m.group(1)] = cls.fields(p + ';', m.end())[1]
        return gen, out

    def payload(self, enum, var, f, file):
        """The type of field (or position) f of enum::var, named in file (whose own enum shadows a namesake elsewhere)."""
        ds = self.enums.get(enum, [])
        ds = ds if len(ds) == 1 else [d for d in ds if d[2] == file]
        if len(ds) != 1 or enum in self.structs or enum in self.renamed: return None
        t = ds[0][1].get(var, {}).get(f)
        return self.parse(t, ds[0][0], (enum, [])) if t else None

    def parse(self, t, gen=frozenset(), selfty=None, sub=None):
        """The type t spells, None when any doubt is left; gen: the generic parameter names in scope,
        sub: the types some of them stand for."""
        t = t.strip()
        while True:
            m = re.match(r"&\s*(?:'\w+\s*)?(?:mut\s+)?|tracked\s+", t)
            if not m or not m.group(0): break
            t = t[m.end():]
        if t.startswith('('):
            if close(t, 0) != len(t): return None
            if not t[1:-1].rstrip().endswith(',') and len(commas(t[1:-1])) == 1: return self.parse(t[1:-1], gen, selfty, sub)
            return ('()', [self.parse(x, gen, selfty, sub) for x in commas(t[1:-1])])
        if t.startswith('['):
            return ('[]', [self.parse(t[1:-1].split(';')[0], gen, selfty, sub)]) if close(t, 0) == len(t) else None
        m = re.match(r'((?:%s\s*::\s*)*)(%s)\s*' % (W, W), t)
        if not m: return None
        quals, head, rest = re.findall(W, m.group(1)), m.group(2), t[m.end():]
        if any(q[:1].isupper() for q in quals): return None  # an associated type
        if head == 'Self' and not rest: return selfty
        if sub and head in sub and not rest and not quals: return sub[head]
        if head in gen or head in self.renamed or head in self.aliases or head in self.traits: return None
        args = []
        if rest:
            if not rest.startswith('<') or angle(rest, 0) != len(rest): return None
            args = [self.parse(a, gen, selfty, sub) for a in commas(rest[1:-1]) if not a.startswith("'")]
        if head in self.ours: return (head, args)
        if head in PTR and args: return args[0]
        return (head, args) if head in EXT else None

    def scope(self, site):
        """(generic names in scope, type of Self) at a fn site."""
        f, k = site[0], site[1]
        s = self.g.src(f)
        gen = generic_names(s[re.compile(r'fn\s+\w+').match(s, k).end():])
        g2, me = self.block(site)
        return gen | g2, me

    def block(self, site):
        """(generic names, implementing type) of the impl or trait block around a fn; the type is None for a trait's own
        block, a blanket impl (`impl<T: X> Tr for T`), a free fn, or a header this cannot read."""
        f, k = site[0], site[1]
        s, blk = self.g.src(f), self.g.block_at(f, k)
        if not blk: return set(), None
        if (f, blk[0]) in self.blocks: return self.blocks[(f, blk[0])]
        h0 = max(s.rfind(x, 0, blk[0] - 1) for x in ';{}') + 1
        m = re.search(NW + r'(impl|trait)\b', s[h0:blk[0]])
        head = s[h0 + m.end():blk[0] - 1] if m else ''
        if not m: res = (set(), None)
        elif m.group(1) == 'trait': res = (generic_names(head[re.match(r'\s*\w*', head).end():]), None)
        else:
            gen, head = generic_names(head), head.strip()
            if head.startswith('<'): head = head[angle(head, 0):]
            d, a, e = 0, 0, len(head)
            for i, c in enumerate(head):  # `Tr<..> for T<..> where ..`: the type is between them
                d += (c in '([<') - (c in ')]' or (c == '>' and head[i - 1:i] != '-'))
                w = d == 0 and re.match(r'\s(for|where)\b(?!\s*<)', head[i:])
                if w and w.group(1) == 'for': a = i + w.end()
                elif w:
                    e = i; break
            res = (gen, self.parse(head[a:e], gen))
            t = head[a:e].strip()
            if t.endswith('>') and '<' in t: self.impl_args[(f, blk[0])] = [x for x in commas(t[t.index('<') + 1:-1]) if not x.startswith("'")]
        self.blocks[(f, blk[0])] = res
        return res

    def ret(self, site, recv=None):
        """The type a fn returns, called on a receiver of type recv (a method); None when unknown."""
        s = self.g.src(site[0])
        m = re.compile(r'fn\s+\w+').match(s, site[1])
        p = s.find('(', m.end())
        g = fwd(s, m.end())
        if s[g:g + 1] == '<': p = s.find('(', angle(s, g))
        r = re.match(r'\s*->\s*', s[close(s, p):])
        if not r: return None
        a = close(s, p) + r.end()
        i, d = a, 0
        while i < len(s):  # the type ends at the body, a `;`, or a clause keyword outside brackets
            c = s[i]
            if d == 0 and (c in '{;,' or re.match(r'\s(?:recommends|decreases|when|via|where|requires|ensures|returns)\b', s[i:i + 12])): break
            if c in '([<': d += 1
            elif c in ')]' or (c == '>' and s[i - 1] != '-'): d -= 1
            i += 1
        t = s[a:i].strip()
        n = re.match(r'\(\s*%s\s*:(?!:)(.*)\)$' % W, t, re.S)
        gen, me = self.scope(site)
        if n: t = n.group(1)
        sub = {}
        hdr = self.impl_args.get((site[0], self.g.block_at(site[0], site[1])[0])) if recv and me else None
        if hdr and len(hdr) == len(recv[1]):  # `impl<T> .. for CapVec<T>` on a CapVec<X>: T is X
            sub = {h: a for h, a in zip(hdr, recv[1]) if h in gen and hdr.count(h) == 1}
        if re.match(r'Self\s*::\s*V$', t):  # a View impl's `-> Self::V` with `type V = X;` in the impl
            blk = self.g.block_at(site[0], site[1])
            v = re.findall(NW + r'type\s+V\s*=\s*([^;]*);', s[blk[0]:blk[1]]) if blk else []
            t = v[0] if len(v) == 1 else ''
        return self.parse(t, gen, recv or me, sub)

    def const(self, site, nm):
        """The declared type of the constant a bare NAME in a fn reads."""
        try:
            d = self.g.const_of(nm, site[0], site[1])
        except Exception:  # ambiguous: digest() refuses it where the text is hashed
            return None
        m = d and re.match(r'\s*(?:const|static)\s+(?:mut\s+)?%s\s*:([^=]*)=' % W, d[3])
        return self.parse(m.group(1)) if m else None

    def params(self, site):
        s = self.g.src(site[0])
        m = re.compile(r'fn\s+\w+').match(s, site[1])
        g = fwd(s, m.end())
        p = s.find('(', angle(s, g) if s[g:g + 1] == '<' else g)
        return commas(s[p + 1:close(s, p) - 1])

    def of(self, site):
        """{offset in the body of an accessor (chain's start): its receiver's type or None}; an offset absent is unknown."""
        key = (site[0], site[1])
        if key not in self.memo: self.memo[key] = Body(self, site).run()
        return self.memo[key]

    def field(self, ty, nm):
        if ty is None: return None
        if ty[0] == '()' and nm.isdigit(): return ty[1][int(nm)] if int(nm) < len(ty[1]) else None
        ds = self.structs.get(ty[0], [])
        if len(ds) != 1 or ty[0] in self.enums or nm not in ds[0][1]: return None
        gen = ds[0][0]
        return self.parse(ds[0][1][nm], gen, None, dict(zip(gen, ty[1])) if len(gen) == len(ty[1]) else None)

    def view(self, ty):
        """The type of `x@`."""
        if ty is None: return None
        if ty[0] in ('Ghost', 'Tracked') and ty[1]: return ty[1][0]
        if ty[0] in ('Vec', '[]') and ty[1]: return ('Seq', [ty[1][0]])
        if ty[0] in ('str', 'String'): return ('Seq', [('char', [])])
        return self.call(ty, 'view') if ty[0] in self.ours else None

    def call(self, ty, nm):
        """The return type of method nm on a receiver of type ty."""
        if ty is None: return None
        c = self.g.methods(ty, nm)
        if len(c) == 1 and ty[0] in self.ours: return self.ret(c[0], ty)
        if c or ty[0] in self.ours: return None
        h = {'IMap': 'Map', 'ISet': 'Set'}.get(ty[0], ty[0])
        if nm in SAME.get(h, ()): return ty
        if h in ('Seq', 'Map', 'Set', 'Multiset') and nm in NAT: return ('nat', [])
        if h in ('Seq', 'Map', 'Set') and nm in BOOL: return ('bool', [])
        if h == 'Seq' and nm in ('last', 'first', 'index') and ty[1]: return ty[1][0]
        if h == 'Map' and nm == 'dom' and ty[1]: return ('Set' if ty[0] == 'Map' else 'ISet', ty[1][:1])
        if h == 'Option' and nm == 'unwrap' and ty[1]: return ty[1][0]
        if h == 'Map' and nm == 'index' and len(ty[1]) == 2: return ty[1][1]
        return None


class Body:
    def __init__(self, t, site):
        self.t, self.site, self.at, self.busy, self.vt = t, site, {}, set(), {}
        lo, hi = t.g.body(site)
        self.b = t.g.src(site[0])[lo:hi]
        self.gen, self.me = t.scope(site)
        self.par = {}
        for p in t.params(site):
            m = re.match(r'(?:tracked\s+|mut\s+)*(%s)\s*:(?!:)(.*)$' % W, p, re.S)
            if re.match(r"(?:tracked\s+|mut\s+|&\s*(?:'\w+\s+)?(?:mut\s+)?)*self$", p): self.par['self'] = self.me
            elif m: self.par[m.group(1)] = t.parse(m.group(2), self.gen, self.me)
        self.binds()

    def binds(self):
        """self.bound: {name: [(offset, scope lo, scope hi)]} of every place the body binds a name: patterns, `let`s, closure
        and quantifier binders. A match arm's names live in that arm; every other binding is taken to reach everywhere."""
        b, self.bound, self.arms, seen = self.b, {}, [], {}
        for a, e in self.t.spans(b):
            k = b.find('=>', e) if re.match(r'\s*(?:if\b[^{};]*?)?=>', b[e:]) else -1
            lo, hi = 0, len(b)
            if k >= 0:
                lo, j, d = a, fwd(b, k + 2), 0
                if b[j:j + 1] == '{': hi = close(b, j)
                else:
                    while j < len(b) and not (d == 0 and b[j] in ',)]}'):
                        d += (b[j] in '([{') - (b[j] in ')]}'); j += 1
                    hi = j
                if hi < 0: lo, hi = 0, len(b)
                self.arms.append((a, e))
            for m in re.finditer(W, b[a:e]): seen[a + m.start()] = (m.group(0), lo, hi)
        for m in re.finditer(NW + r'(%s)\s*(?=[:|,])' % W, b):  # `|x: T, y|`: a binder the spans may not see (`= |x| ..`)
            j, d = m.start() - 1, 0
            while j >= 0:
                if b[j] in ')]}>': d += 1
                elif b[j] in '([{<':
                    if d == 0: break
                    d -= 1
                elif b[j] == ';' and d == 0: break
                elif b[j] == '|' and d == 0:
                    if m.start() not in seen: seen[m.start()] = (m.group(1), 0, len(b))
                    break
                j -= 1
        for i, (n, lo, hi) in seen.items(): self.bound.setdefault(n, []).append((i, lo, hi))

    def ends_at(self, z):
        """The type of the primary expression that ends just before z (the left side of `matches`)."""
        b = self.b
        for m in re.finditer(W, b[max(0, z - 300):z]):
            i = max(0, z - 300) + m.start()
            k = i - 1
            while k >= 0 and b[k].isspace(): k -= 1
            if (i and (b[i - 1].isalnum() or b[i - 1] == '_')) or (k >= 0 and (b[k] == '.' or b[k - 1:k + 1] in ('->', '::'))): continue
            ty, e = self.expr(i)
            if fwd(b, e) == z: return ty
        return None

    def pattern(self, i):
        """The type a pattern must have at i, the start of a subpattern: from the constructor or tuple around it, or from
        the matched expression."""
        b = self.b
        j, d, pos = i - 1, 0, 0
        arm = next((a for a, e in self.arms if a <= i < e), None)
        while j >= 0 and j >= (arm if arm is not None else 0):
            c = b[j]
            if c in ')]}': d += 1
            elif c in '([{':
                if d == 0: break
                d -= 1
            elif d == 0 and c == ',': pos += 1
            elif d == 0 and re.search(NW + r'matches$', b[:j + 1]): return self.ends_at(j - 6)
            elif d == 0 and c in ';=': return None
            elif d == 0 and re.search(NW + r'let$', b[:j + 1]):  # `let PAT = e`, `if let PAT = e`
                k, d2 = i, 0
                while k < len(b) and not (b[k] == '=' and d2 == 0):
                    d2 += (b[k] in '([{') - (b[k] in ')]}'); k += 1
                ty, e = self.expr(k + 1)
                return ty if b[fwd(b, e):fwd(b, e) + 1] in (';', '{') else None
            j -= 1
        else:
            if arm is None: return None
            o, d = arm - 1, 0  # the `{` of the match around the arm, and what it matches on
            while o >= 0:
                if b[o] in ')]}': d += 1
                elif b[o] in '([{':
                    if d == 0: break
                    d -= 1
                o -= 1
            if o < 0 or b[o] != '{': return None
            for m in re.finditer(NW + r'match\b', b[:o]):
                ty, e = self.expr(m.end())
                if fwd(b, e) == o: return ty
            return None
        path = re.search(r'((?:%s\s*::\s*)*)(%s)\s*$' % (W, W), b[:j])
        if b[j] == '[': return None
        if not path or path.group(2) in ('let', 'ghost', 'tracked', 'mut'):
            if b[j] != '(': return None
            ty = self.pattern(j)
            return ty[1][pos] if ty and ty[0] == '()' and pos < len(ty[1]) else None
        segs, v = re.findall(W, path.group(1)), path.group(2)
        fld = str(pos)
        if b[j] == '{':
            k = i  # `f: pat` binds in pat; `f` alone binds f
            q = re.search(r'(%s)\s*:\s*(?:ref\s+|mut\s+)*$' % W, b[j + 1:i])
            fld = q.group(1) if q else (re.match(W, b[i:]) or re.match('', '')).group(0)
        if segs:
            if segs[-1] == 'Self': return self.t.payload(self.me[0], v, fld, self.site[0]) if self.me else None
            return self.t.payload(segs[-1], v, fld, self.site[0]) if segs[-1] not in self.gen else None
        if v == 'Some' and pos == 0:
            ty = self.pattern(path.start(2))
            return ty[1][0] if ty and ty[0] == 'Option' and ty[1] else None
        return self.t.field((v, []), fld) if v in self.t.structs and v not in self.gen | self.t.renamed else None

    def var(self, n, use):
        """The type of the name n read at offset use, when exactly one binding (a parameter is one) can reach it."""
        at = [x for x in self.bound.get(n, []) if x[1] <= use < x[2]]
        if n in self.par: return None if at else self.par[n]
        if len(at) != 1: return None
        i = at[0][0]
        if i in self.vt: return self.vt[i]
        if i in self.busy: return None
        self.busy.add(i)
        b, ty, j = self.b, None, fwd(self.b, i + len(n))
        let = re.search(NW + r'let\s+(?:ghost\s+|tracked\s+)?(?:mut\s+)?$', b[:i])
        if b[j:j + 1] == ':' and b[j + 1:j + 2] != ':' and (let or re.search(r'[|,]\s*$', b[:i])):
            k, d = j + 1, 0
            while k < len(b) and not (d == 0 and b[k] in '|,=;{'):  # the ascription's end
                d += (b[k] in '([<') - (b[k] in ')]' or (b[k] == '>' and b[k - 1] != '-'))
                if d < 0: break
                k += 1
            ty = self.t.parse(b[j + 1:k], self.gen, self.me)
        elif let and b[j:j + 1] == '=' and b[j + 1:j + 2] not in ('=', '>'):
            ty, e = self.expr(j + 1)
            if b[fwd(b, e):fwd(b, e) + 1] != ';': ty = None
        elif not let and any(a <= i < e for a, e in self.t.spans(b)): ty = self.pattern(i)
        self.busy.discard(i)
        self.vt[i] = ty
        return ty

    def expr(self, i):
        """(type, end) of the primary expression at i with its accessors; the accessors' receivers are recorded."""
        b = self.b
        i = fwd(b, i)
        while b[i:i + 1] == '&': i = fwd(b, i + 1)
        ty, e = self.prim(i)
        return self.walk(ty, e)

    def walk(self, ty, e):
        for kind, a, z, nm in self.t.chain(self.b, e):
            self.at[a] = ty
            if kind == 'view': ty = self.t.view(ty)
            elif kind == 'method': ty = self.t.call(ty, nm)
            elif kind == 'index':
                rng = '..' in self.b[a:z]
                if ty and ty[0] in ('Seq', 'Vec', '[]') and ty[1] and not rng: ty = ty[1][0]
                elif ty and ty[0] in MAPS and len(ty[1]) == 2: ty = ty[1][1]
                else: ty = None
            elif kind == 'num' and ty and ty[0] == 'Option' and nm in ('0', 'Some_0'): ty = ty[1][0] if ty[1] and self.b[a] == '-' else None
            elif self.b[a] == '-': ty = None  # `x->f`: a variant's field
            else: ty = self.t.field(ty, nm)
            e = z
        return ty, e

    def prim(self, i):
        b, t = self.b, self.t
        if b[i:i + 1] == '(':  # `(e)`, `(&e)`, `(*e)`, `(e as T)`: only when e is one primary
            z = close(b, i)
            if z < 0: return None, i
            j = fwd(b, i + 1)
            while b[j:j + 1] in ('&', '*'): j = fwd(b, j + 1)
            if j >= z - 1 or not re.match(r'[A-Za-z_(]', b[j]): return None, z
            ty, e = self.expr(j)
            e = fwd(b, e)
            m = re.match(r'as\s+(\w+)\s*\)', b[e:z])
            if m: return t.parse(m.group(1), self.gen, self.me), z
            return (ty if e == z - 1 else None), z
        m = re.match(W, b[i:])
        if not m: return None, i
        segs, e = [m.group(0)], i + m.end()
        while True:  # a::b::<T>::c
            k = fwd(b, e)
            if b[k:k + 2] != '::': break
            k = fwd(b, k + 2)
            if b[k:k + 1] == '<':
                e = angle(b, k)
                if e < 0: return None, i + m.end()
                continue
            n = re.match(W, b[k:])
            if not n: return None, k
            segs.append(n.group(0)); e = k + n.end()
        k = fwd(b, e)
        last = segs[-1]
        up = lambda x: x[:1].isupper()
        if b[k:k + 1] == '!' and b[k + 1:k + 2] in ('(', '[', '{'):
            z = close(b, k + 1)
            return ((('Seq', [None]) if last == 'seq' and len(segs) == 1 else None), z if z > 0 else e)
        if b[k:k + 1] == '(':
            z = close(b, k)
            if z < 0: return None, e
            if last in ('old', 'final') and len(segs) == 1: return self.expr(k + 1)[0], z
            if up(last): return self.ctor(segs), z
            if len(segs) > 1 and segs[-2] in SEQS | MAPS | SETS: return (segs[-2], [None] * (2 if segs[-2] in MAPS else 1)), z
            c = t.g.free(self.site, last, segs[:-1])
            return (t.ret(c[0]) if len(c) == 1 else None), z
        if up(last) and last != 'Self':
            if b[k:k + 1] == '{' and not last.isupper() and self.ctor(segs):
                z = close(b, k)
                return self.ctor(segs), (z if z > 0 else e)
            return (t.const(self.site, last) if len(segs) == 1 and last.isupper() else None), e
        return (self.var(last, i) if len(segs) == 1 else None), e

    def ctor(self, segs):
        """`S {..}`, `S(..)`: type S; `E::V ..`: type E."""
        t, last = self.t, segs[-1]
        if len(segs) > 1 and segs[-2][:1].isupper(): last = segs[-2]
        elif last not in t.structs: return None
        if last == 'Self': return self.me
        return t.parse(last, self.gen, self.me)

    def run(self):
        b = self.b
        for m in re.finditer(r'(?:%s)|[(]' % W, b):
            i = m.start()
            if i and (b[i - 1].isalnum() or b[i - 1] == '_'): continue
            k = i - 1
            while k >= 0 and b[k].isspace(): k -= 1
            if k >= 0 and b[k - 1:k + 1] != '..' and (b[k] == '.' or b[k - 1:k + 1] in ('->', '::')): continue
            if b[i] == '(' and k >= 0 and (b[k] in '>)]!' or (re.match(r'\w', b[k]) and not re.search(NW + r'(?:if|match|in|return|else|as)$', b[:k + 1]))): continue
            self.expr(i)
        return self.at
