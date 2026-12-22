"""Which fn a call names, read from Rust/Verus source text (docs/rca/2026-12-22-callers-bare-names.md). A library:
tools/proof_callers.py uses it. No proof: rustc and Verus decide what a name means, this reads the same rules off the text.

Tree(root) reads ROOT/crates/*/src from each crate's lib.rs and main.rs through its `mod` items. Tree.defs is every fn
(Fn: crate, path, name, proof, has_self, pos); Tree.calls(names) yields a Call for every call of a fn whose last
segment is in names: `f(..)`, `a::b::f(..)`, `Type::f(..)`, `Self::f(..)`, `<T as Tr>::f(..)`, `T::f(..)` on a bounded
generic, `x.f(..)`, `via f`, `broadcast use a::f;`. An import, a definition, a comment, a string or a bare mention is no call.
Call.hits is the set of definitions the text allows, and Call.sure is True only when it settles the definition:
  - names are looked up as rustc does: block scopes outwards, then the module, then crate names; an item or a named
    import before a glob; a glob brings only what is visible; `use .. as`, nested groups, `pub use` followed;
  - `Self`, a type path, an alias (`type A = B`) and a qualified path go to that type's impls (inherent before trait), a
    trait path or a bounded generic to the trait's own fn;
  - a method call goes by its receiver where the text gives its type: `self`, a parameter or `let` with a written type, a
    field of such a one (a struct's parameter read as the argument written). Without one, a `lemma_`-style name that only
    one definition, or only one trait's fn, has in the workspace and no method in tools/outside-proof-methods.txt is it.
Not sure (hits hold what is possible): two definitions left, a name a local binding shadows, a call in an argument or body
of a macro not in TRANSPARENT, a name an outer scope gives past an inner glob from outside the workspace, an
import of something the text does not show.
Fails (Fail): a `mod` without its file, a file under src/ no `mod` reaches, unbalanced brackets, a `proof fn` inside a macro.
cfg attributes are not read: both sides of a `#[cfg]` are in the tree.
"""
import bisect
import os
import re

# macros whose arguments are ordinary code, read in place
TRANSPARENT = {'verus', 'proof', 'calc', 'seq', 'set', 'map', 'assert', 'assert_eq', 'assert_ne', 'vec', 'matches', 'assert_by',
               'assert_by_contradiction', 'assert_seqs_equal', 'panic', 'format', 'write', 'writeln', 'println', 'eprintln', 'debug_assert'}
LEX = re.compile(r'''//[^\n]*|/\*|(?<![A-Za-z0-9_])(?:b|c)?r(\#*)"|(?<![A-Za-z0-9_])[bc]?"|b?'(?:\\(?:u\{[^}]*\}|x..|.)|[^\\'\n])'|"''')
OPEN, CLOSE = '([{', ')]}'
EVENT = re.compile(r'[{}]|\b(mod|use|impl|trait|fn|struct|enum|union|type)\b|\b(\w+)!\s*(?:(\w+)\s*)?([({\[])')
MODS = re.compile(r'(?:\b(?:pub(?:\s*\([^)]*\))?|open(?:\s*\([^)]*\))?|closed|uninterp|broadcast|axiom|proof|spec(?:\s*\(checked\))?|exec|tracked|const|'
                  r'unsafe|async|default)\s+)*$')
ID = re.compile(r'[A-Za-z_]\w*')
# a name a fn binds: by `let`, as a parameter or a field (`x:`), in a closure's or quantifier's `|a, b|`
LOCAL = re.compile(r'\blet\s+(?=(?:(?:ghost|tracked|mut|Ghost|Tracked)\b[\s(]*)*(\w+))|(?<!:)\b(\w+)\s*:(?!:)|\|(?=\s*((?:\w+\s*,\s*)*(?:\w+\s*\|)?))')
EXT = 'ext'
OUTSIDE = 'outside-proof-methods.txt'
GHOST = re.compile(r'(?:lemma|theorem|sat|fact|sanity)_')   # names std gives no method


class Fail(Exception):
    pass


def outside_names(root):
    """The proof methods vstd and vest_lib give: OUTSIDE, read at the versions named there, which Cargo.lock must still have."""
    try:
        lock = open(os.path.join(root, 'Cargo.lock'), encoding='utf-8').read()
    except OSError:
        return set()   # a fixture with no dependencies
    out, here = set(), os.path.dirname(os.path.abspath(__file__))
    for l in open(os.path.join(here, OUTSIDE), encoding='utf-8'):
        if l.startswith('@'):
            name, ver = l[1:].split()
            got = re.findall(r'name = "%s"\nversion = "([^"]*)"' % name, lock)
            if got and got != [ver]:
                raise Fail('Cargo.lock has %s %s, tools/%s was read at %s: regenerate it (its first lines say how)' % (name, ', '.join(got), OUTSIDE, ver))
        elif l.strip() and l[0] != '#':
            out.add(l.strip())
    return out


def blank(s):
    """s with comments, strings and char literals replaced by spaces (newlines and length kept)."""
    out, i = [], 0
    while True:
        m = LEX.search(s, i)
        if not m:
            out.append(s[i:])
            return ''.join(out)
        t, a, b = m.group(), m.start(), m.end()
        if t == '/*':
            d = 1
            while d and b < len(s):
                n = re.compile(r'/\*|\*/').search(s, b)
                if not n:
                    b = len(s)
                    break
                d += 1 if n.group() == '/*' else -1
                b = n.end()
        elif t.startswith('//'):
            pass
        elif t.endswith('"') and 'r' in t:
            j = s.find('"' + m.group(1), b)
            b = len(s) if j < 0 else j + 1 + len(m.group(1))
        elif t.endswith('"'):
            while b < len(s) and s[b] != '"':
                b += 2 if s[b] == '\\' else 1
            b = min(b + 1, len(s))
        out.append(s[i:a])
        out.append(re.sub(r'[^\n]', ' ', s[a:b]))
        i = b


def angle(s, i):
    """The index after the `>` that closes the `<` at s[i] (`->` and `=>` skipped), or -1."""
    d = 0
    for j in range(i, min(len(s), i + 4000)):
        c = s[j]
        if c == '<':
            d += 1
        elif c == '>' and s[j - 1] not in '-=':
            d -= 1
            if d == 0:
                return j + 1
        elif c in ';{' and d <= 1 and c == ';' and s[i:j].count('[') == s[i:j].count(']'):
            return -1
    return -1


def angle_back(s, i):
    """The index of the `<` that opens the `>` at s[i], or -1."""
    d = 0
    for j in range(i, max(-1, i - 4000), -1):
        c = s[j]
        if c == '>' and s[j - 1] not in '-=':
            d += 1
        elif c == '<':
            d -= 1
            if d == 0:
                return j
    return -1


def split_top(s, sep=','):
    """s split at each sep outside brackets."""
    out, d, a = [], 0, 0
    for i, c in enumerate(s):
        if c in '([{<':
            d += 1
        elif c in ')]}' or c == '>' and s[i - 1:i] not in ('-', '='):
            d -= 1
        elif c == sep and d == 0:
            out.append(s[a:i])
            a = i + 1
    return [x.strip() for x in out + [s[a:]] if x.strip()]


def type_path(t):
    """(segments, generic arguments) of the type t with references removed (Tracked, Ghost and Box looked through), or None."""
    while True:
        t = re.sub(r"^(?:&\s*|'\w+\s+|mut\b\s*|dyn\b\s*|tracked\b\s*|ghost\b\s*)+", '', t.strip())
        m = re.match(r'(?:::\s*)?[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*', t)
        if not m:
            return None
        segs = [x.strip() for x in m.group().split('::')]
        rest = t[m.end():].strip()
        if rest.startswith('::') and rest[2:].strip().startswith('<'):
            rest = rest[2:].strip()
        args = []
        if rest.startswith('<'):
            e = angle(rest, 0)
            if e < 0 or rest[e:].strip():
                return None
            args = split_top(rest[1:e - 1])
        elif rest:
            return None
        if segs[-1] in ('Tracked', 'Ghost', 'Box') and len(args) == 1:
            t = args[0]
            continue
        return segs, args


class Scope:
    """A crate root or module (kind 'mod'), an impl, a trait or a block."""
    def __init__(self, kind, name, parent, file, start, end):
        self.kind, self.name, self.parent, self.file, self.start, self.end = kind, name, parent, file, start, end
        self.types, self.fns, self.uses, self.marks, self.words = {}, {}, [], [], set()
        self.generics = self.self_text = self.trait_text = ''

    def mod(self):
        s = self
        while s.kind != 'mod':
            s = s.parent
        return s

    def outer(self, *kinds):
        s = self
        while s and s.kind not in kinds:
            s = s.parent
        return s

    def path(self):
        p, s = [], self
        while s.parent:
            if s.kind != 'block':
                p.append(s.name)
            s = s.parent
        return p[::-1]


class Type:
    """A struct, enum, union, trait or alias."""
    def __init__(self, kind, name, scope, vis, file, pos):
        self.kind, self.name, self.scope, self.vis, self.file, self.pos = kind, name, scope, vis, file, pos
        self.body = None  # a trait's Scope
        self.params = []  # its type and const parameters


class Fn:
    def __init__(self, crate, name, scope, vis, proof, file, pos):
        self.crate, self.name, self.scope, self.vis, self.proof, self.file, self.pos = crate, name, scope, vis, proof, file, pos
        self.end = self.sig_end = pos
        self.generics = ''
        self.params = []
        self.path = '::'.join([crate] + scope.path() + [name])

    @property
    def has_self(self):
        return bool(self.params) and re.match(r"(?:&\s*)?(?:'\w+\s+)?(?:(?:mut|tracked|ghost|proof)\s+)*(?:Tracked\s*\(\s*)?self\b", self.params[0]) is not None


class File:
    def __init__(self, rel, text):
        self.rel, self.s = rel, blank(text)
        self.match, st = {}, []
        for m in re.finditer(r'[()\[\]{}]', self.s):
            c = m.group()
            if c in OPEN:
                st.append(m.start())
            else:
                if not st or OPEN.index(self.s[st[-1]]) != CLOSE.index(c):
                    raise Fail('%s:%d: unbalanced `%s`' % (rel, self.line(m.start()), c))
                self.match[st.pop()] = m.start()
        if st:
            raise Fail('%s:%d: unclosed `%s`' % (rel, self.line(st[-1]), self.s[st[-1]]))
        self.scopes, self.opaque, self.fns = [], [], []

    def line(self, p):
        return self.s.count('\n', 0, p) + 1


class Call:
    def __init__(self, name, file, pos, inside, hits, sure, why, generic):
        self.name, self.file, self.pos, self.inside, self.hits, self.sure, self.why = name, file, pos, inside, hits, sure, why
        self.value = False       # a mention as a value, not a call (calls(values=True))
        self.generic = generic   # through a generic parameter or `Self` in a trait: any impl of the trait may be what runs

    def where(self):
        return '%s:%d' % (self.file.rel, self.file.line(self.pos))


class Tree:
    def __init__(self, root):
        self.renames = []
        self.root, self.crates, self.files, self.defs, self.impls = root, {}, [], [], []
        self.outside = outside_names(root)
        base = os.path.join(root, 'crates')
        if not os.path.isdir(base):
            raise Fail('no crates/ under %s' % root)
        for cr in sorted(os.listdir(base)):
            src = os.path.join(base, cr, 'src')
            if not os.path.isdir(src):
                continue
            seen = set()
            for top in ('lib.rs', 'main.rs'):
                f = os.path.join(src, top)
                if os.path.isfile(f):
                    r = Scope('mod', cr, None, None, 0, 0)
                    r.crate = cr
                    self.crates.setdefault(cr.replace('-', '_'), r)
                    self.read(f, r, src, seen)
            for d, _, fs in os.walk(src):
                for f in sorted(fs):
                    p = os.path.realpath(os.path.join(d, f))
                    if f.endswith('.rs') and p not in seen:
                        raise Fail('%s: no `mod` reaches this file (nothing in it is compiled or verified)' % os.path.relpath(p, os.path.realpath(root)))
        if not self.files:
            raise Fail('no lib.rs or main.rs under %s' % base)
        self.memo, self.busy, self.cut, self.glob_memo, self.glob_busy = {}, {}, 1 << 30, {}, {}
        self.locals = {}   # fn: the names it binds
        self.by_type = {}
        for sc in self.impls:
            self.by_type.setdefault(self.type_key(sc.self_text, sc), []).append(sc)
        self.methods = {}
        for f in self.defs:
            if f.has_self:
                self.methods.setdefault(f.name, set()).add(f)

    # ---- reading ----
    def read(self, path, mod, dirn, seen):
        real = os.path.realpath(path)
        if real in seen:
            return
        seen.add(real)
        rel = os.path.relpath(path, self.root)
        try:
            raw = open(path, encoding='utf-8').read()
        except (OSError, UnicodeDecodeError) as e:
            raise Fail('cannot read %s: %s' % (rel, e))
        f = File(rel, raw)
        s = f.s
        self.files.append(f)
        mod.file, mod.start, mod.end, mod.dir = f, 0, len(s), dirn
        f.scopes.append(mod)
        stack, pending, skip = [(len(s), mod)], None, 0   # (end of the bracket group, its Scope or None)
        crate = mod
        while crate.parent:
            crate = crate.parent
        crate = crate.crate
        for m in EVENT.finditer(s):
            p, t = m.start(), m.group()
            if p < skip:
                continue
            if t == '}':
                stack.pop()
                continue
            if t == '{':
                stack.append((f.match[p], pending))
                if pending:
                    pending.start, pending.end = p, f.match[p]
                    f.scopes.append(pending)
                    pending = None
                continue
            here = next(x for _, x in reversed(stack) if x)
            if m.group(4):
                name, o = m.group(2), m.end() - 1
                if name in TRANSPARENT and not m.group(3):
                    if s[o] == '{':   # its body belongs to the scope around it
                        stack.append((f.match[o], stack[-1][1]))
                    continue
                e = f.match[o]
                f.opaque.append((p, e, name))
                inner = s[o:e]
                if re.search(r'\bproof\s+fn\b', inner):
                    raise Fail('%s:%d: a `proof fn` inside `%s!`: its name and callers cannot be read' % (rel, f.line(p), name))
                if name != 'macro_rules' and stack[-1][1] and stack[-1][1].kind != 'block':
                    here.words |= set(ID.findall(inner))
                skip = e + 1
                continue
            kw = m.group(1)
            nm = re.compile(r'\s+([A-Za-z_]\w*)').match(s, m.end())
            before = s[:p].rstrip()[-1:] if p < 4000 else s[p - 4000:p].rstrip()[-1:]
            pre = s[max(0, p - 200):p]
            mods = MODS.search(pre).group()
            item_pos = before in ('', ';', '}', '{', ']') or bool(mods.strip())
            if kw == 'fn' and not nm or kw != 'fn' and not item_pos or kw not in ('impl', 'use') and not nm:
                continue
            if stack[-1][1] is None:
                e = stack[-1][0]
                b = Scope('block', '', here, f, self.open_of(f, e), e)
                stack[-1] = (e, b)
                f.scopes.append(b)
                here = b
            vm = re.search(r'\bpub(?:\s*\(\s*([^)]*?)\s*\))?\s', mods + ' ')
            vis = '' if not vm else (vm.group(1) or 'pub')
            if kw == 'use':
                if re.search(r'\bbroadcast\s*$', mods):
                    continue
                e = s.index(';', p)
                self.use_tree(s[m.end():e], [], vis, here, p)
                here.marks.append(p)
                skip = e
                continue
            here.marks.append(p)
            if kw == 'mod':
                q = nm.end()
                k = re.compile(r'\s*([;{])').match(s, q)
                if not k:
                    continue
                child = Scope('mod', nm.group(1), here, f, 0, 0)
                child.vis = vis
                if here.kind != 'mod':
                    raise Fail('%s:%d: a `mod` inside a fn body' % (rel, f.line(p)))
                here.types.setdefault(child.name, []).append(child)
                if k.group(1) == '{':
                    pending = child
                    child.dir = os.path.join(here.dir, child.name)
                    continue
                pa = re.search(r'#\[\s*path\s*=\s*"([^"]+)"\s*\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?$', raw[max(0, p - 400):p])
                if pa:
                    q = os.path.normpath(os.path.join(os.path.dirname(path), pa.group(1)))
                    self.read(q, child, os.path.dirname(q), seen)
                    continue
                c1, c2 = os.path.join(here.dir, child.name + '.rs'), os.path.join(here.dir, child.name, 'mod.rs')
                got = [c for c in (c1, c2) if os.path.isfile(c)]
                if len(got) != 1:
                    raise Fail('%s:%d: `mod %s` has %d files' % (rel, f.line(p), child.name, len(got)))
                self.read(got[0], child, os.path.join(here.dir, child.name), seen)
            elif kw == 'impl':
                e = s.index('{', p)
                h = s[m.end():e]
                sc = Scope('impl', '', here, f, 0, 0)
                h0 = h.lstrip()
                if h0.startswith('<'):
                    a = angle(h0, 0)
                    if a < 0:
                        raise Fail('%s:%d: cannot read this impl header' % (rel, f.line(p)))
                    sc.generics, h0 = h0[1:a - 1], h0[a:]
                w = re.search(r'\bwhere\b', h0)
                if w:
                    sc.generics += ', ' + h0[w.end():]
                    h0 = h0[:w.start()]
                k = [x for x in re.finditer(r'\bfor\b(?!\s*<)', h0)]
                if k:
                    sc.trait_text, sc.self_text = h0[:k[-1].start()].strip(), h0[k[-1].end():].strip()
                    sc.name = '<%s as %s>' % (self.squash(sc.self_text), self.squash(sc.trait_text))
                else:
                    sc.self_text = h0.strip()
                    sc.name = self.squash(sc.self_text)
                self.impls.append(sc)
                pending = sc
            elif kw == 'fn':
                fn = Fn(crate, nm.group(1), here, vis, bool(re.search(r'\bproof\s', mods)), f, p)
                here.fns.setdefault(fn.name, []).append(fn)
                self.defs.append(fn)
                f.fns.append(fn)
                q = nm.end()
                g = re.compile(r'\s*<').match(s, q)
                if g:
                    a = angle(s, g.end() - 1)
                    if a < 0:
                        raise Fail('%s:%d: cannot read the generics of fn %s' % (rel, f.line(p), fn.name))
                    fn.generics, q = s[g.end():a - 1], a
                o = re.compile(r'\s*\(').match(s, q)
                if not o:
                    raise Fail('%s:%d: cannot read the parameters of fn %s' % (rel, f.line(p), fn.name))
                fn.params = split_top(s[o.end():f.match[o.end() - 1]])
                fn.sig_end = f.match[o.end() - 1]
                w = re.compile(r'[^{;]*?\bwhere\b([^{;]*?)(?=\b(?:requires|ensures|decreases|recommends|default_ensures|returns|no_unwind|opens_invariants)\b|[{;])').match(s, fn.sig_end)
                if w:
                    fn.generics += ', ' + w.group(1)
            else:
                ty = Type(kw, nm.group(1), here, vis, f, p)
                here.types.setdefault(ty.name, []).append(ty)
                g = re.compile(r'\s*<').match(s, nm.end())
                if g and angle(s, g.end() - 1) > 0:
                    ps = split_top(s[g.end():angle(s, g.end() - 1) - 1])
                    ty.params = [re.sub(r'^const\s+', '', x).split(':')[0].strip() for x in ps if not x.startswith("'")]
                if kw == 'trait':
                    e = s.index('{', p)
                    ty.body = pending = Scope('trait', ty.name, here, f, 0, 0)
                    ty.body.self_type = ty
                    h = re.sub(r'^\s*<.*?>', '', s[nm.end():e], count=1, flags=re.S)
                    ty.supers = [x for x in split_top(h.split(' where ')[0].lstrip().lstrip(':'), '+')]
        for sc in f.scopes:
            sc.marks.sort()
        for fn in f.fns:
            k = bisect.bisect_right(fn.scope.marks, fn.pos)
            fn.end = fn.scope.marks[k] if k < len(fn.scope.marks) else fn.scope.end

    @staticmethod
    def open_of(f, e):
        if not hasattr(f, 'back'):
            f.back = {b: a for a, b in f.match.items()}
        return f.back.get(e, 0)

    @staticmethod
    def squash(t):
        return re.sub(r'\s+', ' ', re.sub(r'\s*([<>,:&()\[\]])\s*', r'\1', t)).strip()

    def use_tree(self, t, pre, vis, scope, pos):
        t = t.strip()
        if t.startswith('{'):
            for x in split_top(t[1:t.rindex('}')]):
                self.use_tree(x, pre, vis, scope, pos)
            return
        m = re.match(r'(::)?\s*(?:r#)?(\w+)\s*(::)?', t)
        if t == '*':
            scope.uses.append((vis, pre, '*'))
        elif not m:
            raise Fail('%s:%d: cannot read this `use`: %s' % (scope.file.rel, scope.file.line(pos), t[:60]))
        elif m.group(3):
            self.use_tree(t[m.end():], pre + ([''] if m.group(1) else []) + [m.group(2)], vis, scope, pos)
        else:
            a = re.match(r'\s*as\s+(\w+)$', t[m.end():])
            segs = pre if m.group(2) == 'self' and pre else pre + [m.group(2)]
            scope.uses.append((vis, segs, a.group(1) if a else segs[-1]))
            if a and a.group(1) != segs[-1]:
                self.renames.append((segs[-1], a.group(1)))

    # ---- names ----
    def visible(self, vis, owner, frm):
        """Whether an item of module `owner` with visibility vis is visible from module frm."""
        if vis == 'pub':
            return True
        o = owner
        if vis == 'crate':
            while o.parent:
                o = o.parent
        elif vis == 'super':
            o = o.parent.mod() if o.parent else o
        elif vis.startswith('in'):
            return True   # wider than the text says: more candidates, never fewer
        while frm:
            if frm is o:
                return True
            frm = frm.parent.mod() if frm.parent else None
        return False

    def in_scope(self, sc, name, ns, frm):
        """(targets, outside): what `name` means as an item of scope sc (a module or block); outside: a glob from outside
        the workspace may give it too. A target is a Scope (module), Type, Fn, EXT or None (named here, not readable)."""
        key = (sc, name, ns, frm)
        if key in self.memo:
            return self.memo[key]
        if key in self.busy:   # a cycle of imports adds nothing here; what depends on it is not kept
            self.cut = min(self.cut, self.busy[key])
            return set(), False
        depth = self.busy[key] = len(self.busy)
        cut0, self.cut = self.cut, depth
        try:
            r = self.named(sc, name, ns, frm)
            if r is None:
                got, out, todo, done = set(), False, [(sc, frm)], set()
                while todo:   # through the globs, each module once per module that imports it
                    at, by = todo.pop()
                    if (at, by) in done:
                        continue
                    done.add((at, by))
                    if at is not sc:
                        g = self.named(at, name, ns, by)
                        if g is not None:
                            got |= g
                            continue
                    for vis, targets in self.globs(at):
                        if self.visible(vis, at.mod(), by):
                            out |= bool(targets & {EXT, None})
                            todo += [(t, at.mod()) for t in targets if isinstance(t, Scope)]
                r = got, out
            else:
                r = r, False
        finally:
            del self.busy[key]
        if self.cut >= depth:
            self.memo[key] = r
        self.cut = min(cut0, self.cut) if self.cut < depth else cut0
        return r

    def named(self, sc, name, ns, frm):
        """What scope sc itself calls `name` (an item or a named import), or None."""
        got = {x for x in (sc.types if ns == 't' else sc.fns).get(name, []) if self.visible(x.vis, sc.mod(), frm)}
        if got:
            return got
        for vis, segs, alias in sc.uses:
            if alias == name and self.visible(vis, sc.mod(), frm):
                r = self.path(segs, sc, ns)
                if not r and not self.path(segs, sc, 'v' if ns == 't' else 't'):
                    r = {None}
                got |= r
        return got or ({None} if name in sc.words else None)

    def globs(self, sc):
        """[(visibility, targets)] of scope sc's glob imports."""
        if sc in self.glob_memo:
            return self.glob_memo[sc]
        if sc in self.glob_busy:   # one glob's path may start at a name another glob brings: what is known so far
            self.cut = -1
            return self.glob_busy[sc]
        stars = [(vis, segs) for vis, segs, alias in sc.uses if alias == '*']
        r, size = [], -1
        while size != sum(len(t) for _, t in r):
            size = sum(len(t) for _, t in r)
            self.glob_busy[sc] = r
            r = [(vis, frozenset(self.path(segs, sc, 't'))) for vis, segs in stars]
        del self.glob_busy[sc]
        self.glob_memo[sc] = r
        return r

    def lexical(self, name, scope, ns):
        sc, doubt = scope, False
        while sc:
            if sc.kind in ('block', 'mod'):
                got, out = self.in_scope(sc, name, ns, scope.mod())
                if got:
                    return got | ({None} if doubt else set())
                doubt |= out and sc.kind == 'block'
                if sc.kind == 'mod':
                    break
            sc = sc.parent
        if ns == 't' and name in self.crates:
            return {self.crates[name]}
        return {EXT} if ns == 't' else set()

    def path(self, segs, scope, ns):
        """What a path names in namespace ns ('t' types and modules, 'v' fns), seen from scope."""
        first, rest, cur = segs[0], segs[1:], None
        if first == '':
            cur = {self.crates[segs[1]]} if segs[1] in self.crates else {EXT}
            rest = segs[2:]
        elif first in ('crate', 'self', 'super'):
            m = scope.mod()
            if first == 'crate':
                while m.parent:
                    m = m.parent
            elif first == 'super':
                m = m.parent.mod() if m.parent else m
            while rest and rest[0] == 'super':
                m, rest = (m.parent.mod() if m.parent else m), rest[1:]
            cur = {m}
        elif first == 'Self':
            cur = {self.self_type(scope)}
        else:
            if not rest:
                return self.lexical(first, scope, ns)
            cur = self.lexical(first, scope, 't')
        for i, x in enumerate(rest):
            last, nxt = i == len(rest) - 1, set()
            for c in cur:
                if c is EXT or c is None:
                    nxt.add(c)
                elif isinstance(c, Scope):
                    g, out = self.in_scope(c, x, ns if last else 't', scope.mod())
                    nxt |= g or ({EXT} if out else set())
                elif isinstance(c, (Type, str)) and last and ns == 'v':
                    nxt |= self.assoc(c, x)
            cur = nxt
        return cur

    def deref(self, t, n=0):
        """t with aliases followed."""
        if isinstance(t, Type) and t.kind == 'type' and n < 8:
            m = re.compile(r'[^=;]*=\s*([^;]*);').match(t.file.s, t.pos)
            k = self.type_key(m.group(1), t.scope) if m else None
            return self.deref(k, n + 1)
        return t

    def type_key(self, text, scope):
        """The Type a written type names; '~T' for a generic parameter; its text for a type of no workspace item; None unknown."""
        tp = type_path(text)
        if not tp:
            return 'text ' + self.squash(text)
        segs, _ = tp
        if segs == ['Self']:
            return self.self_type(scope)
        if len(segs) == 1 and self.bounds(segs[0], scope) is not None:
            return '~' + segs[0]
        r = self.path(segs, scope, 't')
        if len(r) != 1:
            return None
        r = next(iter(r))
        return 'text ' + segs[-1] if r is EXT else self.deref(r)

    def self_type(self, scope):
        sc = scope.outer('impl', 'trait')
        if not sc:
            return None
        return sc.self_type if sc.kind == 'trait' else self.type_key(sc.self_text, sc)

    def bounds(self, name, scope, fn=None):
        """The bound texts of generic parameter `name` in the fn and impl around, or None if there is no such parameter."""
        out, found = [], False
        sc = scope.outer('impl')
        for g in ([fn.generics] if fn else []) + ([sc.generics] if sc else []):
            for part in split_top(g):
                m = re.match(r'(\w+)\s*(?::(.*))?$', part, re.S)
                if m and m.group(1) == name and part != 'const':
                    found = True
                    out += split_top(m.group(2) or '', '+')
        return out if found else None

    def trait_fn(self, t, name, seen=()):
        """name's declaration in trait t or its supertraits."""
        if t in seen or not isinstance(t, Type) or t.kind != 'trait':
            return set()
        got = set(t.body.fns.get(name, []))
        if not got:
            for b in t.supers:
                got |= self.trait_fn(self.type_key(b, t.scope), name, seen + (t,))
        return got

    def assoc(self, t, name):
        """The fns `T::name` can mean for type t."""
        t = self.deref(t)
        if t is None:
            return {None}
        if isinstance(t, Type) and t.kind == 'trait':
            return self.trait_fn(t, name) or {EXT}
        inh, tr = set(), set()
        for sc in self.by_type.get(t, []):
            if sc.trait_text:
                tr |= set(sc.fns.get(name, [])) or self.trait_fn(self.trait_of(sc), name)
            else:
                inh |= set(sc.fns.get(name, []))
        if inh:
            return inh
        for k, scs in self.by_type.items():
            if isinstance(k, str) and k.startswith('~'):
                for sc in scs:
                    tr |= set(sc.fns.get(name, [])) or self.trait_fn(self.trait_of(sc), name)
        return tr or {EXT}

    def trait_of(self, sc):
        return self.type_key(sc.trait_text, sc.parent) if sc.trait_text else None

    def generic(self, name, member, scope, fn):
        """What T::member means for a generic parameter T, or None if `name` is none."""
        b = self.bounds(name, scope, fn)
        if b is None:
            return None
        got = set()
        for x in b:
            got |= self.trait_fn(self.type_key(x.lstrip('?'), scope), member)
        return got or {EXT}

    # ---- calls ----
    def scope_at(self, f, p):
        if not hasattr(f, 'order'):
            f.order = sorted(f.scopes, key=lambda x: (x.start, -x.end))
            f.starts = [x.start for x in f.order]
        sc = f.order[bisect.bisect_right(f.starts, p) - 1]
        while not (sc.file is f and sc.start <= p <= sc.end):
            sc = sc.parent
        return sc

    def fns_at(self, f, p):
        """The fns whose text holds p, innermost first."""
        if not hasattr(f, 'fpos'):
            f.fns.sort(key=lambda x: x.pos)
            f.fpos = [x.pos for x in f.fns]
        out, k = [], bisect.bisect_right(f.fpos, p) - 1
        while k >= 0:
            fn = f.fns[k]
            if p < fn.end:
                out.append(fn)
                if fn.scope.kind != 'block':
                    break
            k -= 1
            if fn.scope.kind != 'block':
                break
        return out

    def calls(self, names, values=False, want=None):
        """A Call for each call of a fn whose last segment is in names; with values, for each mention of one as a value too
        (a fn handed to another, `f(x, dec_adt)`), a local of the name included as an unsure one.
        want(name, the innermost fn around or None), if given, drops the calls it is false of before they are resolved
        (never one by a name `use .. as` gives: what that names is not known yet)."""
        asked, names, size = set(names), set(names), -1
        while size != len(names):   # a call by a name `use .. as` gives is a call too
            size = len(names)
            names |= {new for old, new in self.renames if old in names and new != '_'}
        pat = re.compile(r'\b(?:%s)\b' % '|'.join(sorted(map(re.escape, names), key=len, reverse=True))) if len(names) < 50 else ID
        for f in self.files:
            s = f.s
            for m in re.finditer(r'\bbroadcast\s+use\s+([^;]*);', s):
                yield from self.broadcast(f, m, names)
            for m in pat.finditer(s):
                n, p = m.group(), m.start()
                if n not in names:
                    continue
                e = m.end()
                while s[e:e + 1].isspace():
                    e += 1
                prev = s[max(0, p - 200):p].rstrip()
                if s.startswith('::', e):
                    k = re.compile(r'::\s*<').match(s, e)
                    e = angle(s, k.end() - 1) if k else -1
                    while e > 0 and s[e:e + 1].isspace():
                        e += 1
                via = re.search(r'\bvia$', prev) is not None
                if re.search(r'\bfn$', prev):
                    continue
                value = not via and (e < 0 or s[e:e + 1] != '(')
                if value:
                    if not values or e < 0 or prev.endswith('.') or not self.fns_at(f, p):
                        continue
                if want and n in asked and not want(n, next(iter(self.fns_at(f, p)), None)):
                    continue
                c = self.one(f, n, p, prev)
                c.value = value
                yield c

    def broadcast(self, f, m, names):
        sc = Scope('block', '', self.scope_at(f, m.start()), f, 0, 0)
        self.use_tree(m.group(1), [], '', sc, m.start())
        for _, segs, _ in sc.uses:
            if segs and segs[-1] in names:
                yield self.finish(f, segs[-1], m.start(), self.path(segs, sc.parent, 'v'))

    def one(self, f, n, p, prev):
        s, scope = f.s, self.scope_at(f, p)
        fns = self.fns_at(f, p)
        if prev.endswith('.') and not prev.endswith('..'):
            return self.method(f, n, p, scope, fns)
        if not prev.endswith('::'):
            hits = self.path([n], scope, 'v')
            if fns:
                if fns[-1] not in self.locals:
                    self.locals[fns[-1]] = {x for m in LOCAL.finditer(s, fns[-1].pos, fns[-1].end) for x in re.findall(r'\w+', m.group(1) or m.group(2) or m.group(3) or '')}
                if n in self.locals[fns[-1]]:
                    return self.finish(f, n, p, hits | {None}, 'a local of this name')
            return self.finish(f, n, p, hits)
        segs, q, qual = [n], p, None
        while True:
            q = len(s[:q].rstrip()) if q < 200 else q - len(s[q - 200:q]) + len(s[q - 200:q].rstrip())
            if s[q - 2:q] != '::':
                break
            q -= 2
            q = q - (len(s[max(0, q - 200):q]) - len(s[max(0, q - 200):q].rstrip()))
            if s[q - 1] == '>':
                o = angle_back(s, q - 1)
                if o < 0:
                    return self.finish(f, n, p, {None}, 'cannot read the path')
                r = s[max(0, o - 200):o].rstrip()
                if r.endswith('::') or re.search(r'\w$', r) and not re.search(r'\b(?:return|in|if|else|by|match|let)$', r):
                    q = o - (len(s[max(0, o - 200):o]) - len(r))
                    if r.endswith('::'):
                        q -= 2
                else:
                    qual = s[o + 1:q - 1]
                    break
            k = re.search(r'\w+$', s[max(0, q - 200):q])
            if not k:
                segs.insert(0, '')
                break
            segs.insert(0, k.group())
            q -= len(k.group())
        if qual is not None:
            parts = re.split(r'\bas\b', qual)
            if len(segs) != 1 or len(parts) > 2:
                return self.finish(f, n, p, {None}, 'an associated type')
            t = self.type_key(parts[0], scope)
            if len(parts) == 1:
                return self.finish(f, n, p, self.assoc(t, n))
            tr = self.type_key(parts[1], scope)
            hits = set()
            for sc in self.by_type.get(t, []):
                if sc.trait_text and self.trait_of(sc) is tr:
                    hits |= set(sc.fns.get(n, []))
            return self.finish(f, n, p, hits or self.trait_fn(tr, n))
        if len(segs) == 2:
            for fn in fns or [None]:
                g = self.generic(segs[0], n, scope, fn)
                if g is not None:
                    return self.finish(f, n, p, g, generic=True)
        if len(segs) > 2 and (segs[0] == 'Self' or any(self.bounds(segs[0], scope, fn) is not None for fn in fns)):
            return self.finish(f, n, p, {None}, 'an associated type')
        return self.finish(f, n, p, self.path(segs, scope, 'v'), generic=segs[0] == 'Self' and scope.outer('impl', 'trait') is not None and scope.outer('impl', 'trait').kind == 'trait')

    def method(self, f, n, p, scope, fns):
        cand = set(self.methods.get(n, ()))
        r = self.receiver(f, p, scope, fns)
        if r:
            t, sc, fn = r
            gen = isinstance(t, str) and t.startswith('~') or isinstance(t, Type) and t.kind == 'trait'
            hits = (self.generic(t[1:], n, sc, fn) or {None}) if gen and isinstance(t, str) else self.assoc(t, n)
            hits = {h for h in hits if not isinstance(h, Fn) or h.has_self}
            if any(isinstance(h, Fn) for h in hits):
                return self.finish(f, n, p, hits, generic=gen)
        if GHOST.match(n) and n not in self.outside:   # no std, vstd or vest_lib method has this name
            one = {h.path for h in cand}
            traits = {self.decl(h) for h in cand}
            if len(one) == 1:
                return self.finish(f, n, p, cand)
            if len(traits) == 1 and None not in traits:   # every one is the same trait's fn: its declaration, whichever impl
                return self.finish(f, n, p, traits)
        return self.finish(f, n, p, cand | {None}, 'the receiver\'s type is not written')

    def decl(self, fn):
        """The workspace trait fn that fn implements, or fn itself in a trait, or None."""
        if fn.scope.kind == 'trait':
            return fn
        if fn.scope.kind == 'impl' and fn.scope.trait_text:
            d = self.trait_fn(self.trait_of(fn.scope), fn.name)
            return next(iter(d)) if len(d) == 1 else None
        return None

    @staticmethod
    def binds(v, text):
        """Where text binds v (a let, a closure or quantifier parameter, a match arm, a `for`): the start of a `let`'s
        text, of the name otherwise."""
        out = []
        for m in re.finditer(r'(?<![\w.])%s\b' % v, text):
            a = max(text.rfind(c, 0, m.start()) for c in ';{}') + 1
            pre = text[a:m.start()]
            let = pre.rfind('let ')
            if let >= 0 and '=' not in pre[let:]:
                out.append(a + let)
            elif re.search(r'(?:(?<!\|)\||\bfor)\s*$', pre) or pre.rstrip().endswith(',') and pre.count('|') % 2 == 1:
                out.append(m.start())
            elif re.match(r'[^;{}=]*(?<!=)=>', text[m.end():m.end() + 300]):
                out.append(m.start())
        return out

    def receiver(self, f, p, scope, fns):
        """(type key, scope, fn) of the receiver of the method call whose name is at p, or None."""
        s = f.s
        m = re.search(r'((?:\b[A-Za-z_]\w*(?:\s*@)?\s*\.\s*)+)$', s[max(0, p - 300):p])
        if not m or '@' in m.group(1) or not fns:
            return None
        a = p - len(m.group(1))
        if s[max(0, a - 200):a].rstrip()[-1:] == '.' and s[max(0, a - 200):a].rstrip()[-2:] != '..' or s[max(0, a - 50):a].rstrip().endswith('::'):
            return None
        chain = [x.strip() for x in m.group(1).split('.')][:-1]
        fn = fns[0]
        if chain[0] == 'self':
            sc = scope.outer('impl', 'trait')
            if not sc or not fn.has_self:
                return None
            t, text = self.self_type(scope), sc.self_text if sc.kind == 'impl' else ''
        else:
            text, v = None, chain[0]
            body = s[fns[-1].pos:p]
            decl = r'(?:(?:ghost|tracked|mut|Ghost|Tracked)\b[\s(]*)*'
            binds = self.binds(v, body[fns[-1].sig_end - fns[-1].pos:])
            for x in fn.params:
                k = re.match(r'%s%s\s*\)*\s*:(.*)$' % (decl, v), x, re.S)
                if k:
                    text = k.group(1)
            if binds:
                k = re.compile(r'\blet\s+%s%s\s*\)*\s*:([^=;]*)=' % (decl, v)).match(body, fns[-1].sig_end - fns[-1].pos + binds[-1])
                if len(binds) > 1 or text is not None or not k:
                    return None
                text = k.group(1)
            if text is None:
                return None
            t = self.type_in(text, scope, fn)
        sc = scope
        for x in chain[1:]:
            if not isinstance(t, Type) or t.kind != 'struct':
                return None
            o = re.compile(r'\bstruct\b[^;{(]*\{').match(t.file.s, t.pos)
            if not o:
                return None
            fs = [re.search(r'(?:^|\s)%s\s*:(?!:)(.*)$' % x, y, re.S) for y in split_top(t.file.s[o.end():t.file.match[o.end() - 1]])]
            fs = [y for y in fs if y]
            if len(fs) != 1:
                return None
            ft, tp = type_path(fs[0].group(1)), type_path(text)
            if ft and len(ft[0]) == 1 and ft[0][0] in t.params:   # the field's type is the struct's parameter: the argument written for it
                args = [y for y in tp[1] if not y.startswith("'")] if tp and tp[0] != ['Self'] else []
                if len(args) != len(t.params):
                    return None
                text = args[t.params.index(ft[0][0])]
                t = self.type_in(text, sc, fn)
            else:
                text, sc, t = fs[0].group(1), t.scope, self.type_key(fs[0].group(1), t.scope)
        return (t, sc, fn) if t is not None else None

    def type_in(self, text, scope, fn):
        """type_key of text, with fn's own generic parameters known."""
        tp = type_path(text)
        if tp and len(tp[0]) == 1 and self.bounds(tp[0][0], scope, fn) is not None:
            return '~' + tp[0][0]
        return self.type_key(text, scope)

    def finish(self, f, n, p, hits, why='', generic=False):
        for a, b, name in f.opaque:
            if a <= p <= b:
                hits, why = set(hits) | {None}, 'inside `%s!`' % name
        fns = {h for h in hits if isinstance(h, Fn)}
        sure = len({h.path for h in fns}) == 1 and None not in hits and EXT not in hits
        if not sure and not why:
            why = 'more than one definition fits' if len(fns) > 1 else 'an inner import from outside the workspace may give it' if fns else 'not found'
        return Call(n, f, p, self.fns_at(f, p), fns, sure, '' if sure else why, generic)
