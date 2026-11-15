"""Verus VIR reader (9b4 D4, cat-rfcq-resolve): names resolved by the compiler, not by text.

Usage: python3 -I tools/vir.py --selftest       (over tools/gate-demos/vir/, the committed fixture and its log)

`verus --no-verify --log vir --log-dir DIR` writes DIR/crate.vir: Verus's own VIR of the crate and of every item it
imports, as S-expressions. Every item is a top-level `(@ "SPAN" (Function :name (Fun :path P) ..))` record whose
expressions name what they read by resolved path: `ConstVar (Fun :path q::b::X)` for a bare `X` imported by
`use b::*`, `(CallTarget Fun (CallTargetKind ..) (Fun :path q::helper) ..)` for a call, `q::impl&%0::K` for `T::K`.

load(path) reads one log into a Vir; combine(virs) merges logs (an item's record from its own crate's log wins).
Vir.fns() maps each resolved path to an Item: its span, mode, the paths it calls or names as a fn (callees) and the
constants it reads (consts), from the whole record (requires, ensures, decreases, body). Vir.reach(root, pins) is the
workspace item set a root rests on: the root, every workspace item its fns call, transitively, every constant any of
them reads (and what that constant's own value calls or reads), and the pins with the constants they read (a pin's
callees are not followed: 9b2's `pin` rule). Vir.item_text(path, src_root) is the item's source text: its span's start
to the largest end among the spans inside its record in its own file (a root's item span is its signature line only).

Fails closed (Fail), naming the node or path:
  - a token it cannot read, unbalanced parentheses, a top-level node or record kind it does not know, a `(Fun ..)` node
    not of the form `(Fun :path P)`, or a `(Fun ..)` node in a context it does not classify (a new way for an item to
    name another would otherwise be read as naming nothing);
  - two records for one path in one log, or two logs whose records for one path have different spans;
  - in reach() and item_text(): a path whose first segment is a workspace crate with no item in any log, a path rooted
    outside the workspace and outside EXTERNAL, an item with no span, an item taken from another crate's log without a
    body (that crate's log is needed), a text range that partly overlaps another item's (a span outside the item), and
    a followed fn that calls a trait method on a generic receiver (`CallTargetKind Dynamic`: the impl that runs is the
    caller's type argument's, which no path names);
  - in impl_of() and find(): an `impl&%N` item with no `impl` block around it, an unreadable `impl` header, a display
    path naming no item or more than one.
"""
import importlib.util, os, re, sys

# paths rooted here are outside the workspace item set (Verus's builtins, the std library and pinned registry crates:
# Cargo.lock pins their text). D4 names vstd/builtin/core/std; verus_builtin is builtin's crate name, and alloc and
# vest_lib are the other non-workspace roots in the logs (vest_lib by Cargo.lock, alloc by the toolchain pin).
EXTERNAL = {'vstd', 'builtin', 'verus_builtin', 'core', 'std', 'alloc', 'vest_lib'}
SPAN = re.compile(r'^(.*):(\d+):(\d+): (\d+):(\d+) \(#\d+\)$')
TOK = re.compile(r'\s+|([()])|("(?:[^"\\]|\\.)*")|([^\s()"]+)|(.)', re.S)
TOP = {'group_id', 'trait', 'trait_impl', 'module_id', 'external_fn', 'external_type', 'arch_word_bits'}
RECORDS = {'Function', 'Datatype', 'AssocTypeImpl'}
# `(> HEAD (Fun ..) ..)` expression nodes whose Fun is a call or a fn named as a value; ConstVar is a constant read
EXPR_CALL = {'Fuel', 'ExecFnByName'}
HERE = os.path.dirname(os.path.abspath(__file__))


class Fail(Exception):
    pass


class Str(str):
    """A quoted string token, unquoted."""


class Item:
    def __init__(self, path, span, mode, kind, body, crate):
        self.path, self.span, self.mode, self.kind, self.body, self.crate = path, span, mode, kind, body, crate
        self.callees, self.consts, self.end, self.implements, self.dynamic = set(), set(), None, None, set()

    def __repr__(self):
        return 'Item(%s, %s, %s)' % (self.path, self.span, self.mode)


def parse(text, what):
    """The top-level nodes of text, one at a time (a 92 MB log is not held as one tree)."""
    stack = [[]]
    for m in TOK.finditer(text):
        p, s, a, bad = m.groups()
        if bad is not None:
            raise Fail('%s: cannot read %r at offset %d' % (what, bad, m.start()))
        if p == '(':
            stack.append([])
        elif p == ')':
            if len(stack) == 1: raise Fail('%s: unbalanced `)` at offset %d' % (what, m.start()))
            x = stack.pop()
            if len(stack) == 1: yield x
            else: stack[-1].append(x)
        elif len(stack) == 1 and (s is not None or a is not None):
            raise Fail('%s: a top-level token outside a node at offset %d' % (what, m.start()))
        elif s is not None:
            stack[-1].append(Str(s[1:-1]))
        elif a is not None:
            stack[-1].append(a)
    if len(stack) != 1: raise Fail('%s: unbalanced `(`' % what)


def span_of(s):
    """(file, l1, c1, l2, c2) of a span string (1-based lines, 1-based char columns, end exclusive), or None."""
    m = SPAN.match(s) if isinstance(s, Str) else None
    return (m.group(1),) + tuple(int(m.group(i)) for i in range(2, 6)) if m else None


def is_fun(n):
    return isinstance(n, list) and n[:1] == ['Fun']


def fun_path(n, what):
    if len(n) != 3 or n[1] != ':path' or not isinstance(n[2], str) or isinstance(n[2], Str):
        raise Fail('%s: a (Fun ..) node not of the form (Fun :path P): %s' % (what, show(n)))
    return n[2]


def show(n, k=160):
    def s(x):
        return '(' + ' '.join(s(y) for y in x) + ')' if isinstance(x, list) else ('"%s"' % x if isinstance(x, Str) else x)
    t = s(n)
    return t if len(t) <= k else t[:k] + '..'


def kw(n, key):
    """The value after keyword `key` in node n, or None."""
    for i in range(1, len(n) - 1):
        if n[i] == key: return n[i + 1]
    return None


def refs(rec, what):
    """(callees, consts, dynamic, spans) of one top-level `(@ SPAN (KIND ..))` record: every (Fun ..) node classified by
    its context (dynamic: the trait methods it calls through `CallTargetKind Dynamic`, a generic receiver with no
    resolved impl), every span string inside it. An unclassified context fails."""
    callees, consts, dynamic, spans = set(), set(), set(), []
    stack = [rec]
    while stack:
        n = stack.pop()
        for i, c in enumerate(n):
            if isinstance(c, Str):
                sp = span_of(c)
                if sp: spans.append(sp)
                continue
            if not isinstance(c, list): continue
            if not is_fun(c):
                if c and all(is_fun(x) for x in c) and n[0] == 'Function' and i > 0 and n[i - 1] in (':hidden', ':extra_dependencies'):
                    for x in c: callees.add(fun_path(x, what))  # `hide(f)`, a fn's extra dependencies
                    continue
                stack.append(c)
                continue
            p = fun_path(c, what)
            h, h1, prev = n[0] if n else None, n[1] if len(n) > 1 else None, n[i - 1] if i > 0 else None
            if h == 'Function' and prev == ':name': continue  # the record's own name
            if h == 'FunctionKind' and prev == ':method': continue  # the trait method this impl fn implements
            if h == '>' and h1 == 'ConstVar' and i == 2: consts.add(p)
            elif (h == 'CallTarget' and h1 == 'Fun' and i == 3) or (h == 'CallTargetKind' and prev == ':resolved') or \
                    (h == '>' and h1 in EXPR_CALL and i == 2) or (h == 'Typ' and h1 == 'FnDef' and i == 2) or \
                    (h == 'ImplPath' and h1 == 'FnDefImplPath' and i == 2) or (h == 'Function' and prev == ':decrease_by') or \
                    (h == 'FunctionAttrs' and prev == ':autospec'):
                callees.add(p)
                if h == 'CallTarget' and n[2] == ['CallTargetKind', 'Dynamic']: dynamic.add(p)
            else:
                raise Fail('%s: a (Fun :path %s) node in a context the reader does not classify: %s' % (what, p, show(n)))
    return callees, consts, dynamic, spans


class Vir:
    def __init__(self, workspace):
        self.items, self.workspace, self._src, self._impls, self._bounds = {}, set(workspace), {}, {}, {}

    def fns(self):
        return self.items

    # -- fail-closed access ------------------------------------------------------------------------------------------
    def item(self, path, why=''):
        """The Item of a workspace path; None for a path rooted in EXTERNAL; Fail otherwise (no item, no span, a body
        missing from another crate's record)."""
        c = path.split('::')[0]
        if c in EXTERNAL: return None
        if c not in self.workspace:
            raise Fail('%s%s: rooted in %s, neither a workspace crate nor an external root (%s)' % (why, path, c, ', '.join(sorted(EXTERNAL))))
        it = self.items.get(path)
        if it is None: raise Fail('%s%s: no item in any log' % (why, path))
        if it.span is None: raise Fail('%s%s: the item has no span' % (why, path))
        if it.crate != c and not it.body:
            raise Fail('%s%s: its record comes from the %s log without a body; log crate %s' % (why, path, it.crate, c))
        return it

    def reach(self, root, pins=()):
        """The workspace item paths the root rests on (see the module doc)."""
        out, done, work = set(), set(), [(root, True, '')] + [(p, False, '') for p in pins]
        while work:
            p, follow, why = work.pop()
            it = self.item(p, why)
            if it is None or (why and it.mode == 'Proof'): continue  # a called lemma (a `decreases_by`, a `hide`) proves; no value rests on it
            out.add(p)
            follow = follow or it.kind == 'Const'  # a constant's value is part of it: what it calls and reads
            if (p, follow) in done: continue
            done.add((p, follow))
            if follow and it.dynamic:
                raise Fail('%s%s: calls %s on a generic receiver (CallTargetKind Dynamic, no resolved impl): the impl that runs is '
                           'the caller\'s type argument\'s, which the item set cannot name; refused' % (why, p, ', '.join(sorted(it.dynamic))))
            for q in sorted(it.consts | (it.callees if follow else set())):
                work.append((q, True, '%s -> ' % p))
        return out

    # -- source text -------------------------------------------------------------------------------------------------
    def source(self, f, src_root):
        k = os.path.join(src_root, f)
        if k not in self._src:
            try:
                t = open(k, encoding='utf-8').read()
            except OSError as e:
                raise Fail('cannot read %s: %s' % (k, e))
            starts, o = [0], 0
            for ln in t.split('\n'):
                o += len(ln) + 1
                starts.append(o)
            self._src[k] = (t, starts)
        return self._src[k]

    def bounds(self, src_root):
        """{file: [(start offset, end offset, path)]} of every workspace item with a span."""
        if src_root not in self._bounds:
            out = self._bounds[src_root] = {}
            for p, it in self.items.items():
                if it.span is None or it.end is None or p.split('::')[0] not in self.workspace: continue
                f, l1, c1 = it.span[:3]
                st = self.source(f, src_root)[1]
                out.setdefault(f, []).append((st[l1 - 1] + c1 - 1, st[it.end[0] - 1] + it.end[1] - 1, p))
        return self._bounds[src_root]

    def range(self, path, src_root):
        """(file, start offset, end offset) of an item's text in its source file."""
        it = self.item(path)
        if it is None: raise Fail('%s: not a workspace item' % path)
        f = it.span[0]
        a, b = next((x[0], x[1]) for x in self.bounds(src_root)[f] if x[2] == path)
        for oa, ob, q in self.bounds(src_root)[f]:  # a span outside the item (a same-file macro's) runs its text into others
            if (a < oa < b < ob) or (oa < a < ob < b):
                raise Fail('%s: its text %s:%d-%d partly overlaps %s\'s' % (path, f, it.span[1], it.end[0], q))
        return f, a, b

    def item_text(self, path, src_root):
        f, a, b = self.range(path, src_root)
        return self.source(f, src_root)[0][a:b]

    # -- impl&%N -----------------------------------------------------------------------------------------------------
    def impl_of(self, path, src_root):
        """(file, line, self type) of the `impl` block holding an item whose path has an `impl&%N` segment."""
        it = self.item(path)
        f = it.span[0]
        t, st = self.source(f, src_root)
        if f not in self._impls:
            acc = load_acc()
            s = acc.strip(t)
            blocks = []
            for m in re.finditer(r'(?<![A-Za-z0-9_])impl(?![A-Za-z0-9_])', s):
                j = m.start() - 1
                while j >= 0 and s[j].isspace(): j -= 1
                w = re.search(r'([A-Za-z_][A-Za-z0-9_]*)$', s[:j + 1])
                if not (j < 0 or s[j] in ';{}]' or (w and w.group(1) in ('pub', 'unsafe', 'default'))): continue  # `impl Trait` in a type
                b = s.find('{', m.end())
                if b < 0 or ';' in s[m.end():b]: continue
                e = acc.match_brace(s, b)
                if e < 0: raise Fail('%s: unbalanced `impl` block at line %d' % (f, s.count('\n', 0, m.start()) + 1))
                blocks.append((m.start(), e, s[m.end():b]))
            self._impls[f] = blocks
        a = st[it.span[1] - 1] + it.span[2] - 1
        inner = [x for x in self._impls[f] if x[0] < a < x[1]]
        if not inner: raise Fail('%s: no `impl` block around it in %s' % (path, f))
        lo, _, h = max(inner)
        ty = self_type(h)
        if ty is None: raise Fail('%s: cannot read the `impl` header at %s:%d' % (path, f, t.count('\n', 0, lo) + 1))
        return f, t.count('\n', 0, lo) + 1, ty

    def display(self, path, src_root):
        """The path with each `impl&%N` segment replaced by its impl's self type (`q::T::K` for `q::impl&%0::K`)."""
        if 'impl&%' not in path: return path
        segs = path.split('::')
        return '::'.join(self.impl_of(path, src_root)[2] if re.match(r'^impl&%\d+$', s) else s for s in segs)

    def find(self, name, src_root):
        """The one workspace item path whose display path is name (a text path like `q::T::on_data`)."""
        ns = name.split('::')
        same = lambda ps: len(ps) == len(ns) and all(a == b or re.match(r'^impl&%\d+$', a) for a, b in zip(ps, ns))
        hit = [p for p, it in self.items.items() if same(p.split('::')) and self.display(p, src_root) == name]
        if len(hit) != 1:
            raise Fail('%s names %s' % (name, 'no item in the logs' if not hit else '%d items (%s)' % (len(hit), ', '.join(sorted(hit)))))
        return hit[0]


def self_type(h):
    """The self type's name of an `impl` header (the text between `impl` and `{`): `<..> Tr<..> for T<..> where ..` gives
    T; None when unreadable."""
    h, d = h.strip(), 0
    if h.startswith('<'):
        for i, c in enumerate(h):
            d += (c == '<') - (c == '>')
            if d == 0:
                h = h[i + 1:]
                break
    d, lo, hi = 0, 0, len(h)
    for i, c in enumerate(h):
        d += (c in '<([') - (c in '>)]')
        w = re.match(r'(for|where)(?![A-Za-z0-9_])', h[i:])
        if d == 0 and w and (i == 0 or not (h[i - 1].isalnum() or h[i - 1] == '_')):
            if w.group(1) == 'for': lo = i + 3
            else:
                hi = i
                break
    ids = re.findall(r'[A-Za-z_][A-Za-z0-9_]*', re.sub(r"'[A-Za-z_]+|\bmut\b|\bdyn\b", ' ', re.sub(r'<.*', '', h[lo:hi], flags=re.S)))
    return ids[-1] if ids else None


_acc = None


def load_acc():
    global _acc
    if _acc is None:
        sys.dont_write_bytecode = True
        spec = importlib.util.spec_from_file_location('acceptance', os.path.join(HERE, 'acceptance.py'))
        _acc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_acc)
    return _acc


def from_text(text, crate, workspace, what):
    v = Vir(workspace)
    for r in parse(text, what):
        if not r: raise Fail('%s: an empty top-level node' % what)
        if r[0] in TOP: continue
        if not (r[0] == '@' and len(r) == 3 and isinstance(r[1], Str) and isinstance(r[2], list) and r[2][:1] and r[2][0] in RECORDS):
            raise Fail('%s: a top-level node the reader does not know: %s' % (what, show(r)))
        name = kw(r[2], ':name')
        callees, consts, dynamic, spans = refs(r, '%s: %s' % (what, show(name, 80) if isinstance(name, list) else r[1]))
        if r[2][0] != 'Function': continue  # a datatype or associated type: no item of the set (9b2 hashes no type)
        if not is_fun(name): raise Fail('%s: a Function record without `:name (Fun :path P)` at %s' % (what, r[1]))
        p = fun_path(name, what)
        ik, mode, body = kw(r[2], ':item_kind'), kw(r[2], ':mode'), kw(r[2], ':body')
        if not (isinstance(ik, list) and ik[:1] == ['ItemKind'] and len(ik) == 2) or mode not in ('Spec', 'Proof', 'Exec') or body is None:
            raise Fail('%s: %s: a Function record without :item_kind (ItemKind K), :mode or :body' % (what, p))
        if p in v.items: raise Fail('%s: two records for %s' % (what, p))
        sp = span_of(r[1])
        it = v.items[p] = Item(p, sp, mode, ik[1], body != 'None', crate)
        it.callees, it.consts, it.dynamic = callees, consts, dynamic
        k = kw(r[2], ':kind')
        if isinstance(k, list) and k[:2] in (['FunctionKind', 'TraitMethodImpl'], ['FunctionKind', 'ForeignTraitMethodImpl']):
            it.implements = fun_path(kw(k, ':method'), what)  # the trait method it implements (vstd::view::View::view for `@`)
        if sp:
            it.end = max([(s[3], s[4]) for s in spans if s[0] == sp[0] and (s[1], s[2]) >= (sp[1], sp[2])])
    return v


def load(path, crate=None, workspace=None, root=None):
    """One crate.vir. crate (default: the log's directory name) is the crate the log was made for; workspace (default:
    the package names of root's crates/*/Cargo.toml) is the set of crates whose items form the item set."""
    crate = crate or os.path.basename(os.path.dirname(os.path.abspath(path)))
    if workspace is None: workspace = workspace_crates(root or os.path.join(HERE, '..'))
    try:
        text = open(path, encoding='utf-8').read()
    except OSError as e:
        raise Fail('cannot read %s: %s' % (path, e))
    return from_text(text, crate, workspace, path)


def combine(virs):
    """One Vir over several logs: a path's record from its own crate's log wins, else one with a body; every record of a
    path must have the same span."""
    out = Vir(set().union(*(v.workspace for v in virs)))
    for v in virs:
        for p, it in v.items.items():
            o = out.items.get(p)
            if o is not None and o.span != it.span:
                raise Fail('%s: the %s and %s logs give different spans (%s, %s)' % (p, o.crate, it.crate, o.span, it.span))
            own = p.split('::')[0]
            if o is None or (it.crate == own and o.crate != own) or (o.crate != own and it.body and not o.body):
                out.items[p] = it
    return out


def workspace_crates(root):
    out = set()
    d = os.path.join(root, 'crates')
    for c in sorted(os.listdir(d)):
        try:
            m = re.search(r'^name\s*=\s*"([^"]+)"', open(os.path.join(d, c, 'Cargo.toml'), encoding='utf-8').read(), re.M)
        except OSError:
            continue
        if m: out.add(m.group(1).replace('-', '_'))
    if not out: raise Fail('no crates/*/Cargo.toml under %s' % root)
    return out


def selftest():
    fx = os.path.join(HERE, 'gate-demos', 'vir')
    log = os.path.join(fx, 'log', 'crate.vir')
    text = open(log, encoding='utf-8').read()
    ok = []

    def check(what, cond):
        if not cond: raise Fail('selftest: %s' % what)
        ok.append(what)

    def fails(what, fn, needle):
        try:
            fn()
        except Fail as e:
            check('%s fails closed (%s)' % (what, e), needle in str(e))
            return
        raise Fail('selftest: %s did not fail' % what)

    v = from_text(text, 'v', {'v'}, log)
    root = v.fns()['v::root_allowed_err']
    check('a glob-imported X resolves to v::b::X', 'v::b::X' in root.consts and 'v::a::X' not in root.consts)
    check('a::X read in the callee v::helper resolves to v::a::X', 'v::helper' in root.callees and v.fns()['v::helper'].consts == {'v::a::X'})
    check('T::K resolves to v::impl&%0::K', 'v::impl&%0::K' in root.consts)
    check('v::impl&%0::K is reported with its impl\'s span and self type', v.impl_of('v::impl&%0::K', fx) == ('v.rs', 7, 'T')
          and v.display('v::impl&%0::K', fx) == 'v::T::K' and v.find('v::T::K', fx) == 'v::impl&%0::K')
    check('the implicit `@` call is vstd\'s View::view, outside the workspace', 'vstd::view::View::view' in root.callees)
    check('a::ARR\'s text includes its value', v.item_text('v::a::ARR', fx) == 'pub const ARR: [u8; 2] = *b"h3"')
    rt = v.item_text('v::root_allowed_err', fx)
    check('the root\'s text runs past its signature-line span to its body\'s end', rt.startswith('pub open spec fn root_allowed_err(') and rt.endswith('||| s == a::ARR@\n}'))
    got = v.reach('v::root_allowed_err')
    check('reach: the root, its callee, the four constants', got == {'v::root_allowed_err', 'v::helper', 'v::b::X', 'v::a::X', 'v::impl&%0::K', 'v::a::ARR'})
    check('a pin joins without its callees', v.reach('v::helper', ['v::root_allowed_err']) == {'v::helper', 'v::a::X', 'v::root_allowed_err', 'v::b::X', 'v::impl&%0::K', 'v::a::ARR'})
    check('`@` on a workspace type reaches its View impl (an implicit call, no name in the text), reported as v::S::view',
          v.reach('v::view_allowed_err') == {'v::view_allowed_err', 'v::impl&%1::view', 'v::a::X'}
          and v.fns()['v::impl&%1::view'].implements == 'vstd::view::View::view' and v.display('v::impl&%1::view', fx) == 'v::S::view')
    check('a method call resolves by its receiver\'s type: W::conn_spec\'s `self.u.conn_spec()` is U\'s (9b2 resolves it by name)',
          v.reach('v::method_allowed_err') == {'v::method_allowed_err', 'v::impl&%3::conn_spec', 'v::impl&%2::conn_spec', 'v::a::X'}
          and v.display('v::impl&%3::conn_spec', fx) == 'v::W::conn_spec' and v.display('v::impl&%2::conn_spec', fx) == 'v::U::conn_spec'
          and v.fns()['v::impl&%3::conn_spec'].callees == {'v::impl&%2::conn_spec'})
    # D4's fail-closed cases, on edited copies of the committed log
    rec = re.search(r'\n\(@ "[^"]*" \(Function\n  :name \(Fun :path v::a::X\).*?\n\n', text, re.S)
    check('the fixture holds v::a::X\'s record', rec is not None)
    gone = from_text(text[:rec.start()] + '\n' + text[rec.end():], 'v', {'v'}, 'no-X')
    fails('a path with no item in any log (v::a::X\'s record removed)', lambda: gone.reach('v::root_allowed_err'), 'v::a::X: no item in any log')
    nospan = from_text(text.replace('(@ "v.rs:8:1: 8:40 (#0)" (Function', '(@ "no-location (#0)" (Function'), 'v', {'v'}, 'no-span')
    fails('an item with no span (v::helper\'s span blanked)', lambda: nospan.reach('v::root_allowed_err'), 'v::helper: the item has no span')
    fails('a constant read by an unknown node kind', lambda: from_text(text.replace('(> ConstVar (Fun :path v::b::X)', '(> StaticVar (Fun :path v::b::X)'), 'v', {'v'}, 'unknown'),
          'in a context the reader does not classify')
    fails('an unknown top-level node', lambda: from_text(text + '\n(new_kind x)\n', 'v', {'v'}, 'top'), 'a top-level node the reader does not know')
    fails('unbalanced parentheses', lambda: from_text(text + '(', 'v', {'v'}, 'paren'), 'unbalanced')
    fails('a malformed Fun node', lambda: from_text(text.replace('(Fun :path v::helper)', '(Fun :path v::helper extra)', 1), 'v', {'v'}, 'fun'), 'not of the form')
    fails('a path outside the workspace and the external roots', lambda: from_text(text, 'v', {'w'}, 'ws').reach('v::root_allowed_err'), 'neither a workspace crate')
    foreign = from_text(text.replace(':path v::helper) :proxy None', ':path v::helper) :proxy None', 1), 'w', {'v'}, 'foreign')
    foreign.items['v::helper'].body = False
    fails('an item from another crate\'s log without a body', lambda: foreign.reach('v::root_allowed_err'), 'v::helper: its record comes from the w log without a body')
    over = from_text(text.replace('"v.rs:8:41: 8:53 (#0)"', '"v.rs:8:41: 9:20 (#0)"', 1), 'v', {'v'}, 'overlap')
    fails('a span running an item\'s text into the next item', lambda: over.item_text('v::helper', fx), 'partly overlaps v::root_allowed_err')
    fails('a trait call on a generic receiver (`q@` in gen_view, no resolved impl)', lambda: v.reach('v::generic_allowed_err'),
          'v::generic_allowed_err -> v::gen_view: calls vstd::view::View::view on a generic receiver')
    fails('two logs with different spans for one path', lambda: combine([v, nospan]), 'give different spans')
    for w in ok: print('vir selftest: ok: %s' % w)
    print('vir selftest: ok (%d checks)' % len(ok))


if __name__ == '__main__':
    if sys.argv[1:] != ['--selftest']:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        sys.exit(2)
    try:
        selftest()
    except Fail as e:
        print('vir: %s' % e, file=sys.stderr)
        sys.exit(1)
