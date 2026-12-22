"""RFC-quantity gate (Phase 9r2 R4, class C8). Run via scripts/rfc-quantity.sh.

Usage: python3 -I tools/rfc_quantity.py [--root DIR] [--allow FILE] [--open FILE] [--old-open FILE]
       [--allow-digest HEX] (the demos' fixture digest; the real tree uses ALLOW_DIGEST)
       rfc_quantity.py --check-vstd DIR (VSTD_METHODS is exactly what the vstd source tree DIR defines)
       [--print-digest ROOT|allowlist] (print a root's digest or the allowlist's, run deliberately after a re-review)

C8: an allowed_*err predicate written over the code's own bookkeeping (a read-offset window, a
`seen` mask, a running `high`) instead of the RFC's quantities, so the proof checks the code
against itself. This gate reads the body of every `allowed_*err`, `allowed_*err_from` and
`*_allowed_err` spec fn (the ROOTs; tools/acceptance.py's scanner and name pattern) and of every
spec fn it calls, transitively (one level is not enough: recv_allowed_err -> flow_trigger ->
credit_before), and reports every read of something that is not vouched for as an RFC quantity:
  - a struct field (`s.high`, `s.final_size->0`, `b@.foo`), on any receiver; a struct update `..s`;
  - a method that is not a vstd Seq/Set/Map/Multiset method (`s.reassembly()`, `x.rfc()`, `y.code_spec()`); one named
    like a vstd method counts as vstd's only when the receiver's type (tools/rfcq_types.py) rules out every spec
    method of ours by that name;
  - `self`, a macro call, or a call of a fn that is not a spec fn in a scanned verus! block (vstd's
    `Seq::`/`Set::`/`Map::`/`Multiset::` constructors excepted);
  - a name (a parameter or a pattern-bound local) used other than as a whole argument of a call that
    is followed or allowed: `seen & tp_bit(id)` reads `seen`; `rfc_tp_apply(id, v, true, t, seen)`
    passes it on (the callee's own reads are what count).
A read is vouched for by one of:
  - `// rfc-quantity: READ: <why READ is the RFC's quantity, citing RFC N §x>` on its source line; it
    vouches only for the read it names (another read on the line is still reported);
  - a `name` line of the allowlist (ROOT, FN, READ: READ, a name or a field read in FN under ROOT, is
    the RFC quantity the reason says), or a `call` line (ROOT, CALLER, CALLEE: CALLEE is an RFC spec fn,
    not followed from CALLER under ROOT); every reason cites `RFC N §x`. There is no prefix rule:
    rfc_* fns in this tree include models of the code (rfc_recv, rfc_tp_apply) that return bookkeeping;
  - a line of the open ratchet (ROOT, FN, READ, COUNT, OWNER, REASON): a known violation that is
    not an RFC quantity and cannot be fixed by this phase. It only shrinks: a line absent from
    --old-open (the file at the merge-base with main), or with a larger count, fails.
Every vouch is keyed by its ROOT, and the ROOT's `root` line pins a sha256 of the source text of the
ROOT, of every fn its walk reaches or calls unfollowed and every fn those call, transitively, in every crate, of
the fns its `pin` lines name and what the spec and proof ones among them call (text a
reason relies on outside the walk: what the model pushes, an invariant, a wf tie), and of every
`const`/`static` item that text names, read from the crates' src/ only (an inline `mod` is its own module, a
#[cfg(test)] one is skipped), each item whole (to its first `;` outside brackets); a bare name resolves from the module
of the text that names it: its own item, else what its `use` lines import (explicit, then glob, `pub use` followed),
else its crate's (never an associated constant); `a::b::NAME` resolves through the path, and `T::NAME`/`Self::NAME` to
the type's associated item, to exactly one item; more than one candidate, a path to no item, or `<T as Tr>::NAME` fails
closed, and a generic parameter `<const N: ..>` is no item (RCA 2026-11-13-gate-scan-scope); each fn's text
starts after the item before it, so its attributes
and doc comment are in, and comments and annotations are included. A `use .. as` rename of a name
that text uses, in a file holding any of it, is refused (the gate reads names, not what they stand
for). The
vouches' reasons are claims about that text (what a caller passes, how a call's result is used, what
an annotation says), so any edit to it fails ("re-review the vouches for ROOT") until a reviewer
re-reads them and updates the digest with --print-digest; the gate never prints a new digest itself.
What a hashed fn calls is found by the receiver's type (carryovers r9a2-resolver, sc-rfcq-resolve): `x.m()` hashes the
`m` of x's type, whatever the caller's crate; `x@` hashes View::view of x's type; `deep_view` (THROUGH) on an
Option, Vec, tuple, .. hashes the impls of every type of ours in it, which vstd's generic impl runs. A type the text does
not decide narrows nothing: every method of that name is hashed. A method that is neither ours nor known to be
vstd's, and a spec method of ours that only an operator would name (`spec_index`, `spec_add`), are refused.
Not seen: a workspace impl that a free generic fn of vstd's runs, a call a macro of ours makes, and what a
`decreases`, `recommends` or `via` clause calls (termination, not meaning; the clause's own text is hashed).
Fails closed: no predicate, a predicate without a `root` line or whose digest differs, a stale root
line, a predicate or callee whose body cannot be found, an ambiguous callee name, a missing or
malformed list file, an empty, uncited or read-less annotation, an uncited reason, an allowlist line
or annotation that vouches for nothing (stale), an open line that matches no read (stale) or whose
count is not the current count, or an allowlist whose digest is not ALLOW_DIGEST (the allowlist is a
ratchet: any change to it, growth or a swap, needs this constant changed in the same diff).

Limits (a token scan of comment- and string-stripped text, not a Rust parser): pattern bindings are
found in match arms (back from `=>` to the arm start), `let`/`if let` patterns, closure and
quantifier binders and `matches` patterns; a token it cannot place is a read (fails closed). Only
predicate bodies and the spec fns they call are read: what an exec fn's ensures pass as the
predicate's arguments (`recv_allowed_err(old(self).rfc(), ..)`) is the refinement proof's business.
The scan is the first filter; the root digest is what makes a reviewer re-check the vouches' claims
about the text (a `name` line's claim about what every caller passes, a `call` line's claim about
how its result is used) whenever that text changes. The gate does not check meaning: that a vouch is
true is the reviewer's, and the semantic catches are the proofs, rule 1c's non-vacuity lemmas and
rule 1d's registered re-anchoring mutants (tools/mutants.tsv).
"""
import functools, hashlib, importlib.util, os, re, sys

# sha256 of the allowlist's non-comment lines, sorted and joined by newlines: any change to the vouched-for set (a
# new line, a swap, an edited reason) needs this constant changed in the same diff, so it is reviewed
ALLOW_DIGEST = 'dbd9208770dfbea1e0d70094eb75ca3f2953840e4663b620f6099a5808eb72bf'
VSTD_TYPES = {'Seq', 'Set', 'Map', 'Multiset'}
# every spec method of vstd's Seq, Set, ISet, Map, IMap and Multiset impls (operators' `spec_*` fns excepted), extracted
# from the vstd that Cargo.lock pins; --check-vstd DIR (scripts/gate-demos.sh) fails when the two differ, either way
VSTD_METHODS = set('''
add agrees all any as_ref choose complement congruent contains contains_key contains_pair contains_value count
difference difference_with disjoint dom drop_first drop_last exactly_one filter filter_alt filter_index
filter_index_domain filter_index_range filter_keys filter_map find_unique_maximal find_unique_minimal finite first
first_index_helper flat_map flatten flatten_alt fold fold_left fold_left_alt fold_right fold_right_alt get
has_greatest has_least has_maximum has_minimum index index_of index_of_first index_of_last index_opt injective_on
insert intersect intersection_with invert is_disjoint_from is_empty is_equal_on_key is_full is_injective is_monotonic
is_monotonic_from is_prefix_of is_singleton is_suffix_of kv_pairs last last_index_helper len map map_by map_entries
map_flatten_by map_values max max_via min min_via mk_map no_duplicates prefixed_entries push remove remove_duplicates
remove_keys remove_value restrict reverse skip sort sort_by sub submap_of subrange subset_of take to_imap to_iset
to_multiset to_seq to_set to_sorted_seq union union_prefer_right unref unzip update update_at_index
update_subrange_with values zip_truncate zip_with
'''.split())
# spec methods of vstd's traits that its own impls for Option, Vec, tuples, .. run on the elements: a call on such a
# type runs the element type's impl, which no text names
THROUGH = {'view', 'deep_view', 'eq_spec', 'cmp_spec', 'partial_cmp_spec'}
# vstd spec fns that an operator runs without naming them (`a + b`, `a[i]`, `a <= b`): refused on a type of ours
OPERATORS = re.compile(r'^spec_(?:index\w*|add|sub|mul|neg|euclidean\w*|bit\w+|sh[lr]|l[te]|g[te]|has)$')
KEYWORDS = {'if', 'else', 'match', 'let', 'true', 'false', 'as', 'is', 'has', 'matches', 'forall', 'exists',
            'choose', 'in', 'mut', 'ref', 'return', 'int', 'nat', 'bool', 'char', 'str', 'u8', 'u16', 'u32',
            'u64', 'u128', 'usize', 'i8', 'i16', 'i32', 'i64', 'i128', 'isize', '_', 'crate', 'super'}
CITE = re.compile(r'RFC \d+ §\d+(?:\.\d+)*')
ANNOT = re.compile(r'//\s*rfc-quantity:(.*)$')
IDENT = re.compile(r'(?<![A-Za-z0-9_])[A-Za-z_][A-Za-z0-9_]*')
# path roots outside the crates: a `a::b::NAME` path starting here names no constant item of ours
# spec methods hashed text may call on std's types (Option), whose bodies are vstd's
EXT_METHODS = {'unwrap'}
EXTERNAL = {'vstd', 'std', 'core', 'alloc', 'builtin', 'verus_builtin', 'vest_lib', 'u8', 'u16', 'u32', 'u64', 'u128', 'usize',
            'i8', 'i16', 'i32', 'i64', 'i128', 'isize', 'f32', 'f64', 'bool', 'char', 'str', 'nat', 'int'}
# a `const`/`static` (Verus: `spec const`) item's head; a match after `<` or `,` is a generic parameter, skipped in items()
TEST_CFG = re.compile(r'#\s*\[\s*cfg\s*\(\s*(?:test\s*\)|all\s*\((?:[^()]|\([^()]*\))*(?<![A-Za-z0-9_])test(?![A-Za-z0-9_]))')
ITEM = re.compile(r'(?<![A-Za-z0-9_])((?:pub(?:\s*\([^)]*\))?\s+)?)((?:spec\s+|exec\s+|proof\s+)?)(?:const|static)\s+(?:mut\s+)?([A-Z][A-Z0-9_]*)\s*:')


def load(name):
    sys.dont_write_bytecode = True  # no tools/__pycache__ in the caller's tree
    spec = importlib.util.spec_from_file_location(name, os.path.join(os.path.dirname(os.path.abspath(__file__)), name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load_acc():
    acc = load('acceptance')
    acc.strip = functools.lru_cache(maxsize=None)(acc.strip)  # scan() and src() strip each file; the text is the key
    return acc


class Fail(Exception):
    pass


def back(b, i):
    """Index of the last non-space char before i, or -1."""
    i -= 1
    while i >= 0 and b[i].isspace(): i -= 1
    return i


def fwd(b, i):
    while i < len(b) and b[i].isspace(): i += 1
    return i


def pattern_spans(acc, b):
    """(start, end) spans of b that bind names: match arm patterns, let patterns, binders, matches patterns."""
    out = []
    for m in re.finditer(r'(?<![=<])=>', b):
        j, d = m.start() - 1, 0
        while j >= 0:
            c = b[j]
            if c in ')]': d += 1
            elif c in '([':
                if d == 0: break
                d -= 1
            elif c in ',{};' and d == 0: break
            j -= 1
        a, e = j + 1, m.start()
        g = re.search(r'(?<![A-Za-z0-9_])if(?![A-Za-z0-9_])', b[a:e])  # a guard is read, not bound
        out.append((a, a + g.start() if g else e))
    for m in re.finditer(r'(?<![A-Za-z0-9_])let(?![A-Za-z0-9_])', b):
        j, d = m.end(), 0
        while j < len(b):
            c = b[j]
            if c in '([{': d += 1
            elif c in ')]}': d -= 1
            elif c == '=' and d == 0 and b[j + 1:j + 2] not in ('=', '>') and b[j - 1] not in '=!<>': break
            j += 1
        out.append((m.end(), j))
    for m in re.finditer(r'\|([^|]*)\|', b):
        pre = b[:m.start()].rstrip()
        if re.search(r'(?<![A-Za-z0-9_])(forall|exists|choose)$', pre) or pre.endswith(('(', ',')):
            out.append((m.start(1), m.end(1)))
    for m in re.finditer(r'(?<![A-Za-z0-9_])matches\s+[A-Za-z_][A-Za-z0-9_:]*\s*', b):
        e = m.end()
        if b[e:e + 1] in '({':
            e = (acc.match_paren(b, e) if b[e] == '(' else acc.match_brace(b, e))
            if e < 0: raise Fail('unbalanced `matches` pattern')
        out.append((m.start(), e))
    return out


def chain(b, j):
    """The accessors after index j: [(kind, start, end, name)] with kind field/method/index/num/view, up to the first
    that is not one; end is past the accessor (past a method's argument list)."""
    res = []
    while True:
        k = fwd(b, j)
        if b.startswith('..', k): break
        if b.startswith('@', k):  # a view: the accessors after it are still read
            res.append(('view', k, k + 1, '')); j = k + 1; continue
        if b.startswith('.', k) or b.startswith('->', k):
            a = k + (1 if b[k] == '.' else 2)
            a = fwd(b, a)
            m = re.match(r'[A-Za-z0-9_]+', b[a:])
            if not m: break
            nm, e = m.group(0), a + m.end()
            p = fwd(b, e)
            if b[p:p + 1] == '(' and not nm[0].isdigit():
                q = acc_.match_paren(b, p)
                if q < 0: raise Fail('unbalanced method call')
                res.append(('method', k, q, nm)); j = q
            elif nm[0].isdigit() or (b[k] == '-' and re.match(r'^[A-Z][A-Za-z0-9]*_\d+$', nm)):
                res.append(('num', k, e, nm)); j = e
            else:
                res.append(('field', k, e, nm)); j = e
        elif b.startswith('[', k):
            q = acc_.match_paren(b, k)
            if q < 0: raise Fail('unbalanced index')
            res.append(('index', k, q, '')); j = q
        else:
            break
    return res


def enclosing_call(b, i):
    """For an argument starting at i, the callee token (start, end) of the call paren around it, or None."""
    d, j = 0, i - 1
    while j >= 0:
        c = b[j]
        if c in ')]}': d += 1
        elif c in '([{':
            if d == 0: break
            d -= 1
        j -= 1
    if j < 0 or b[j] != '(': return None
    k = back(b, j)
    m = re.search(r'[A-Za-z_][A-Za-z0-9_]*$', b[:k + 1])
    if not m: return None
    return (m.start(), m.end())


class Gate:
    def __init__(self, acc, root):
        self.acc, self.root = acc, root
        try:
            _, _, _, _, _, sites, apos = acc.scan(root)
        except (ValueError, OSError) as e:
            raise Fail('cannot scan crates/: %s' % e)
        self.sites = [x for x in sites if not x[4]]  # spec and proof fns
        self.allsites = sites  # exec fns too, for `pin` lines
        self.apos = apos
        self.text, self.raw, self.rawstr = {}, {}, {}
        self.cache = {}
        # the verus! fns of the crates acceptance.scan() leaves out (crypto, the analysers): no root is there, but a
        # hashed text may call one, so the digest reads them (the walk still reports such a call as a read)
        have, self.extra = {x[0] for x in sites}, []
        for crate, rel, f in acc.rs_files(root):
            if f in have: continue
            st = self.src(f)
            for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', st):
                e = acc.match_brace(st, m.end() - 1)
                if e < 0: raise Fail('%s: unbalanced verus! block' % os.path.relpath(f, root))
                try:
                    path = '::'.join([crate] + [p for p in rel[:-3].split(os.sep)[1:] if p not in ('lib', 'mod', 'main')])
                    self.extra += [(f, k, p, cl, ex) for p, _, cl, ex, k in acc.fns(st, m.end(), e - 1, path)]
                except ValueError as ex:
                    raise Fail(str(ex))
        self.unscanned = {x[0] for x in self.extra}
        self.items()  # indexes the impl and trait blocks block_at() reads
        self.byname = {}  # name -> every spec and proof fn of that name, free or method, in every crate
        for x in self.sites + [y for y in self.extra if not y[4]]:
            self.byname.setdefault(x[2].split('::')[-1], []).append(x)
            if self.is_method(x) and OPERATORS.match(x[2].split('::')[-1]):
                raise Fail('%s: an operator runs this spec method without naming it, so the gate cannot see its calls; refused' % x[2])
        self.types_mod = load('rfcq_types')
        self.types = self.types_mod.Types(self, lambda b: pattern_spans(acc, b), chain)
        self.calls_memo, self.uses_memo = {}, {}

    def is_method(self, x):
        return self.block_at(x[0], x[1]) is not None or any(p[:1].isupper() for p in x[2].split('::')[1:-1])

    def methods(self, ty, nm):
        """Every spec or proof method of ours a call of nm on a receiver of type ty (rfcq_types.py; None: unknown) can run,
        whatever crate the caller is in. The type only narrows: an unknown receiver gets every method of the name, a type
        of ours without an impl we can see (a Deref, a macro) too, and a trait's default body or a blanket impl is always in."""
        every = [x for x in self.byname.get(nm, []) if self.is_method(x)]
        if ty is None or not every: return every
        impl = [(x, self.types.block(x)[1]) for x in every]
        want = {ty[0]}
        if ty[0] not in self.types.ours and nm in THROUGH and (nm != 'view' or ty[0] == '()'):
            want = self.types_in(ty)
            if None in want: return every
        own = [x for x, t in impl if t is not None and t[0] in want]
        if not own and want & self.types.ours: return every
        return own + [x for x, t in impl if t is None and self.src(x[0])[self.end(x)] != ';']

    @staticmethod
    def types_in(ty):
        out, work = set(), [ty]
        while work:
            t = work.pop()
            out.add(t and t[0])
            work += t[1] if t else []
        return out

    def is_vstd(self, ty, nm):
        """Whether a call of nm on a receiver of type ty can only be vstd's Seq/Set/Map/Multiset method."""
        return nm in VSTD_METHODS and not self.methods(ty, nm)

    def free(self, site, nm, qual, broken=False):
        """The spec or proof fns of ours a call `qual::nm(..)` from site can name; broken: a path this scan cannot read to
        its start (`<T as Tr>::nm`)."""
        named = self.byname.get(nm, [])
        if broken: return named
        if qual and (qual[-1] == 'Self' or qual[-1][:1].isupper()):  # `T::m`, `Self::m`, `Tr::m`
            gen, me = self.types.scope(site)
            ty = me if qual[-1] == 'Self' else self.types.parse(qual[-1], gen)
            return self.methods(ty, nm) if qual[-1] not in VSTD_TYPES else []
        c = self.resolve(site, nm, qual, every=True)
        if c: return c
        out = [x for x in self.extra if not x[4] and x[2].split('::')[-1] == nm and not self.is_method(x)]
        return [] if qual and qual[0] in EXTERNAL else out

    def src(self, f):
        if f not in self.text:
            r = open(f, encoding='utf-8').read()
            self.raw[f], self.text[f], self.rawstr[f] = r.split('\n'), self.acc.strip(r), r
        return self.text[f]

    def line(self, f, off):
        return self.src(f).count('\n', 0, off) + 1

    def site_of_pred(self, f, off, name):
        hit = [x for x in self.sites if x[0] == f and off <= x[1] < off + 200 and x[2].split('::')[-1] == name]
        if len(hit) != 1: raise Fail('%s: spec fn %s is not in a scanned verus! block' % (os.path.relpath(f, self.root), name))
        return hit[0]

    def resolve(self, caller, name, qual, every=False):
        """The spec fn site a call of `qual::name` in caller names, None if no scanned fn has that name; raise when
        more than one could be meant. A path keeps the fns whose module path ends with it (`crate` is the caller's
        crate; `self`/`super` are dropped, which only widens the match); an unqualified name is the caller's own
        module's fn (it shadows a glob import), else the one fn of that name in all scanned crates. `every`: the list of
        all that could be meant, for the digest."""
        cand = [x for x in self.byname.get(name, []) if x[0] not in self.unscanned]
        q = [caller[2].split('::')[0] if x == 'crate' else x for x in qual if x not in ('self', 'super')]
        if q:
            cand = [x for x in cand if x[2].split('::')[:-1][-len(q):] == q]
        else:  # a bare call never names a method
            cand = [x for x in cand if not self.is_method(x)]
            cand = [x for x in cand if x[0] == caller[0]] or cand
        if every: return cand
        paths = sorted({x[2] for x in cand})
        if len(paths) > 1: raise Fail('%s calls %s, which names %d spec fns (%s): ambiguous' % (caller[2], '::'.join(qual + [name]), len(paths), ', '.join(paths)))
        if not cand: return None
        if len({(x[0], x[1]) for x in cand}) > 1: raise Fail('%s: two fns with one path' % paths[0])
        return cand[0]

    def body(self, site):
        f, k, path = site[0], site[1], site[2]
        s = self.src(f)
        m = re.match(r'fn\s+\w+', s[k:])
        try:
            _, _, e, bodyless = self.acc.sig_end(s, k, k + m.end(), len(s), path, path.split('::')[-1])
        except ValueError as ex:
            raise Fail(str(ex))
        if bodyless: raise Fail('%s has no body' % path)
        z = self.acc.match_brace(s, e)
        if z < 0: raise Fail('%s: unbalanced body' % path)
        return e + 1, z - 1

    def end(self, site):
        """The offset of the last char of a fn: its body's `}`, or the `;` of a bodyless one (a trait's, an uninterp fn)."""
        s = self.src(site[0])
        try:
            _, _, e, bodyless = self.acc.sig_end(s, site[1], site[1] + re.match(r'fn\s+\w+', s[site[1]:]).end(), len(s), site[2], site[2])
        except ValueError as ex:
            raise Fail(str(ex))
        return e if bodyless else self.body(site)[1]

    def fn_text(self, site):
        """The raw source of a fn from the end of the item before it (so its doc comment and attributes are in) to its
        body's end, comments and annotations included."""
        s, st = self.rawstr[site[0]], self.text[site[0]]
        hi = self.end(site)
        b = max(st.rfind(';', 0, site[1]), st.rfind('}', 0, site[1]), st.rfind('{', 0, site[1]))
        return s[b + 1:hi + 1]

    def callees_any(self, site):
        """Every spec or proof fn of ours the body of site can run: free calls (free()), and by the receiver's type
        (methods()) method calls, `@` (View::view) and what vstd's generic impls run on the elements (THROUGH). Raise
        when a free name could mean more than one fn, or a method is neither ours nor known to be vstd's or std's."""
        if site[:2] in self.calls_memo: return self.calls_memo[site[:2]]
        s, out = self.src(site[0]), []
        if s[self.end(site)] != ';':
            lo, hi = self.body(site)
            b, at = s[lo:hi], self.types.of(site)
            for m in re.finditer('@', b): out += self.methods(at.get(m.start()), 'view')
            for m in IDENT.finditer(b):
                nm, i, e = m.group(0), m.start(), m.end()
                p = fwd(b, e)
                if b[p:p + 2] == '::' and b[fwd(b, p + 2):fwd(b, p + 2) + 1] == '<':  # a turbofish
                    p = fwd(b, self.types_mod.angle(b, fwd(b, p + 2)))
                if b[p:p + 1] != '(' or nm in KEYWORDS or nm == 'self': continue
                pb = back(b, i)
                if pb >= 0 and b[pb - 1:pb + 1] != '..' and (b[pb] == '.' or b[pb - 1:pb + 1] == '->'):  # `..f()` is a free call
                    c = self.methods(at.get(pb if b[pb] == '.' else pb - 1), nm)
                    if not c and nm not in VSTD_METHODS | THROUGH | EXT_METHODS:
                        raise Fail('%s calls the method %s, which is no spec fn of ours the gate can find and no known vstd method; '
                                   'refused' % (site[2], nm))
                    out += c
                    continue
                qual, broken = self.path_before(b, i)
                out += self.free(site, nm, qual, broken)
        self.calls_memo[site[:2]] = out
        return out

    @staticmethod
    def path_before(b, i):
        """(path segments before the name at i, whether the path could not be read to its start)."""
        qual, j = [], i
        while True:
            k = back(b, j)
            if k < 1 or b[k - 1:k + 1] != '::': return qual, False
            mm = re.search(r'([A-Za-z_][A-Za-z0-9_]*)\s*(?:::\s*)?(<[^<>]*>)?\s*$', b[:k - 1])
            if not mm: return qual, True
            qual.insert(0, mm.group(1)); j = mm.start()

    def items(self):
        """Index the crates' src/ (acceptance.rs_files) by module: {(crate, module path): [(NAME, visibility, key, raw
        text)]} of every `const`/`static` ITEM (a generic parameter `<const N: usize>` is not one), each ended at its first
        `;` outside brackets (`[u8; 2]` is inside). An inline `mod NAME {` is its own module; a test module (`#[cfg(test)]`
        or `#[cfg(all(test, ..))]` on `mod NAME {` or on `mod NAME;`, which takes the file and everything under it) is not
        indexed (test code, like tests/). A const in an `impl` or `trait` block is an associated item, kept apart in
        self._assoc {(crate, type or trait name): [(NAME, visibility, key, raw text, trait or None)]}: a bare name never
        resolves to one."""
        if not hasattr(self, '_items'):
            self._items, self._fmod, self._mod, self._inline, self._crates = {}, {}, {}, {}, set()
            self._assoc, self._blocks, self._types, tests = {}, {}, set(), set()
            files = list(self.acc.rs_files(self.root))
            for crate, rel, f in files:
                st = self.src(f)
                parts = rel.split(os.sep)[1:]
                parts[-1] = parts[-1][:-3]
                if parts[-1] in ('lib', 'main', 'mod'): parts = parts[:-1]
                self._fmod[f] = (crate, tuple(parts))
                self._crates.add(crate)
                inl = self._inline[f] = []  # (lo, hi, module, test): an inline module's braces, outer ones first
                for m in re.finditer(r'(?<![A-Za-z0-9_])mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*([{;])', st):
                    outer = self.mod_at(f, m.start())
                    test = TEST_CFG.search(self.attrs(st, m.start())) is not None or outer is None
                    key = (crate, outer[1] + (m.group(1),)) if outer else None
                    if m.group(2) == ';':
                        if test and key: tests.add(key)
                        continue
                    e = self.acc.match_brace(st, m.end() - 1)
                    if e < 0: raise Fail('%s: unbalanced `mod %s {`' % (os.path.relpath(f, self.root), m.group(1)))
                    inl.append((m.end(), e - 1, key, test))
            for crate, rel, f in files:
                fm = self._fmod[f]
                if any(fm[0] == t[0] and fm[1][:len(t[1])] == t[1] for t in tests): continue  # a `#[cfg(test)] mod x;` file
                st = self.src(f)
                self._mod.setdefault(fm, (f, 0, len(st)))
                for lo, hi, key, test in self._inline[f]:
                    if key and not test and self.mod_at(f, lo) == key: self._mod.setdefault(key, (f, lo, hi))
                for m in re.finditer(r'(?<![A-Za-z0-9_])(?:struct|enum|union|trait|type)\s+([A-Za-z_][A-Za-z0-9_]*)', st):
                    if self.mod_at(f, m.start()) is not None: self._types.add(m.group(1))
                blocks = self._blocks[f] = []  # (lo, hi, type or trait name, trait or None)
                for m in re.finditer(r'(?<![A-Za-z0-9_])(impl|trait)\b', st):
                    j = m.start() - 1
                    while j >= 0 and st[j].isspace(): j -= 1
                    w = re.search(r'([A-Za-z_][A-Za-z0-9_]*)$', st[:j + 1])
                    if not (j < 0 or st[j] in ';{}]' or (w and w.group(1) in ('pub', 'unsafe')) or st[j] == ')'): continue
                    b = st.find('{', m.end())
                    if b < 0 or ';' in st[m.end():b]: continue
                    e = self.acc.match_brace(st, b)
                    if e < 0: raise Fail('%s: unbalanced `%s` block' % (os.path.relpath(f, self.root), m.group(1)))
                    name, tr = self.block_type(st[m.end():b], m.group(1) == 'trait')
                    if name is None: raise Fail('%s:%d: cannot read the `%s` header' % (os.path.relpath(f, self.root), self.line(f, m.start()), m.group(1)))
                    blocks.append((b + 1, e - 1, name, tr))
                for m in ITEM.finditer(st):
                    j = m.start() - 1
                    while j >= 0 and st[j].isspace(): j -= 1
                    if j >= 0 and st[j] not in ';{}]': continue  # `<const N: ..>`, `, const M: ..`: a generic parameter
                    mod = self.mod_at(f, m.start())
                    if mod is None: continue  # inside a test module
                    e, d = m.end(), 0
                    while e < len(st) and not (st[e] == ';' and d == 0):
                        if st[e] in '([{': d += 1
                        elif st[e] in ')]}': d -= 1
                        e += 1
                    if e >= len(st) or d < 0: raise Fail('%s: const %s: no `;` ends it' % (os.path.relpath(f, self.root), m.group(3)))
                    v = m.group(1).split()
                    vis = 'priv' if not v else ('pub' if m.group(1).strip() == 'pub' else 'crate')
                    it = (m.group(3), vis, (f, m.start()), self.rawstr[f][m.end(2):e + 1])
                    blk = self.block_at(f, m.start())
                    if blk: self._assoc.setdefault((mod[0], blk[2]), []).append(it + (blk[3],))
                    else: self._items.setdefault(mod, []).append(it)
        return self._items

    @staticmethod
    def attrs(st, off):
        """The text between the item before offset off and off: its attributes."""
        j = max(st.rfind(';', 0, off), st.rfind('}', 0, off), st.rfind('{', 0, off))
        return st[j + 1:off]

    @staticmethod
    def block_type(h, trait):
        """(type name, trait name or None) of an `impl` header `<..> Tr<..> for T<..> where ..`, or (Tr, None) of a
        `trait Tr<..>: .. where ..` header; (None, None) when unreadable."""
        if trait:
            m = re.match(r'\s*([A-Za-z_][A-Za-z0-9_]*)', h)
            return (m.group(1), None) if m else (None, None)
        h, d = h.strip(), 0
        if h.startswith('<'):  # the impl's own generics
            for i, c in enumerate(h):
                d += (c == '<') - (c == '>')
                if d == 0:
                    h = h[i + 1:]
                    break
        d, tr, lo, hi = 0, None, 0, len(h)
        for i, c in enumerate(h):  # a top-level ` for ` splits trait and type; `where` ends the type
            d += (c in '<([') - (c in '>)]')
            w = re.match(r'(for|where)(?![A-Za-z0-9_])', h[i:])
            if d == 0 and w and (i == 0 or not (h[i - 1].isalnum() or h[i - 1] == '_')):
                if w.group(1) == 'for' and tr is None:
                    tr, lo = h[:i], i + 3
                else:
                    hi = i
                    break

        def last(x):
            ids = re.findall(r'[A-Za-z_][A-Za-z0-9_]*', re.sub(r"'[A-Za-z_]+|\bmut\b|\bdyn\b", ' ', re.sub(r'<.*', '', x, flags=re.S)))
            return ids[-1] if ids else None
        return (last(h[lo:hi]), last(tr) if tr else None)

    def block_at(self, f, off):
        """The innermost `impl`/`trait` block (lo, hi, type, trait) around offset off of file f, or None."""
        best = None
        for b in self._blocks.get(f, []):
            if b[0] <= off < b[1] and (best is None or b[0] > best[0]): best = b
        return best

    def mod_at(self, f, off):
        """The module holding offset off of file f: the innermost inline `mod` around it, else the file's; None inside a
        test module."""
        best = (self._fmod[f], -1)
        for lo, hi, key, test in self._inline.get(f, []):
            if lo <= off < hi and lo > best[1]: best = (None if test else key, lo)
        return best[0]

    def uses(self, mod):
        """[(path segments, alias, glob, pub)] of each `use` directly in module mod (not in a module nested in it)."""
        self.items()
        if mod not in self._mod: return []
        if mod in self.uses_memo: return self.uses_memo[mod]
        f, lo, hi = self._mod[mod]
        out = []
        for u in re.finditer(r'(?<![A-Za-z0-9_])(pub(?:\s*\([^)]*\))?\s+)?use\s+([^;]*);', self.src(f)):
            if not lo <= u.start() < hi or self.mod_at(f, u.start()) != mod: continue
            toks = re.findall(r'::|[{},*]|[A-Za-z_][A-Za-z0-9_]*', u.group(2))
            if toks[:1] == ['::']: toks = toks[1:]

            def tree(i, path):
                res = []
                while i < len(toks):
                    t = toks[i]
                    if t == '{':
                        i += 1
                        while toks[i] != '}':
                            sub, i = tree(i, path)
                            res += sub
                            if toks[i] == ',': i += 1
                        return res, i + 1
                    if t == '*': return [(path, None, True)], i + 1
                    path, i = path + [t], i + 1
                    if i < len(toks) and toks[i] == '::':
                        i += 1
                        continue
                    if i + 1 < len(toks) and toks[i] == 'as': return [(path, toks[i + 1], False)], i + 2
                    return [(path, None, False)], i
                raise Fail('%s: cannot read `use %s`' % (os.path.relpath(f, self.root), u.group(2).strip()))
            for path, alias, glob in tree(0, [])[0]:
                if path[-1:] == ['self'] and len(path) > 1: path = path[:-1]  # `use a::{self}` imports `a`
                out.append((path, alias, glob, bool(u.group(1))))
        self.uses_memo[mod] = out
        return out

    def module(self, mod, segs):
        """The module (crate, path) a path names from module mod; None for a path outside the crates (vstd, std, a type)."""
        crate, mp = mod
        segs = list(segs)
        if not segs: return None
        if segs[0] == 'crate': base, segs = (), segs[1:]
        elif segs[0] in ('self', 'super'):
            base = mp
            while segs and segs[0] in ('self', 'super'):
                if segs.pop(0) == 'super': base = base[:-1]
        elif (crate, mp + (segs[0],)) in self._mod: base = mp
        elif segs[0] in self._crates: crate, base, segs = segs[0], (), segs[1:]
        else: return None
        return (crate, base + tuple(segs))

    def visible(self, mod, name, importer, seen):
        """The definitions of `name` that module mod makes importable into module importer: its own items (`pub`;
        `pub(..)` within its crate; private ones into mod itself and its descendants) and its `pub use` re-exports."""
        if mod is None or mod in seen or mod not in self._mod: return []
        seen = seen | {mod}
        inside = importer[0] == mod[0] and importer[1][:len(mod[1])] == mod[1]
        ds = [d for d in self.items().get(mod, []) if d[0] == name and
              (d[1] == 'pub' or (d[1] == 'crate' and mod[0] == importer[0]) or inside)]
        for path, alias, glob, pub in self.uses(mod):
            if not pub: continue
            if glob: ds += self.visible(self.module(mod, path), name, importer, seen)
            elif (alias or path[-1]) == name: ds += self.visible(self.module(mod, path[:-1]), path[-1], importer, seen)
        return ds

    def one(self, f, name, ds, what):
        ks = {d[2]: d for d in ds}
        if len(ks) > 1:
            raise Fail('%s reads the constant %s%s, which names %d definitions (%s): ambiguous; import one explicitly or '
                       'rename' % (os.path.relpath(f, self.root), what, name, len(ks),
                                   ', '.join(sorted('%s:%d' % (os.path.relpath(k[0], self.root), self.line(k[0], k[1])) for k in ks))))
        return next(iter(ks.values())) if ks else None

    def const_of(self, name, f, off):
        """The definition of the bare constant `name` that text at offset off of file f reads: its module's own item;
        else what the module's `use` lines import (explicit before glob); else an item anywhere in its crate. More than
        one candidate at the first level that has any fails closed; None when no item has the name (a local, a generic
        parameter). Never an item of another crate that no `use` line imports."""
        mod = self.mod_at(f, off) or self._fmod[f]
        expl, glob = [], []
        for path, alias, g, _ in self.uses(mod):
            if g: glob += self.visible(self.module(mod, path), name, mod, frozenset())
            elif (alias or path[-1]) == name: expl += self.visible(self.module(mod, path[:-1]), path[-1], mod, frozenset())
        own = [d for d in self.items().get(mod, []) if d[0] == name]
        incr = [d for m, its in self.items().items() if m[0] == mod[0] for d in its if d[0] == name]
        for lvl in (own, expl, glob, incr):
            d = self.one(f, name, lvl, '')
            if d is not None: return d
        return None

    def const_at(self, name, f, off, segs):
        """The definition `a::b::NAME` names from text at offset off of file f: exactly one, or Fail; None when the path
        leads outside the crates (vstd, std, a primitive or a type's associated constant)."""
        mod = self.mod_at(f, off) or self._fmod[f]
        last = segs[-1]
        if last == 'Self' or last[:1].isupper():  # `Type::NAME`, `Self::NAME`: an associated constant
            tr = None
            if last == 'Self':
                blk = self.block_at(f, off)
                if blk is None: raise Fail('%s reads Self::%s outside an impl or trait; refused' % (os.path.relpath(f, self.root), name))
                last, tr = blk[2], blk[3]
            elif last not in self._types:
                # No declaration of ours names `last`: a std/vstd type, but also a generic parameter or a macro-made
                # type, which may resolve to one of ours. Fail closed whenever any of our items or associated
                # constants is called `name`; only a name we never define is safely not ours.
                if any(a[0] == name for its in self._assoc.values() for a in its) or \
                        any(d[0] == name for its in self.items().values() for d in its):
                    raise Fail('%s reads %s: %s is no type the gate can find, and a constant of ours is called %s; '
                               'refused' % (os.path.relpath(f, self.root), '::'.join(segs + [name]), last, name))
                return None
            ds = [a for (c, t), its in self._assoc.items() if t in (last, tr) for a in its if a[0] == name]
            d = self.one(f, name, ds, '::'.join(segs) + '::')
            if d is None:
                raise Fail('%s reads %s: no associated constant of ours by that name; refused' % (
                    os.path.relpath(f, self.root), '::'.join(segs + [name])))
            return d
        target = self.module(mod, segs)
        if target is None:
            imp = [p for p, a, g, _ in self.uses(mod) if not g and (a or p[-1]) == segs[0]]
            if len(imp) == 1: target = self.module(mod, imp[0] + segs[1:])
        if target is None:
            if segs[0] in EXTERNAL: return None
            raise Fail('%s reads %s: the path names no module the gate can find; refused' % (
                os.path.relpath(f, self.root), '::'.join(segs + [name])))
        d = self.one(f, name, self.visible(target, name, mod, frozenset()), '::'.join(segs) + '::')
        if d is None:
            raise Fail('%s reads %s: no such constant item; refused' % (os.path.relpath(f, self.root), '::'.join(segs + [name])))
        return d

    def digest(self, rp, walk, allowed, pins):
        """sha256 of the source text a root's vouches rest on: the walk's fns, every fn they or an unfollowed callee call,
        transitively, the pinned fns, and the definition of every constant any of that text names (const_of, const_at);
        also refuse a `use .. as` rename of a name that text uses, in a file holding any of it."""
        texts, work = {}, list(walk) + list(allowed)  # keyed by the site: two impls may give two fns one path
        while work:
            x = work.pop()
            if (x[2], x[0], x[1]) in texts: continue
            texts[(x[2], x[0], x[1])] = self.fn_text(x)
            work += self.callees_any(x)
        # a pinned spec or proof fn's callees too, transitively (RCA 2026-12-03-rfcq-pin-callees: a pinned predicate split
        # into parts, `core_ok == wf_h3(..) && ..`, hashed only the part names, and an edit to a part asked for no
        # review). A pinned exec fn is hashed alone.
        work = list(pins)
        while work:
            x = work.pop()
            if (x[2], x[0], x[1]) in texts: continue
            texts[(x[2], x[0], x[1])] = self.fn_text(x)
            if not x[4]: work += self.callees_any(x)
        files = {x[0] for x in list(walk) + list(allowed) + list(pins)}
        files |= {x[1] for x in texts}
        toks = {m.group(0) for v in texts.values() for m in IDENT.finditer(v)}
        for f in sorted(files):
            for u in re.finditer(r'(?<![A-Za-z0-9_])use\b([^;]*);', self.text[f]):
                for r in re.finditer(r'([A-Za-z0-9_]+)\s+as\s+([A-Za-z0-9_]+)', u.group(1)):
                    if r.group(2) in toks:
                        raise Fail('%s: `use .. %s` renames a name that the text %s rests on uses: the gate reads and hashes '
                                   'the name, not the item it stands for; refused' % (os.path.relpath(f, self.root), r.group(0), rp))
        names = {d[0] for its in list(self.items().values()) + list(self._assoc.values()) for d in its}
        used = {}  # NAME: {key: raw}, each definition resolved from where the text that names it sits
        for p in sorted(texts):
            t, (_, f, off) = texts[p], p
            for m in IDENT.finditer(t):
                n = m.group(0)
                if n not in names: continue
                segs, j = [], m.start()
                while True:  # `a::b::NAME`: the path before it; `Foo::<T>::NAME` reads as `Foo::NAME`
                    k = j
                    while k > 0 and t[k - 1].isspace(): k -= 1
                    if t[k - 2:k] != '::': break
                    k -= 2
                    while k > 0 and t[k - 1].isspace(): k -= 1
                    if t[k - 1:k] == '>':
                        dd, i = 0, k - 1
                        while i >= 0:
                            dd += (t[i] == '>') - (t[i] == '<')
                            if dd == 0: break
                            i -= 1
                        i2 = i
                        while i2 > 0 and t[i2 - 1].isspace(): i2 -= 1
                        if i < 0 or t[i2 - 2:i2] != '::':
                            raise Fail('%s reads %s through a qualified type (`<T as Tr>::`); the gate cannot resolve it; '
                                       'refused' % (os.path.relpath(f, self.root), n))
                        k = i2 - 2
                    q = re.search(r'([A-Za-z_][A-Za-z0-9_]*)\s*$', t[:k])
                    if not q: break
                    segs.insert(0, q.group(1))
                    j = q.start()
                d = self.const_at(n, f, off, segs) if segs else self.const_of(n, f, off)
                if d is not None: used.setdefault(n, {})[d[2]] = d[3]
        pk = getattr(self, 'pk', {})
        key = lambda p: pk.get(p, p)
        self.last = {key(p[0]) for p in texts}
        body = ''.join('%s\n%s\n' % kt for kt in sorted((key(p[0]), texts[p]) for p in texts))
        body += ''.join('const %s\n%s\n' % (n, '\n'.join(used[n][k] for k in sorted(used[n]))) for n in sorted(used))
        return sha(body)

    def analyse(self, site, allow_calls, rootp):
        """(reads [(kind, text, file, line)], followed callees [site], allowed callees [site]) of one fn's body, under
        root rootp's `call` lines allow_calls {(caller, callee): used}."""
        key = (rootp, site[2])
        if key in self.cache: return self.cache[key]
        f = site[0]
        s = self.src(f)
        lo, hi = self.body(site)
        b = s[lo:hi]
        pats, types = pattern_spans(self.acc, b), self.types.of(site)
        in_pat = lambda i: any(a <= i < e for a, e in pats)
        reads, callees, allowed, done = [], [], [], set()
        at = lambda i: (f, self.line(f, lo + i))
        # calls first: classify each callee so arguments know whether they pass through
        calls = {}
        for m in IDENT.finditer(b):
            nm, i, e = m.group(0), m.start(), m.end()
            p = fwd(b, e)
            if b[p:p + 1] == '!' and b[p + 1:p + 2] != '=':
                reads.append(('macro', nm + '!', *at(i))); continue
            if b[p:p + 1] != '(' or nm in KEYWORDS: continue
            pb = back(b, i)
            if pb >= 0 and (b[pb] == '.' or b[pb - 1:pb + 1] == '->'): continue  # a method: see the chains
            qual, broken = self.path_before(b, i)
            if nm[0].isupper():
                calls[i] = 'ctor'; continue
            if nm == 'self':
                continue
            t = None if broken else self.resolve(site, nm, qual)
            if t is None:
                if qual and qual[0] in VSTD_TYPES:
                    calls[i] = 'vstd'
                else:
                    calls[i] = 'bad'
                    reads.append(('call', '::'.join(qual + [nm]) + '(..)', *at(i)))
            elif (site[2], t[2]) in allow_calls:
                calls[i] = 'allowed'; allow_calls[(site[2], t[2])] = True; allowed.append(t)
            else:
                calls[i] = 'followed'; callees.append(t)
        for m in IDENT.finditer(b):
            nm, i, e = m.group(0), m.start(), m.end()
            if i in calls: continue
            pb = back(b, i)
            if pb >= 1 and b[pb - 1:pb + 1] == '..' and not nm[0].isupper():
                reads.append(('update', '..' + nm, *at(i))); continue  # `S { f: x, ..s }` reads every other field of s
            if pb >= 0 and (b[pb] == '.' or b[pb - 1:pb + 1] == '->'): continue
            if pb >= 1 and b[pb - 1:pb + 1] == '::': continue
            p = fwd(b, e)
            if b[p:p + 2] == '::' or (b[p:p + 1] == '!' and b[p + 1:p + 2] != '='): continue  # a path prefix, a macro (reported above)
            if b[p:p + 1] == ':' and b[p + 1:p + 2] != ':': continue  # a struct literal field name or a binder's type
            if nm in KEYWORDS and nm != 'self': continue
            if re.search(r'(?<![A-Za-z0-9_])(as|is)\s*$', b[:i]): continue  # a cast's type, an `is` variant
            if nm == 'self':
                reads.append(('self', 'self', *at(i))); continue
            if nm[0].isupper() or nm[0].isdigit(): continue  # a constant, a type, a variant
            if in_pat(i): continue
            ch = chain(b, e)
            bad = None
            for kind, a, z, mn in ch:
                done.add(a)
                if bad is None and (kind == 'field' or (kind == 'method' and not self.is_vstd(types.get(a), mn))):
                    bad = (kind, ' '.join((nm + b[e:z]).split()))
            if bad:
                reads.append(('field' if bad[0] == 'field' else 'method', bad[1], *at(i))); continue
            if not ch:
                c = enclosing_call(b, i)
                whole = b[back(b, i):back(b, i) + 1] in ('(', ',') and b[fwd(b, e):fwd(b, e) + 1] in (',', ')')
                if whole and c and calls.get(c[0]) in ('followed', 'allowed'):
                    continue  # passed on: the callee's own reads count, or the call line vouches for it
            reads.append(('name', nm, *at(i)))
        # accessors on call results, parenthesised expressions and struct literals
        for m in re.finditer(r'[)\]}]', b):
            for kind, a, z, mn in chain(b, m.end()):
                if a in done: break
                done.add(a)
                if kind == 'field' or (kind == 'method' and not self.is_vstd(types.get(a), mn)):
                    st = m.start()
                    reads.append(('field' if kind == 'field' else 'method', '(..)' + ' '.join(b[m.end():z].split()), *at(st)))
                    break
        self.cache[key] = (reads, callees, allowed)
        return self.cache[key]


acc_ = None


def read_list(path, what):
    try:
        lines = open(path, encoding='utf-8').read().split('\n')
    except OSError as e:
        raise Fail('cannot read the %s %s: %s' % (what, path, e))
    return [(n + 1, l) for n, l in enumerate(lines) if l.strip() and not l.lstrip().startswith('#')]


LINE_FORMS = ('`root<TAB>ROOT<TAB>DIGEST`, `pin<TAB>ROOT<TAB>FN`, `call<TAB>ROOT<TAB>CALLER<TAB>CALLEE<TAB>REASON` or '
              '`name<TAB>ROOT<TAB>FN<TAB>READ<TAB>REASON`')
WHAT = {'field': 'a struct field', 'update': 'a struct update, every field it does not set',
        'method': 'a method that is not a vstd Seq/Set/Map method', 'self': 'self', 'macro': 'a macro',
        'call': 'a fn that is not a spec fn in a scanned verus! block',
        'name': 'a name used other than as a whole argument of a followed or allowed call'}


def vstd_methods(acc, d):
    """The spec methods of vstd's Seq/Set/ISet/Map/IMap/Multiset impls in the source tree d (`spec_*` excepted)."""
    out = set()
    for dp, _, fs in os.walk(d):
        for f in sorted(fs):
            if not f.endswith('.rs'): continue
            t = acc.strip(open(os.path.join(dp, f), encoding='utf-8').read())
            for m in re.finditer(r'(?<![A-Za-z0-9_])impl\s*(?:<[^{};]*?>)?\s*(?:super::|crate::\w+::)?(?:Seq|I?Set|I?Map|Multiset)\s*<[^{};]*\{', t):
                b = t[m.end():acc.match_brace(t, m.end() - 1)]
                out |= {n for n in re.findall(r'(?<![A-Za-z0-9_])spec\s+fn\s+(\w+)[^(;{]*\(\s*(?:tracked\s+)?&?\s*self\b', b)}
    return {n for n in out if not n.startswith('spec_')}


def sha(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def annotation(line, reads=()):
    """(read, reason) of a `// rfc-quantity: READ: <reason>` on line, ('', '') if malformed, None if there is none. READ
    may itself contain `: `: it is the longest of `reads` (the line's reads) the annotation starts with, else the text up
    to the first `: `."""
    a = ANNOT.search(line)
    if not a: return None
    c = a.group(1).strip()
    k = max([len(r) for r in reads if c.startswith(r + ': ')] or [c.find(': ')])
    if k <= 0 or not c[k + 2:].strip(): return ('', '')
    return (c[:k].strip(), c[k + 2:].strip())


def main(argv):
    global acc_
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
    allow = opn = old = pd = None
    nallow = ALLOW_DIGEST
    if argv[:1] == ['--check-vstd'] and len(argv) == 2:
        have = vstd_methods(load_acc(), argv[1])
        for n in sorted(VSTD_METHODS ^ have):
            print('rfc-quantity: vstd method %s: %s' % (n, 'missing from VSTD_METHODS' if n in have else 'in VSTD_METHODS, not in vstd'), file=sys.stderr)
        if not have: print('rfc-quantity: no vstd Seq/Set/Map impl under %s' % argv[1], file=sys.stderr)
        return 1 if not have or VSTD_METHODS ^ have else 0
    while argv:
        if argv[0] in ('--root', '--allow', '--open', '--old-open', '--allow-digest', '--print-digest') and len(argv) > 1:
            v = argv[1]
            if argv[0] == '--root': root = v
            elif argv[0] == '--allow': allow = v
            elif argv[0] == '--open': opn = v
            elif argv[0] == '--allow-digest': nallow = v
            elif argv[0] == '--print-digest': pd = v
            else: old = v
            argv = argv[2:]
        else:
            print('rfc-quantity: unknown argument %s' % argv[0], file=sys.stderr); return 1
    allow = allow or os.path.join(root, 'tools', 'rfc-quantity-allow.txt')
    opn = opn or os.path.join(root, 'tools', 'rfc-quantity-open.txt')
    fail = []
    try:
        acc_ = load_acc()
        g = Gate(acc_, root)
        # the allowlist: every vouch is keyed by its root predicate, whose body text is pinned by the root's line
        rootd, calls, names, pins = {}, {}, {}, {}  # calls/names: root -> {(fn, x): used}; pins: root -> {fn path}
        al = read_list(allow, 'allowlist')
        # the allowlist names fns by path-independent keys (acceptance.pinned_keys; owner 2026-12-03): each is read
        # as the scanner's key of that fn, so a fn moved between modules keeps its lines and its digest
        pk = acc_.pinned_keys([y[2] for y in g.allsites])
        unpin = {v: k for k, v in pk.items()}
        g.pk = pk
        for n, l in al:
            f = l.split('\t')
            f = [f[0]] + [unpin.get(x, x) for x in f[1:3]] + ([unpin.get(f[3], f[3])] + f[4:] if f[0] == 'call' and len(f) > 3 else f[3:])
            if not (f[0] in ('root', 'pin') and len(f) == 3 or f[0] in ('call', 'name') and len(f) == 5) or not all(x.strip() for x in f):
                raise Fail('%s:%d: not %s' % (allow, n, LINE_FORMS))
            if f[0] == 'root':
                if f[1] in rootd: fail.append('%s:%d: duplicate root line' % (allow, n))
                rootd[f[1]] = f[2]; continue
            if f[0] == 'pin':
                if f[2] in pins.setdefault(f[1], set()): fail.append('%s:%d: duplicate pin line' % (allow, n))
                pins[f[1]].add(f[2]); continue
            if not CITE.search(f[4]): fail.append('%s:%d: the reason cites no `RFC N §x`' % (allow, n))
            d = (calls if f[0] == 'call' else names).setdefault(f[1], {})
            if (f[2], f[3]) in d: fail.append('%s:%d: duplicate line' % (allow, n))
            d[(f[2], f[3])] = False
        adig = sha('\n'.join(sorted(l for _, l in al)))
        if pd == 'allowlist':
            print(adig); return 0
        if adig != nallow:
            fail.append('the allowlist\'s digest is not ALLOW_DIGEST in tools/rfc_quantity.py (the allowlist is a ratchet: any change '
                        'to its lines needs the constant changed in the same diff, for review; compute it with --print-digest allowlist)')
        ol = read_list(opn, 'open ratchet')
        opens = {}
        for n, l in ol:
            f = l.split('\t')
            if len(f) != 6 or not all(x.strip() for x in f) or not f[3].isdigit() or not re.match(r'^9[a-z0-9]+\b', f[4]):
                raise Fail('%s:%d: not `ROOT<TAB>FN<TAB>READ<TAB>COUNT<TAB>OWNER-PHASE ..<TAB>REASON`' % (opn, n))
            if not CITE.search(f[5]): fail.append('%s:%d: the reason cites no `RFC N §x`' % (opn, n))
            f = [unpin.get(f[0], f[0]), unpin.get(f[1], f[1])] + f[2:]  # path-independent keys, as the allowlist's
            if (f[0], f[1], f[2]) in opens: fail.append('%s:%d: duplicate line' % (opn, n))
            opens[(f[0], f[1], f[2])] = int(f[3])
        if old is not None:
            olds = {}
            for n, l in read_list(old, 'merge-base open ratchet'):
                f = l.split('\t')
                if len(f) >= 4 and f[3].isdigit(): olds[(unpin.get(f[0], f[0]), unpin.get(f[1], f[1]), f[2])] = int(f[3])
            for k, c in sorted(opens.items()):
                if k not in olds: fail.append('open line not in the merge-base open ratchet (the open ratchet only shrinks): %s' % '\t'.join(k))
                elif c > olds[k]: fail.append('open line count %d above the merge-base\'s %d (the open ratchet only shrinks): %s' % (c, olds[k], '\t'.join(k)))
        # the predicates and everything they call
        roots = [g.site_of_pred(f, off, name) for f, off, name in g.apos]
        if not roots: raise Fail('no allowed_*err spec fn found under crates/')
        if pd is not None and pd != 'allowlist': pd = unpin.get(pd, pd)
        if pd is not None and pd not in {r[2] for r in roots}: raise Fail('--print-digest: no predicate %s' % pd)
        hits = {}  # (root, fn, read) -> [(kind, file, line)]
        used_ann, nfns = set(), set()
        for r in roots:
            rp = r[2]
            rc, rn = calls.setdefault(rp, {}), names.setdefault(rp, {})
            seen, work, walked, unf = {rp}, [r], [], []
            while work:
                st = work.pop()
                reads, callees, allowed = g.analyse(st, rc, rp)
                nfns.add(st[2])
                walked.append(st); unf += allowed
                for kind, text, f, ln in reads:
                    if kind in ('name', 'field') and (st[2], text) in rn:
                        rn[(st[2], text)] = True; continue
                    a = annotation(g.raw[f][ln - 1], [t for _, t, f2, l2 in reads if (f2, l2) == (f, ln)])
                    if a and a[0] == text:  # an annotation vouches only for the read it names
                        used_ann.add((f, ln)); continue
                    hits.setdefault((rp, st[2], text), []).append((kind, f, ln))
                for t in callees:
                    if t[2] not in seen: seen.add(t[2]); work.append(t)
            # the root's digest: the source text its vouches rest on, comments included
            ps = []
            for p in sorted(pins.get(rp, {})):
                x = [y for y in g.allsites if y[2] == p]
                if len(x) != 1: fail.append('pin line for %s names %s, which is %s' % (rp, p, 'not a fn in a scanned verus! block' if not x else 'two fns')); continue
                ps.append(x[0])
            try:
                d = g.digest(rp, walked, unf, ps)
            except Fail as e:  # refused text: this root fails, and the reads found so far are still reported
                if pd is not None: raise
                fail.append(str(e)); continue
            if pd == rp:
                print(d); return 0
            if rp not in rootd:
                fail.append('no `root` line for %s: review every read it makes, add its name/call lines, then a `root` line '
                            '(digest from --print-digest %s)' % (rp, rp))
            elif rootd[rp] != d:
                fail.append('%s or a fn it reaches changed since its vouches were reviewed: re-review the vouches for %s; then update '
                            'its digest (--print-digest %s)' % (rp, rp, rp))
        for p in sorted((set(rootd) | set(pins)) - {r[2] for r in roots}):
            fail.append('stale root or pin line, no such predicate: %s' % p)
        # annotations: each names its read, cites the RFC and vouches for that read
        for _, _, f, _ in acc_.all_rs_files(root):  # an annotation outside src/ vouches for no read: flagged stale below
            g.src(f)
        for f in sorted(g.raw):
            for n, l in enumerate(g.raw[f]):
                a = annotation(l)
                if a is None: continue
                rel = os.path.relpath(f, root)
                if not a[0] or not CITE.search(a[1]):
                    fail.append('%s:%d: `// rfc-quantity:` needs `READ: <why it is the RFC quantity, citing RFC N §x>`' % (rel, n + 1))
                elif (f, n + 1) not in used_ann:
                    fail.append('%s:%d: `// rfc-quantity: %s:` names no read on its line from an allowed_*err predicate (stale)' % (rel, n + 1, a[0]))
        for dct, what in ((calls, 'call'), (names, 'name')):
            for rp, dd in sorted(dct.items()):
                for k, used in sorted(dd.items()):
                    if not used: fail.append('stale allowlist line, vouches for no read or call: %s\t%s\t%s\t%s' % (what, rp, k[0], k[1]))
        for k, v in sorted(hits.items()):
            kind, f, ln = v[0]
            if k in opens:
                if opens[k] != len(v): fail.append('open line count %d, but %s reads %s %d times (set the count; it only shrinks): %s' % (opens[k], k[1], k[2], len(v), '\t'.join(k)))
                continue
            via = '' if k[0] == k[1] else ' (from %s)' % k[0].split('::')[-1]
            fail.append('%s:%d: %s%s reads `%s` (%s), which nothing vouches for as an RFC quantity: re-anchor it on the RFC quantity, '
                        'or add `// rfc-quantity: %s: <why, citing RFC N §x>` on the line, or a `name`/`call` line for this root in '
                        'tools/rfc-quantity-allow.txt; a known open item only: a line in tools/rfc-quantity-open.txt'
                        % (os.path.relpath(f, root), ln, k[1].split('::')[-1], via, k[2], WHAT[kind], k[2]))
        for k in sorted(set(opens) - set(hits)):
            fail.append('stale open line, no such read (delete it: the open ratchet only shrinks): %s' % '\t'.join(k))
    except Fail as e:
        fail.append(str(e))
    for f in fail: print('rfc-quantity: %s' % f, file=sys.stderr)
    if fail: return 1
    nopen = sum(opens.values())
    print('rfc-quantity: ok (%d allowed predicates, %d spec fns read, %d allowlist lines, %d open reads in %d lines)'
          % (len(roots), len(nfns), len(al), nopen, len(opens)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
