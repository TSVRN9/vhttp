"""The input-cost gate (9b4 D2): no growth, shift or recursive drop on a network-input path outside the listed
wrappers, and no loop on it that is neither budgeted nor ledgered. Run via scripts/input-cost.sh.

Usage: python3 -I tools/input_cost.py --dump DIR --src ROOT --roots FILE --std FILE --wrappers FILE --open FILE
         --loops FILE [--old-open FILE] [--old-loops FILE] [--list] [--std-digest HEX]
--std-digest is the demos' fixture digest: refused when ROOT holds tools/input_cost.py (the real tree uses STD_DIGEST).

Signal: tools/ct-driver's dump of a release build (TRUSTED.md's dumper row): DIR/mir-<shell>.json, the shell crate's
dump, holds every monomorphic local fn of the shell and the closure of its resolved callees and drop glue in every
crate. The shell crate is the crate of the roots file's keys. Workspace crates: the packages under ROOT/crates; each
one reached must have its own DIR/mir-<crate>.json (dumped crates are built with -Zinline-mir=no, so a std op stays a
call; a crate built without the driver's flags could hide one by inlining).

Roots (ROOT's tools/input-roots.txt): `root KEY` or `startup KEY REASON`, KEY an instance key (ct_key: generic
arguments stripped). Checked: every workspace callee in the blocks of `<shell>::run`'s loop (its CFG back edges) is a
root; no startup line names one; every `pub fn` of `impl Server` and every fn of a trait impl for `Server` (read from
the shell's source with tools/acceptance.py's parser, since the dump has no visibility) is a root or a startup line;
every line names a fn that exists. The walk starts at every instance of every root key and at the calls in `run`'s
loop blocks.

Walk: Call terminators (callee = calls[ty].resolved, the type a constant's or a FnDef-typed place's) and Drop
terminators (an edge to the glue), through every crate, cleanup (unwind) blocks skipped (F4 ruling: nothing catches a
panic, so an unwind ends the process and its cleanup runs once at exit, not per input call; made mechanical by the
fail-closed list below).

Indirect calls, decided where they are CALLED (the guarantee; controller ruling, Task 2 fix round 2): an indirect call
is a call through a fn pointer, a callee with no resolved instance, a dyn method call (a `Virtual` callee), the drop
of a `dyn` value (through its vtable), or a body-less non-workspace instance whose argument types carry a fn pointer
or `dyn` value, through ADT fields too (std's `_eprint(Arguments)`, `CustomOwner::drop`). In workspace code each one
fails closed ("unresolved calls", "dyn calls", "dyn drops"): no ledger line excuses it. In a reached non-workspace
instance (std, vest_lib, verus_builtin, any crate) it is allowed only by an `INDIRECT INSTANCE | targets: .. | pin
HEX16` line of the std table: INSTANCE the full instance name (a line naming only a generic key fails when an
instantiation is reached); targets either the exact set of instances the dump shows reachable from it (none of them
workspace code) or `none-from-dump: <why, and what they are>`; `pin` hashes its indirect sites (std file:line) and
direct callees, `body` its canonical MIR (every dump-global id replaced by a name: types, fn items by callee, spans as
file:line; locals and blocks are body-local), so an unrelated workspace edit moves neither, and any change inside the
body or at its sites fails until re-reviewed. A class line never vouches for an
indirect call. The form is `INDIRECT INSTANCE | targets: .. | pin HEX16 body HEX16`. The body-less intrinsics exempt from the pointer-argument rule are INTRINSIC_NOCALL, by name. Otherwise
every workspace call or drop whose non-workspace closure reaches it is a site of class INDIRECT (an open-ledger line
with an owner, or a failure). Limit: the rule models calls the MIR shows; code reached by link-time symbol binding is
refused at the source (below).

Also fails closed on: a workspace instance without a body; a body-less non-workspace instance whose key is not in the
std table; a body-less third-party (not std/core/alloc) instance classed other than O1 (vest_lib's `write_byte`: its
growth cannot be seen); an Intrinsic statement other than `assume` in a workspace block (an inlined std op); any
`catch_unwind`, `resume_unwind`, `set_hook`,
`take_hook`, `std::thread` use or `impl Drop` in workspace src (source text, comments stripped) or in any dump in DIR
(instance keys); any `#[global_allocator]`, `no_mangle`, `export_name`, `link_section`, `linkage` or `link_name`
attribute, or `#![feature`, in workspace src (every crate's src/, lib, main.rs and src/bin: the server binary; tests/
are not part of it and are not read), and a workspace allocator shim (`<crate>::_::__r..`) in any dump; a reached
workspace crate with no dump in DIR; any `sigaction`, `signal(` (libc's too), `pthread_atfork`, `atexit` or
`at_quick_exit` in workspace src (a handler runs asynchronously: no call path from an input root reaches it, so only
the source shows it; `panic::set_hook` is F4's). Third-party crates binding symbols or registering handlers are
deps-gate's allow-list's to review.

Creation-site diagnostics (extra, not the guarantee): a fn pointer or a value unsized to `dyn` made in a reached
workspace block, unless its one use is an argument of that block's call to `Ghost::assume_new_fallback` (Verus's
erased ghost closures; the key is pinned); the same in a reached std body whose instance name names a workspace path
or a `{closure@crates/` closure; an argument into non-workspace code whose type carries a fn pointer or dyn value
(through &, raw pointers, Box, Rc, Arc, tuples, arrays, slices and ADT type arguments); such a value stored into a
place in workspace code; a re-entered workspace fn returning one into non-workspace code.

Classes. A call from a workspace instance to a non-workspace one is classed by the callee's key from the std table
(tools/input-cost-std.txt, `CLASS KEY`, pinned by STD_DIGEST): O1 GROW SHIFT COPY LINEAR LDROP; a key not in the
table fails. Refinements from types: a callee named clone/clone_from/to_vec/to_owned whose argument owns a recursive
ADT is RCLONE (workspace callees too); an LDROP key (`Vec::clear`, `truncate`) is DROP when the element owns a
recursive ADT, LDROP when it needs drop, else O1. The callee's non-workspace closure (normal blocks, workspace code
not entered) adds DROP or LDROP when it reaches such drop glue. A Drop terminator in a workspace instance is DROP when
the type owns a recursive ADT (an ADT that owns itself through fields, or type arguments of the std owners; a
PhantomData owns nothing, so a Ghost<Seq<..>> field is not recursive), LDROP when it owns a Vec or slice whose
element needs drop; a Drop terminator also takes every class its glue's non-workspace closure reaches (a
`vec::IntoIter` or `Drain` owns its elements through a raw pointer, so its glue, not its type, drops them). Rule: GROW, SHIFT, DROP, RCLONE only inside an instance listed in the wrappers file for that
class (`CLASS PATH`, PATH the instance's def path with its declared generics, from the dump's calls table, e.g.
`byteq::capvec::CapVec::<T>::push`); COPY, LINEAR and LDROP anywhere outside budgeted files, inside them only in a
listed wrapper. A budgeted instance has a parameter of type `..::Tracked<&mut K::budget::Budget>` for one workspace
crate K (a second such Budget ADT fails), in a crate scripts/verify.sh runs Verus on (ROOT/scripts/rlimit-gate.sh's
`order` minus `ungated`; never the shell crate: an unverified fn's budget is not proved); a budgeted file holds a
budgeted instance's body. 9b4 Task 6
owns the converse (every instance reached from a budgeted fn budgeted or loop-free, D3 rule 1, std-loop calls
included). Keys are matched with a
closure type's source position dropped.

Re-entry: workspace code reached from inside a non-workspace body (a closure passed to Option::map, a Clone impl
reached through Vec::clone) is walked and checked as any other workspace instance.

Loops: `run`'s event loop (the back edges of its largest natural loop) is exempt; every other back edge inside it
and every std-loop call in its loop blocks is a loop of `run`. A reached workspace instance with a CFG back edge in its normal blocks, in a
recursive SCC of the walked call graph, or calling a non-workspace fn whose closure both loops and re-enters workspace
code (an iterating std fn with a workspace closure argument: a loop at the call site; the closure loops when one of
its instances has a back edge or sits in a recursive SCC) is budgeted or has a line in
the loops ledger (`INSTANCE<TAB>COUNT<TAB>OWNER<TAB>REASON`, COUNT = back edges + std-loop call sites + 1 if
recursive).

Ledgers: every other violation is a line of the open ledger (`CALLER<TAB>CALLEE<TAB>CLASS<TAB>COUNT<TAB>OWNER<TAB>
REASON`; CALLEE a std key or `drop <type>`; COUNT its call or drop sites in CALLER; CLASS may be INDIRECT). Both ledgers: the count is the
current count; a stale line fails; OWNER is a phase of ROOT/docs/roadmap.md that is not merged; a 9b4 line's reason
names its task (`Task N`); no DROP or RCLONE line has an avl caller (quic::avl, byteq::avl: F4 ruling); with
--old-open/--old-loops, a
line absent from the old file or a larger count fails (shrink-only).

--list prints every site, loop, re-entry and body-less key the walk found, with its status, then the violations in
ledger form (owner `?`); the run still fails as usual. Every finding goes through Rules.on(rule) (one name per rule),
so scripts/input-cost-demos.sh can show each demo failing only because of its rule.

Limits (named, with their owners): the dumper (TRUSTED.md's ct-driver row); the std table's classes (a reviewed,
digest-pinned table; a TRUSTED.md row in 9b4 Task 4); how long a ledgered loop or an allowed COPY/LINEAR runs (its
owner's cost ensures; 9t4's tr-51); `#[cfg]` differences between this release dump and the verified build (the dump
uses the release profile verify.sh tests). Matching the Budget type by its path is a name check: 9b4 Task 6's
structural gate (tools/cost_charge.py) checks what a budget parameter does.
"""
import collections, hashlib, importlib.util, json, os, re, sys

STD_DIGEST = '8aa0c77f486bd93ac076c2790ff66d02313ad0c12d7f87eaa00ef0a13242ecaf'
STD_CRATES = {'std', 'core', 'alloc'}
OWNERS = {'std::vec::Vec', 'alloc::raw_vec::RawVec', 'alloc::raw_vec::RawVecInner', 'std::collections::VecDeque',
          'std::rc::Rc', 'std::sync::Arc', 'std::collections::BTreeMap', 'std::collections::LinkedList',
          'std::collections::HashMap', 'std::string::String'}
CLASSES = ('O1', 'GROW', 'SHIFT', 'COPY', 'LINEAR', 'LDROP')
WRAPPER_CLASSES = CLASSES[1:] + ('DROP', 'RCLONE')
CLONE_NAMES = {'clone', 'clone_from', 'to_vec', 'to_owned', 'clone_into'}
AVL = ('quic::avl::', 'byteq::avl::')
GHOST_KEYS = {'verus_builtin::Ghost::assume_new_fallback'}  # the one callee the ghost-closure exception names
INTRINSIC_NOCALL = {'std::intrinsics::size_of_val', 'std::intrinsics::align_of_val'}  # read a vtable, call nothing
LINK_SRC = re.compile(r'#\s*\[\s*(?:unsafe\s*\(\s*)?(global_allocator|no_mangle|export_name|link_section|linkage|'
                      r'link_name)\b')
FEATURE_SRC = re.compile(r'#!\s*\[\s*feature\b')
# asynchronous entries: a handler registered here runs with no call path from an input root (a signal per datagram
# through O_ASYNC, a fork or exit hook); std::panic::set_hook is F4_SRC's
ASYNC_SRC = re.compile(r'\bsigaction\b|\bsignal\s*\(|\bpthread_atfork\b|\bat_quick_exit\b|\batexit\b')
# F4: what would let a panic be caught (so an unwind's cleanup could run per input call)
F4_SRC = re.compile(r'\b(catch_unwind|resume_unwind|set_hook|take_hook)\b|\bthread\s*::|\bimpl\b[^{};]*\bDrop\s+for\b')
F4_KEY = re.compile(r'"key":"(std::panic::(catch_unwind|resume_unwind|set_hook|take_hook)|std::panicking::'
                    r'(try|catch_unwind|set_hook|take_hook|begin_panic_handler|rust_panic_without_hook)|std::thread::[^"]*'
                    r'|(core|std)::intrinsics::catch_unwind'
                    r'|<[^"]* as std::ops::Drop>::drop)"')


class Fail(Exception):
    pass


class Rules:
    """Every finding goes through `on(rule)`: the demos (scripts/input-cost-demos.sh) switch one rule off in a copy of
    this file, to show that each demo fails only because of its rule."""

    def __init__(self):
        self.fails, self.closed = [], collections.defaultdict(list)

    def on(self, rule):
        return True

    def fail(self, rule, msg):
        if self.on(rule):
            self.fails.append(msg)

    def close(self, rule, cat, item):
        if self.on(rule):
            self.closed[cat].append(item)


R = Rules()


def normkey(k):
    """A key with each closure type's source position dropped (`{closure@f.rs:227:38: 227:41}` -> `{closure@f.rs}`),
    so an edit that moves a closure does not change the key of a std fn it instantiates."""
    return re.sub(r'\{closure@([^:}]+)[^}]*\}', r'{closure@\1}', k)


def norm(name):
    """An instance name without lifetimes (`Server::<'_>::f` -> `Server::f`)."""
    name = re.sub(r"::<'\w+(?:, '\w+)*>", '', name)
    name = re.sub(r"<'\w+(?:, '\w+)*>", '', name)
    return re.sub(r"'\w+, ", '', name)


class Dump:
    def __init__(self, path):
        try:
            d = json.load(open(path))
        except (OSError, ValueError) as e:
            raise Fail(f'cannot read {path}: {e}')
        self.crate = d['crate']
        self.ins = {i['id']: i for i in d['insts']}
        for i in d['insts']:
            i['key'] = normkey(i['key'])
        self.calls = {c['fn_ty']: c for c in d['calls']}
        self.drops = {r['ty']: r for r in d['drops']}
        self.tys = {t['id']: t['kind'] for t in d['tys']}
        self.adts = {a['ty']: a for a in d['adts']}
        self.spans = {s['id']: (s['file'], s['line']) for s in d['spans']}
        self.defname = {}
        for c in d['calls']:
            if c.get('resolved') is not None:
                self.defname.setdefault(c['resolved'], c['def_name'])
        self._own, self._reach, self._rec, self._cl, self._be = {}, {}, None, {}, {}

    def rigid(self, t):
        k = self.tys.get(t)
        if isinstance(k, dict) and 'RigidTy' in k:
            r = k['RigidTy']
            return (r, None) if isinstance(r, str) else next(iter(r.items()))
        return (None, None)

    def adt_name(self, t):
        a = self.adts.get(t)
        return a['name'] if a else None

    def targs(self, v):
        return [g['Type'] for g in v[1] if isinstance(g, dict) and 'Type' in g]

    def owned(self, t):
        """Types a value of `t` owns: ADT fields of every variant (type arguments only of the std owners, Box, and
        ADTs with no row; PhantomData owns nothing), tuple/array/slice elements, closure captures."""
        if t in self._own:
            return self._own[t]
        tag, v = self.rigid(t)
        out = []
        if tag == 'Adt':
            a = self.adts.get(t)
            if a:
                for var in a['variants']:
                    out += var['fields']
            if not a or a.get('is_box') or self.adt_name(t) in OWNERS or not R.on('phantom'):
                out += self.targs(v)
        elif tag == 'Tuple':
            out = list(v)
        elif tag in ('Array', 'Pat'):
            out = [v[0]]
        elif tag == 'Slice':
            out = [v]
        elif tag == 'Closure':
            out = self.targs(v)
        self._own[t] = out
        return out

    def reach(self, t):
        if t not in self._reach:
            seen, work = set(), list(self.owned(t))
            while work:
                u = work.pop()
                if u not in seen:
                    seen.add(u)
                    work += self.owned(u)
            self._reach[t] = seen
        return self._reach[t]

    def recursive(self, t):
        """`t` owns a recursive ADT (or is one)."""
        if self._rec is None:
            self._rec = {u for u in self.tys if self.rigid(u)[0] == 'Adt' and u in self.reach(u)}
        return t in self._rec or bool(self.reach(t) & self._rec)

    def needs_drop(self, t):
        row = self.drops.get(t)
        if row is not None:
            return not row['empty']
        for u in {t} | self.reach(t):
            tag, _ = self.rigid(u)
            if tag == 'Adt':
                n = self.adt_name(u) or ''
                if (self.adts.get(u) or {}).get('is_box') or n in OWNERS:
                    return True
                if n.split('::')[0] not in STD_CRATES and n.split('::')[0] not in self.ws_crates and u not in self.adts:
                    return True  # a third-party ADT with no row: its Drop impl is not visible
        return False

    def ldrop(self, t):
        """`t` owns a Vec or a slice whose element needs drop (F25)."""
        for u in {t} | self.reach(t):
            tag, v = self.rigid(u)
            if tag == 'Slice' and self.needs_drop(v):
                return True
            if tag == 'Adt' and self.adt_name(u) == 'std::vec::Vec':
                a = self.targs(v)
                if a and self.needs_drop(a[0]):
                    return True
        return False

    def drop_class(self, t):
        return 'DROP' if self.recursive(t) else ('LDROP' if self.ldrop(t) else None)

    def has_ptr(self, t, seen=None, deep=False):
        """`t` carries a fn pointer or a `dyn` value: through Ref, RawPtr, Box, Rc, Arc, tuples, arrays and slices, and
        the type arguments of any ADT (a std or third-party fn can only call a pointer its type lets it name: a
        workspace ADT's own fields are reached by std code only through a workspace trait impl, a walked re-entry)."""
        seen = set() if seen is None else seen
        if t in seen:
            return False
        seen.add(t)
        tag, v = self.rigid(t)
        if tag in ('FnPtr', 'Dynamic'):
            return True
        if tag == 'Ref':
            return self.has_ptr(v[1], seen, deep)
        if tag == 'RawPtr':
            return self.has_ptr(v[0], seen, deep)
        if tag == 'Adt':
            if deep:
                a = self.adts.get(t)
                if a is None:
                    return True  # no row: its fields cannot be read
                if any(self.has_ptr(u, seen, deep) for var in a['variants'] for u in var['fields']):
                    return True
            return any(self.has_ptr(u, seen, deep) for u in self.targs(v))
        if tag == 'Tuple':
            return any(self.has_ptr(u, seen, deep) for u in v)
        if tag in ('Array', 'Pat'):
            return self.has_ptr(v[0], seen, deep)
        if tag == 'Slice':
            return self.has_ptr(v, seen, deep)
        if tag == 'Closure' and deep:
            return any(self.has_ptr(u, seen, deep) for u in self.targs(v))
        if tag is None and R.on('ptr-arg'):
            k = self.tys.get(t)
            return not (isinstance(k, dict) and 'RigidTy' in k)  # an alias or parameter: cannot tell, so yes
        return False

    def canon_ty(self, t, full):
        """A type id as a name stable across dumps: a fn item by its resolved callee's full name."""
        row = self.calls.get(t)
        if row is not None and row.get('resolved') is not None:
            return 'fn ' + full(row['resolved'])
        return self.tyname(t)

    def body_digest(self, iid, full):
        """A digest of the instance's MIR with every dump-global id replaced by a name (types, fn items, spans as
        file:line; const, def and alloc ids dropped). Locals and blocks are numbered within the body, so they are
        already deterministic. Edits elsewhere in the workspace do not move it; any change inside the body does."""
        i = self.ins[iid]
        b = i.get('body')
        if not b:
            sig = [self.canon_ty(t, full) for t in i['fn_sig']['inputs_and_output']]
            return hashlib.sha256(json.dumps(['bodyless', full(iid), sig]).encode()).hexdigest()[:16]
        ty = lambda t: self.canon_ty(t, full) if isinstance(t, int) else t

        def c(v, k=None):
            if isinstance(v, dict):
                out = {}
                for kk, x in v.items():
                    if kk in ('id', 'user_ty', 'scope', 'var_debug_info'):
                        continue
                    if kk == 'span':
                        out[kk] = '%s:%s' % self.spans.get(x, ('?', 0))
                    elif kk in ('ty', 'Type'):
                        out[kk] = ty(x)
                    elif kk == 'provenance':
                        out[kk] = [p[0] if isinstance(p, list) else '?' for p in (x.get('ptrs') or [])]
                    else:
                        out[kk] = c(x, kk)
                return out
            if isinstance(v, list):
                if k == 'Field' and len(v) == 2:
                    return [v[0], ty(v[1])]
                if k == 'Cast' and len(v) == 3:
                    return [c(v[0]), c(v[1]), ty(v[2])]
                if k == 'Adt' and len(v) == 5:
                    return ['adt', v[1], c(v[2])] + [c(x) for x in v[3:]]
                if k == 'Closure' and len(v) == 2:
                    return ['closure', c(v[1])]
                if k in ('RawPtr', 'Value') and len(v) == 2 and isinstance(v[0], int):
                    return [ty(v[0]), c(v[1])]
                return [c(x) for x in v]
            return v
        canon = c({k: v for k, v in b.items() if k != 'var_debug_info'})
        return hashlib.sha256(json.dumps(canon, sort_keys=True).encode()).hexdigest()[:16]

    def op_ty(self, body, op):
        if 'Constant' in op:
            return op['Constant']['const_']['ty']
        return self.place_ty(body, next(iter(op.values())))

    def deref(self, t):
        tag, v = self.rigid(t)
        if tag == 'Ref':
            return v[1]
        if tag == 'RawPtr':
            return v[0]
        return t

    def tyname(self, t, depth=0):
        if depth > 8:
            return '..'
        tag, v = self.rigid(t)
        n = lambda u: self.tyname(u, depth + 1)
        if tag == 'Adt':
            a = [n(u) for u in self.targs(v)]
            return (self.adt_name(t) or f'adt{t}') + (f"<{', '.join(a)}>" if a else '')
        if tag == 'Ref':
            return '&' + ('mut ' if v[2] == 'Mut' else '') + n(v[1])
        if tag == 'RawPtr':
            return '*' + n(v[0])
        if tag == 'Tuple':
            return '(' + ', '.join(n(u) for u in v) + ')'
        if tag == 'Slice':
            return f'[{n(v)}]'
        if tag == 'Array':
            return f'[{n(v[0])}; _]'
        if tag in ('Uint', 'Int', 'Float'):
            return v.lower()
        if tag in ('Bool', 'Char', 'Str', 'Never'):
            return tag.lower()
        return (tag or 'ty').lower()

    def place_ty(self, body, place):
        t = body['locals'][place['local']]['ty']
        for p in place['projection']:
            if p == 'Deref':
                tag, v = self.rigid(t)
                if tag == 'Ref':
                    t = v[1]
                elif tag == 'RawPtr':
                    t = v[0]
                elif tag == 'Adt' and (self.adts.get(t) or {}).get('is_box'):
                    t = self.targs(v)[0]
                else:
                    raise Fail(f'cannot type a place: deref of {self.tyname(t)}')
            elif isinstance(p, dict) and 'Field' in p:
                t = p['Field'][1]
            elif isinstance(p, dict) and 'Downcast' in p:
                pass
            elif isinstance(p, dict) and any(k in p for k in ('Index', 'ConstantIndex', 'Subslice')):
                tag, v = self.rigid(t)
                t = v[0] if tag == 'Array' else (v if tag == 'Slice' else None)
                if t is None:
                    raise Fail(f'cannot type a place: index into {tag}')
            elif isinstance(p, dict) and any(k in p for k in ('OpaqueCast', 'Subtype')):
                t = next(iter(p.values()))
            else:
                raise Fail(f'cannot type a place: projection {p}')
        return t

    @staticmethod
    def succ(term):
        """(target, is_unwind) per successor of a terminator."""
        k = term['kind']
        if not isinstance(k, dict):
            return []
        tag, v = next(iter(k.items()))
        if tag == 'Goto':
            return [(v['target'], False)]
        if tag == 'SwitchInt':
            return [(b[1], False) for b in v['targets']['branches']] + [(v['targets']['otherwise'], False)]
        out = []
        if isinstance(v, dict):
            if v.get('target') is not None:
                out.append((v['target'], False))
            u = v.get('unwind')
            if isinstance(u, dict) and 'Cleanup' in u:
                out.append((u['Cleanup'], True))
        return out

    def normal(self, iid):
        """Blocks reachable from block 0 without an unwind edge (cleanup blocks excluded, F4)."""
        if iid not in self._cl:
            bl = self.ins[iid]['body']['blocks']
            seen, work = {0}, [0]
            while work:
                b = work.pop()
                for t, uw in self.succ(bl[b]['terminator']):
                    if (not uw or not R.on('cleanup')) and t not in seen:
                        seen.add(t)
                        work.append(t)
            self._cl[iid] = seen
        return self._cl[iid]

    def back_edges(self, iid):
        """Back edges of a DFS over the normal blocks, as (from, to)."""
        if iid not in self._be:
            bl, nb = self.ins[iid]['body']['blocks'], self.normal(iid)
            nx = lambda b: iter([t for t, uw in self.succ(bl[b]['terminator']) if t in nb and (not uw or not R.on('cleanup'))])
            color, out, stack = {0: 1}, [], [(0, nx(0))]
            while stack:
                b, it = stack[-1]
                t = next(it, None)
                if t is None:
                    color[b] = 2
                    stack.pop()
                elif color.get(t) == 1:
                    out.append((b, t))
                elif t not in color:
                    color[t] = 1
                    stack.append((t, nx(t)))
            self._be[iid] = out
        return self._be[iid]

    def edges(self, iid):
        """(kind, callee id or None, block, (file, line), extra) per Call and Drop terminator in the normal blocks:
        kind Call (extra: the callee's def name), Drop (extra: the dropped type) or Unresolved (extra: why)."""
        i = self.ins[iid]
        b = i['body']
        out = []
        for n in sorted(self.normal(iid)):
            term = b['blocks'][n]['terminator']
            k = term['kind']
            sp = self.spans.get(term['span'], ('?', 0))
            if not isinstance(k, dict):
                if k not in ('Return', 'Unreachable', 'Resume', 'Abort'):
                    raise Fail(f'{norm(i["name"])}: unknown terminator {k}')
                continue
            tag = next(iter(k))
            if tag == 'Call':
                f = k['Call']['func']
                if 'Constant' in f:
                    ft = f['Constant']['const_']['ty']
                else:
                    ft = self.place_ty(b, next(iter(f.values())))
                    if not R.on('fnitem-place'):
                        ft = None
                row = self.calls.get(ft)
                if row is None or row.get('resolved') is None:
                    why = 'a call through a fn pointer' if self.rigid(ft)[0] == 'FnPtr' else 'a callee with no resolved instance'
                    out.append(('Unresolved', None, n, sp, why))
                elif kind_of(self.ins[row['resolved']]) == 'Virtual' and R.on('dyn'):
                    out.append(('Unresolved', None, n, sp, f'a dyn call ({self.ins[row["resolved"]]["key"]})'))
                else:
                    out.append(('Call', row['resolved'], n, sp, row['def_name']))
            elif tag == 'Drop':
                t = self.place_ty(b, k['Drop']['place'])
                row = self.drops.get(t)
                if self.rigid(t)[0] == 'Dynamic' and R.on('dyn-drop'):
                    out.append(('Unresolved', None, n, sp, f'a drop of a dyn value through its vtable ({self.tyname(t)})'))
                elif row is None:
                    out.append(('Unresolved', None, n, sp, f'a drop of {self.tyname(t)} with no glue row'))
                elif not row['empty']:
                    out.append(('Drop', row['glue'], n, sp, t))
            elif tag not in ('Goto', 'SwitchInt', 'Assert', 'UnwindResume', 'UnwindTerminate', 'Resume', 'Return',
                             'Unreachable', 'Abort', 'TailCall'):
                out.append(('Unresolved', None, n, sp, f'a {tag} terminator'))
            elif tag == 'TailCall':
                out.append(('Unresolved', None, n, sp, 'a tail call'))
        return out


def read_lines(path, what):
    try:
        with open(path, encoding='utf-8') as f:
            return [(n + 1, l.rstrip('\n')) for n, l in enumerate(f) if l.strip() and not l.lstrip().startswith('#')]
    except OSError as e:
        raise Fail(f'cannot read the {what} {path}: {e}')


def sha256(path):
    try:
        return hashlib.sha256(open(path, 'rb').read()).hexdigest()
    except OSError as e:
        raise Fail(f'cannot read {path}: {e}')


def ledger(path, ncols, what):
    """{key: (count, owner, reason, line)} of a tab-separated ledger; the key is the first ncols-3 fields."""
    out = {}
    for n, l in read_lines(path, what):
        c = l.split('\t')
        if len(c) != ncols or not c[ncols - 3].isdigit() or int(c[ncols - 3]) < 1 or not all(x.strip() for x in c):
            raise Fail(f'{path}:{n}: a {what} line is {ncols} tab-separated non-empty fields, COUNT >= 1: {l!r}')
        k = tuple(c[:ncols - 3])
        if k in out:
            raise Fail(f'{path}:{n}: duplicate {what} line {k}')
        out[k] = (int(c[ncols - 3]), c[ncols - 2], c[ncols - 1], n)
    return out


def roadmap(root):
    p = os.path.join(root, 'docs', 'roadmap.md')
    ph = {}
    for _, l in read_lines(p, 'roadmap'):
        c = [x.strip() for x in l.split('|')]
        if l.startswith('|') and len(c) >= 4 and c[1] not in ('id', '') and not set(c[1]) <= set('-'):
            ph[c[1]] = c[3]
    if not ph:
        raise Fail(f'{p}: no phase rows')
    return ph


def ws_crates(root):
    out = {}
    base = os.path.join(root, 'crates')
    for d in sorted(os.listdir(base)):
        ct = os.path.join(base, d, 'Cargo.toml')
        if not os.path.isfile(ct):
            continue
        m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', open(ct, encoding='utf-8').read())
        if not m:
            raise Fail(f'{ct}: no package name')
        out[m.group(1).replace('-', '_')] = os.path.join(base, d)
    if not out:
        raise Fail(f'no crates under {base}')
    return out


def verified_crates(root):
    """The crates scripts/verify.sh runs Verus on: scripts/rlimit-gate.sh's `order` minus its `ungated` (verify.sh
    verifies every crate through that script). A budget is proved only in them."""
    p = os.path.join(root, 'scripts', 'rlimit-gate.sh')
    try:
        t = open(p, encoding='utf-8').read()
    except OSError as e:
        raise Fail(f'cannot read {p} (the verified crates): {e}')
    o = re.findall(r'(?m)^order="([^"]*)"$', t)
    u = re.findall(r'(?m)^ungated=(\S+)$', t)
    if len(o) != 1 or len(u) != 1:
        raise Fail(f'{p}: want one `order="..."` line and one `ungated=NAME` line')
    return set(o[0].split()) - {u[0]}


def acceptance():
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'acceptance.py')
    spec = importlib.util.spec_from_file_location('acceptance', p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def rs_files(d):
    for dp, dn, fs in os.walk(d):
        dn[:] = sorted(x for x in dn if x != 'target')
        for f in sorted(fs):
            if f.endswith('.rs'):
                yield os.path.join(dp, f)


def server_entry_points(acc, crate, cdir):
    """Keys of every `pub fn` in `impl Server` and every fn of a trait impl for Server, in the shell's src."""
    out = set()
    src = os.path.join(cdir, 'src')
    for f in rs_files(src):
        rel = os.path.relpath(f, src)[:-3].split(os.sep)
        mods = [] if rel in (['lib'], ['main']) else [x for x in rel if x != 'mod']
        if rel == ['main']:
            continue  # the binary is another crate: it cannot add inherent methods to the lib's Server
        s = acc.strip(open(f, encoding='utf-8').read())
        try:
            items = acc.fns(s, 0, len(s), '::'.join([crate] + mods))
        except ValueError as e:
            raise Fail(f'{f}: {e}')
        for path, _, _, _, k in items:
            parts = path.split('::')
            if len(parts) < 2:
                continue
            scope = parts[-2]
            b = max(s.rfind(';', 0, k), s.rfind('}', 0, k), s.rfind('{', 0, k), s.rfind(']', 0, k))
            mod = s[b + 1:k].split()
            if scope == 'Server' and any(x == 'pub' or x.startswith('pub(') for x in mod):
                out.add('::'.join(parts[:-2] + ['Server', parts[-1]]))
            elif scope.startswith('Server as '):
                out.add('::'.join(parts[:-2] + ['Server', parts[-1]]))
    return out


def kind_of(inst):
    """An instance's kind tag: Item, Intrinsic, Virtual (a dyn call, `{"Virtual": {"idx": n}}`), Shim."""
    k = inst['kind']
    return k if isinstance(k, str) else next(iter(k))


def sccs(nodes, succ):
    """Nodes that sit on a cycle of the graph (a recursive SCC: more than one node, or a self edge)."""
    idx, low, onst, st, cnt, rec = {}, {}, set(), [], [0], set()
    for v0 in nodes:
        if v0 in idx:
            continue
        idx[v0] = low[v0] = cnt[0]; cnt[0] += 1; st.append(v0); onst.add(v0)
        stack = [(v0, iter(sorted(succ(v0))))]
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is not None:
                if w not in idx:
                    idx[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); onst.add(w)
                    stack.append((w, iter(sorted(succ(w)))))
                elif w in onst:
                    low[v] = min(low[v], idx[w])
                continue
            stack.pop()
            if stack:
                low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    w = st.pop(); onst.discard(w); comp.append(w)
                    if w == v:
                        break
                if len(comp) > 1 or v in succ(v):
                    rec |= set(comp)
    return rec


def main(argv):
    opts = {'--list': False}
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--list':
            opts[a] = True
            i += 1
        elif a in ('--dump', '--src', '--roots', '--std', '--wrappers', '--open', '--loops', '--old-open',
                   '--old-loops', '--std-digest') and i + 1 < len(argv):
            opts[a] = argv[i + 1]
            i += 2
        else:
            print(f'input-cost: bad argument {a!r} (usage: see the docstring)', file=sys.stderr)
            return 2
    for a in ('--dump', '--src', '--roots', '--std', '--wrappers', '--open', '--loops'):
        if a not in opts:
            print(f'input-cost: missing {a}', file=sys.stderr)
            return 2
    try:
        listing = run(opts)
    except Fail as e:
        R.fails.append(str(e))
        listing = []
    if opts['--list']:
        for l in listing:
            print(l)
    for cat, items in sorted(R.closed.items()):
        items = sorted(set(items))
        print(f'input-cost: fail closed: {len(items)} {cat} ({", ".join(items)})', file=sys.stderr)
    for f in R.fails:
        print(f'input-cost: {f}', file=sys.stderr)
    if R.fails or R.closed:
        return 1
    print('input-cost: ok')
    return 0


def run(opts):
    root = os.path.abspath(opts['--src'])
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    want = STD_DIGEST
    if '--std-digest' in opts:
        # the real tree is the one that holds the tool (decided by ROOT, not by where this copy runs from)
        if (os.path.isfile(os.path.join(root, 'tools', 'input_cost.py')) or
                os.path.realpath(root) == os.path.realpath(here)) and R.on('digest-real'):
            raise Fail('--std-digest is for the demos\' fixtures only: the real tree uses STD_DIGEST')
        want = opts['--std-digest']
    got = sha256(opts['--std'])
    if got != want:
        R.fail('digest', f'the std table\'s digest is not STD_DIGEST in tools/input_cost.py (the table is reviewed: '
                         f'any edit needs the constant changed in the same diff; sha256 {got})')
    std, allow = {}, {}
    for n, l in read_lines(opts['--std'], 'std table'):
        if l.startswith('INDIRECT '):
            parts = l[len('INDIRECT '):].split(' | ')
            m = re.fullmatch(r'pin ([0-9a-f]{16}) body ([0-9a-f]{16})', parts[-1].strip()) if len(parts) == 3 else None
            tg = parts[1].strip() if len(parts) == 3 else ''
            if not m or not (re.fullmatch(r'targets: none-from-dump: \S.*', tg) or re.fullmatch(r'targets: \S.*', tg)):
                raise Fail(f'{opts["--std"]}:{n}: an allowance is `INDIRECT INSTANCE | targets: T1, T2 .. | pin HEX16 '
                           f'body HEX16` or `INDIRECT INSTANCE | targets: none-from-dump: <why the dump cannot show '
                           f'them, and what they are> | pin HEX16 body HEX16` (INSTANCE the full instance name): {l!r}')
            k = normkey(parts[0].strip())
            if k in allow:
                raise Fail(f'{opts["--std"]}:{n}: duplicate allowance {k}')
            allow[k] = (tg[len('targets: '):], m.group(1), n, m.group(2))
            continue
        c = l.split(None, 1)
        if len(c) != 2 or c[0] not in CLASSES:
            raise Fail(f'{opts["--std"]}:{n}: a line is `CLASS KEY`, CLASS one of {" ".join(CLASSES)}: {l!r}')
        k = normkey(c[1].strip())
        if k in std:
            raise Fail(f'{opts["--std"]}:{n}: duplicate key {k}')
        std[k] = c[0]
    wrappers = set()
    for n, l in read_lines(opts['--wrappers'], 'wrappers file'):
        c = l.split(None, 1)
        if len(c) != 2 or c[0] not in WRAPPER_CLASSES:
            raise Fail(f'{opts["--wrappers"]}:{n}: a line is `CLASS PATH`, CLASS one of {" ".join(WRAPPER_CLASSES)}')
        wrappers.add((c[0], c[1].strip()))
    roots, startup = set(), set()
    for n, l in read_lines(opts['--roots'], 'roots file'):
        c = l.split(None, 2)
        if len(c) == 2 and c[0] == 'root':
            roots.add(c[1])
        elif len(c) == 3 and c[0] == 'startup':
            startup.add(c[1])
        else:
            raise Fail(f'{opts["--roots"]}:{n}: a line is `root KEY` or `startup KEY REASON`: {l!r}')
    if not roots:
        raise Fail('the roots file has no root line')
    shells = {k.split('::')[0] for k in roots}
    if len(shells) != 1:
        raise Fail(f'the roots name more than one crate: {sorted(shells)}')
    shell = shells.pop()
    wsc = ws_crates(root)
    if shell not in wsc:
        raise Fail(f'the roots\' crate {shell} is not a package under {root}/crates')
    ws = set(wsc)
    d = Dump(os.path.join(opts['--dump'], f'mir-{shell}.json'))
    d.ws_crates = ws
    isws = lambda i: d.ins[i]['krate'] in ws
    name = lambda i: norm(d.ins[i]['name'])
    where = lambda sp: f'{sp[0]}:{sp[1]}'
    span = lambda i: d.spans.get(d.ins[i]['body']['span'], ('?', 0))
    listing = []
    acc = acceptance()

    # ---- F4: nothing may catch a panic or run workspace code during an unwind
    f4 = 'panic catchers or workspace Drop impls (an unwind could run cleanup per input call)'
    for c, cdir in sorted(wsc.items()):
        for f in rs_files(os.path.join(cdir, 'src')):
            s = acc.strip(open(f, encoding='utf-8').read())
            for m in F4_SRC.finditer(s):
                R.close('f4-src', f4, f'{os.path.relpath(f, root)}:{s.count(chr(10), 0, m.start()) + 1} '
                                      f'`{" ".join(m.group(0).split())}`')
    dumps = sorted(fn for fn in os.listdir(opts['--dump']) if fn.startswith('mir-') and fn.endswith('.json'))
    for fn in dumps:
        text = open(os.path.join(opts['--dump'], fn), encoding='utf-8').read()
        for m in F4_KEY.finditer(text):
            k = m.group(1)
            if k.startswith('<') and not re.match(r'<(%s)::' % '|'.join(map(re.escape, sorted(ws))), k):
                continue  # a std type's own Drop impl
            R.close('f4-dump', f4, f'{fn}: {k}')

    # ---- link-time symbol binding: code reached by symbol, not by any call the MIR shows (a #[global_allocator]
    # makes every std allocation call workspace code; #[no_mangle]/#[export_name] can interpose a symbol std calls).
    # Every workspace src file is read (lib, main.rs, src/bin: the server binary); tests/ are not part of the server
    # binary and are not read. `#![feature` is refused too: the dump build sets RUSTC_BOOTSTRAP=1, so unstable hooks
    # (core's OsFunctions install, set_alloc_error_hook) would otherwise compile here.
    lk = 'link-time symbol bindings or unstable features in workspace src (code reached by symbol, not by a call)'
    for c, cdir in sorted(wsc.items()):
        for f in rs_files(os.path.join(cdir, 'src')):
            s = acc.strip(open(f, encoding='utf-8').read())
            for rx, rule, cat in ((LINK_SRC, 'link-src', lk), (FEATURE_SRC, 'feature-src', lk), (ASYNC_SRC, 'async-src',
                                  'asynchronous entry registrations in workspace src (a signal, fork or exit handler '
                                  'runs with no call path from an input root)')):
                for m in rx.finditer(s):
                    R.close(rule, cat, f'{os.path.relpath(f, root)}:{s.count(chr(10), 0, m.start()) + 1} '
                                       f'`{" ".join(m.group(0).split())}`')
    wsalt = '|'.join(map(re.escape, sorted(ws)))
    for fn in dumps:
        text = open(os.path.join(opts['--dump'], fn), encoding='utf-8').read()
        for m in re.finditer(r'"key":"((?:%s)::_::__r[a-z_]*)"' % wsalt, text):
            R.close('link-dump', lk, f'{fn}: {m.group(1)}')

    # ---- roots: run's loop, the source's entry points
    runs = [i for i, x in d.ins.items() if x['key'] == f'{shell}::run' and x['krate'] == shell and x.get('body')]
    if len(runs) != 1:
        raise Fail(f'{shell}::run: {len(runs)} instances with a body in the dump (want 1: the event loop)')
    run_id = runs[0]
    rb = d.ins[run_id]['body']['blocks']
    preds = collections.defaultdict(set)
    for b in d.normal(run_id):
        for t, uw in d.succ(rb[b]['terminator']):
            if not uw:
                preds[t].add(b)
    bodies = {}
    for s_, h in d.back_edges(run_id):
        body, work = {h, s_}, [s_]
        while work:
            x = work.pop()
            for p in preds[x]:
                if p not in body:
                    body.add(p)
                    work.append(p)
        bodies[(s_, h)] = body
    if not bodies:
        raise Fail(f'{shell}::run has no loop')
    loop_blocks = set().union(*bodies.values())
    # the event loop: the back edges of the largest natural loop; every other back edge in its body is a loop on the
    # input path (counted for run below)
    outer = max(bodies.values(), key=len)
    run_inner = sum(1 for e, body in bodies.items() if body != outer and e[1] in loop_blocks) \
        if R.on('run-loops') else 0
    run_edges = [e for e in d.edges(run_id) if e[2] in loop_blocks]
    loop_callees = {d.ins[e[1]]['key'] for e in run_edges if e[1] is not None and isws(e[1])}
    for k in sorted(loop_callees - roots):
        R.fail('roots-loop', f'{k} is called from {shell}::run\'s loop but is not a `root` line in the roots file')
    for k in sorted(loop_callees & startup):
        R.fail('roots-startup', f'{k} is called from {shell}::run\'s loop, so it cannot be a `startup` line')
    for k in sorted(server_entry_points(acc, shell, wsc[shell]) - roots - startup):
        R.fail('roots-entry', f'{k} is an entry point of Server (a pub fn or a trait impl fn) but neither a `root` '
                              f'nor a `startup` line in the roots file')
    src_fns = set()
    for f in rs_files(os.path.join(wsc[shell], 'src')):
        s = acc.strip(open(f, encoding='utf-8').read())
        rel = os.path.relpath(f, os.path.join(wsc[shell], 'src'))[:-3].split(os.sep)
        mods = [] if rel in (['lib'], ['main']) else [x for x in rel if x != 'mod']
        try:
            src_fns |= {p for p, *_ in acc.fns(s, 0, len(s), '::'.join([shell] + mods))}
        except ValueError as e:
            raise Fail(f'{f}: {e}')
    keys = {x['key'] for x in d.ins.values()}
    for k in sorted(roots | startup):
        if k not in keys and k not in src_fns:
            R.fail('roots-stale', f'stale roots line: no fn {k} in the dump or the shell\'s source')
    if R.on('roots-only'):
        root_ids = sorted(i for i, x in d.ins.items() if x['key'] in roots and isws(i))
    else:
        root_ids = sorted(i for i, x in d.ins.items() if isws(i) and x.get('body') and i != run_id)

    # ---- the walk: normal blocks, through every crate
    def follow(i, c):
        if c is None:
            return False
        if not isws(i) and isws(c) and not R.on('reentry'):
            return False
        if isws(i) and isws(c) and d.ins[i]['krate'] != d.ins[c]['krate'] and not R.on('cross-crate'):
            return False
        return True
    seen, work, E = set(root_ids), list(root_ids), {run_id: run_edges}
    for e in run_edges:
        if follow(run_id, e[1]) and e[1] not in seen:
            seen.add(e[1])
            work.append(e[1])
    while work:
        i = work.pop()
        x = d.ins[i]
        if not x.get('body'):
            continue
        E[i] = [e for e in d.edges(i) if e[0] == 'Unresolved' or follow(i, e[1])]
        for e in E[i]:
            if e[1] is not None and e[1] not in seen:
                seen.add(e[1])
                work.append(e[1])
    # ---- indirect calls (the call-site rule): a call through a fn pointer, a dyn call, a dyn value's drop, any callee
    # with no resolved instance, and a body-less non-workspace instance whose signature carries a fn pointer or dyn
    # (through fields too). In workspace code each fails closed; in a non-workspace instance it is allowed only by an
    # `INDIRECT KEY | targets: ..` line of the std table, and otherwise is a site of class INDIRECT at every workspace
    # call whose non-workspace closure reaches it.
    indirect = {}  # non-workspace instance -> [why]
    for i in [run_id] + sorted(seen):
        for k, c, blk, sp, extra in E.get(i, []):
            if k == 'Unresolved':
                if i == run_id or isws(i):
                    cat = 'dyn calls' if extra.startswith('a dyn call') else (
                        'dyn drops' if extra.startswith('a drop of a dyn') else 'unresolved calls')
                    R.close({'dyn calls': 'dyn', 'dyn drops': 'dyn-drop'}.get(cat, 'unresolved'), cat,
                            f'{name(i)} {where(sp)}: {extra}')
                else:
                    indirect.setdefault(i, []).append(f'{extra} at {where(sp)}')
    for i in sorted(seen):
        x = d.ins[i]
        # the intrinsics in INTRINSIC_NOCALL read a vtable's size or align and call nothing (by name: any other
        # body-less intrinsic with a pointer argument is an indirect call like any body-less fn)
        if not isws(i) and not x.get('body') and x['key'] not in INTRINSIC_NOCALL and R.on('bodyless-ptr') and \
                any(d.has_ptr(t, deep=True) for t in x['fn_sig']['inputs_and_output'][:-1]):
            indirect.setdefault(i, []).append('a body-less fn whose arguments carry a fn pointer or dyn value')
    unallowed = set()
    full = lambda i: normkey(norm(d.ins[i]['name']))
    for i, whys in sorted(indirect.items()):
        fn_, xk = full(i), d.ins[i]['key']
        # the pin: the instance's indirect sites (std file:line) and its direct callees; a toolchain bump that moves or
        # adds one changes it, and the allowance fails until re-reviewed
        callees = sorted({full(e[1]) for e in E.get(i, []) if e[1] is not None})
        pin = hashlib.sha256('\n'.join([fn_] + sorted(set(whys)) + callees).encode()).hexdigest()[:16]
        a = allow.get(fn_) if R.on('indirect-allow') else None
        if a is None and xk in allow and xk != fn_:
            R.fail('indirect-generic', f'an INDIRECT line names {xk}, but the reached instance is {fn_}: an allowance '
                                       f'names each instantiation by its full instance name')
        body = d.body_digest(i, full)
        if a is not None:
            targets, want, ln, wbody = a
            if want != pin:
                R.fail('indirect-pin', f'{opts["--std"]}:{ln}: the pin of INDIRECT {fn_} is {want}, but its indirect '
                                       f'sites and callees now give {pin} (re-review the allowance, then set the pin): '
                                       f'{"; ".join(sorted(set(whys)))}')
            if wbody != body and R.on('indirect-body'):
                R.fail('indirect-body', f'{opts["--std"]}:{ln}: the body of INDIRECT {fn_} has digest {body}, not '
                                        f'{wbody}: its code changed (re-review the allowance, then set the body pin)')
            if not targets.startswith('none-from-dump:'):
                got, reent, sn, wk = set(), set(), {i}, [i]
                while wk:
                    x = wk.pop()
                    for e in E.get(x, []):
                        y = e[1]
                        if y is None:
                            continue
                        if isws(y):
                            reent.add(full(y))
                        elif y not in sn:
                            sn.add(y)
                            wk.append(y)
                            got.add(full(y))
                listed = {t.strip() for t in targets.split(',') if t.strip()}
                if (listed != got or reent) and R.on('indirect-targets'):
                    R.fail('indirect-targets', f'{opts["--std"]}:{ln}: INDIRECT {fn_} lists targets '
                                               f'{sorted(listed)}, but the dump shows {sorted(got)}'
                                               f'{" and workspace code " + str(sorted(reent)) if reent else ""}')
            listing.append(f'indirect-allowed\t{fn_}\t{"; ".join(sorted(set(whys)))}\tpin {pin} body {body}\t{targets}')
        else:
            unallowed.add(i)
            listing.append(f'indirect\t{fn_}\t{"; ".join(sorted(set(whys)))}\tpin {pin} body {body}')

    # ---- body-less instances, a dump per workspace crate
    dumped = {fn[4:-5] for fn in dumps}
    for i in sorted(seen):
        x = d.ins[i]
        if kind_of(x) == 'Virtual':
            continue
        if isws(i):
            if x['krate'] not in dumped:
                R.close('nodump', 'workspace crates without a dump', x['krate'])
            if not x.get('body'):
                R.close('bodyless-ws', 'workspace instances without a body', name(i))
        elif not x.get('body'):
            cls = std.get(x['key'])
            listing.append(f'bodyless\t{x["key"]}\t{cls or "UNCLASSIFIED"}')
            if cls is None:
                R.close('bodyless-std', 'body-less non-workspace keys not in the std table', x['key'])
            elif x['krate'] not in STD_CRATES and cls != 'O1':
                R.close('bodyless-3p', 'body-less third-party growth (its body cannot be seen)', f'{x["key"]} ({cls})')

    # ---- budgets
    budget_adts = set()
    for t in d.tys:
        n = d.adt_name(t) or ''
        if re.fullmatch(r'(\w+)::budget::Budget', n) and n.split('::')[0] in ws:
            budget_adts.add(n)
    if len(budget_adts) > 1:
        R.fail('budget-unique', f'more than one Budget type: {sorted(budget_adts)}')

    verified = verified_crates(root) - {shell}  # the shell is unverified (TRUSTED.md:5), whatever the list says

    def budgeted(i):
        b = d.ins[i]['body']
        if R.on('budget-verified') and d.ins[i]['krate'] not in verified:
            return False
        for l in b['locals'][1:1 + b['arg_count']]:  # a parameter, not a temporary of a call that passes one
            tag, v = d.rigid(l['ty'])
            if tag == 'Adt' and (d.adt_name(l['ty']) or '').endswith('::Tracked'):
                a = d.targs(v)
                if a and d.rigid(a[0])[0] == 'Ref' and d.rigid(a[0])[1][2] == 'Mut' and \
                        d.adt_name(d.rigid(a[0])[1][1]) in budget_adts:
                    return True
        return False
    wsi = sorted(i for i in seen if isws(i) and d.ins[i].get('body'))
    bud = {i for i in wsi if budgeted(i)} if len(budget_adts) == 1 else set()
    bfiles = {span(i)[0] for i in bud}

    # ---- the non-workspace closure of a call (workspace code not entered)
    nonws = [i for i in seen if not isws(i) and i in E]
    nonws_rec = sccs(nonws, lambda v: {e[1] for e in E.get(v, []) if e[1] is not None and not isws(e[1]) and e[1] in E})
    summ = {}

    def summary(c):
        """(workspace instances re-entered, drop classes of glue reached, loops?, unallowed indirect calls reached)"""
        if c in summ:
            return summ[c]
        reent, glue, loops, dirty, sn, wk = set(), set(), False, set(), {c}, [c]
        while wk:
            x = wk.pop()
            xi = d.ins[x]
            if xi['key'] == 'std::ptr::drop_glue' and kind_of(xi) == 'Shim':
                cl = d.drop_class(d.deref(xi['fn_sig']['inputs_and_output'][0]))
                if cl:
                    glue.add(cl)
            if x in unallowed:
                dirty.add(x)
            if x not in E:
                continue
            loops = loops or bool(d.back_edges(x)) or x in nonws_rec
            for e in E[x]:
                y = e[1]
                if y is None:
                    continue
                if isws(y):
                    reent.add(y)
                elif y not in sn:
                    sn.add(y)
                    wk.append(y)
        summ[c] = (reent, glue, loops, dirty)
        return summ[c]

    # ---- classes per workspace instance (and run's loop blocks)
    sites = collections.defaultdict(list)  # (instance, callee, class) -> [file:line]
    std_loops = collections.Counter()
    path_of = lambda i: d.defname.get(i, name(i))
    callgraph = collections.defaultdict(set)
    # a std body instantiated over workspace code (its name names a workspace path or closure, e.g.
    # `Argument::new_display::<ws::T>` reifying `<ws::T as Display>::fmt` for body-less `_eprint`) is scanned too
    wsname = re.compile(r'(?<![\w:])(%s)::|\{closure@crates/' % '|'.join(map(re.escape, sorted(ws))))
    std_ws = sorted(i for i in seen if not isws(i) and i in E and wsname.search(d.ins[i]['name']))
    for i in [run_id] + wsi + std_ws:
        b = d.ins[i]['body']
        nb = d.normal(i) if i != run_id else loop_blocks
        for n in sorted(nb):
            for st in b['blocks'][n]['statements']:
                k = st['kind']
                stw = where(d.spans.get(st['span'], ('?', 0)))
                if not isws(i) and i != run_id:
                    if isinstance(k, dict) and 'Assign' in k and isinstance(k['Assign'][1], dict) and \
                            'Cast' in k['Assign'][1] and R.on('fnptr-std'):
                        rv = k['Assign'][1]
                        ck = json.dumps(rv['Cast'][0])
                        dyn = 'Unsize' in ck and d.rigid(d.deref(rv['Cast'][2]))[0] == 'Dynamic'
                        if ('ReifyFnPointer' in ck or 'ClosureFnPointer' in ck or dyn) and \
                                not clean_pointer_use(d, b, k['Assign'][0], E.get(i, []), isws, summary):
                            R.close('fnptr-std', 'fn pointers or dyn values made over workspace code in a std body',
                                    f'{name(i)} {stw}')
                    continue
                if isinstance(k, dict) and 'Intrinsic' in k and 'Assume' not in k['Intrinsic']:
                    R.close('intrinsic', 'intrinsic statements in workspace code (an inlined std op)', f'{name(i)} {stw}')
                if isinstance(k, dict) and 'Assign' in k:
                    rv = k['Assign'][1]
                    if isinstance(rv, dict) and 'Cast' in rv:
                        ck = json.dumps(rv['Cast'][0])
                        dyn = 'Unsize' in ck and d.rigid(d.deref(rv['Cast'][2]))[0] == 'Dynamic'
                        if ('ReifyFnPointer' in ck or 'ClosureFnPointer' in ck or dyn) and \
                                not clean_pointer_use(d, b, k['Assign'][0], E.get(i, []), isws, summary):
                            R.close('fnptr', 'fn pointers or dyn values made in workspace code and passed where a '
                                             'call through them cannot be seen', f'{name(i)} {stw}')
        for kind, c, n, sp, extra in E.get(i, []):
            if n not in nb or kind != 'Call' or isws(c):
                continue
            term = b['blocks'][n]['terminator']['kind']['Call']
            for a in term['args']:
                if not d.has_ptr(d.op_ty(b, a)) or not R.on('ptr-arg'):
                    continue
                pl = a.get('Move') or a.get('Copy')
                made = pl is not None and not pl['projection'] and any(
                    isinstance(st['kind'], dict) and 'Assign' in st['kind'] and st['kind']['Assign'][0] == pl
                    and isinstance(st['kind']['Assign'][1], dict) and 'Cast' in st['kind']['Assign'][1]
                    for st in b['blocks'][n]['statements'])
                if not (made and clean_pointer_use(d, b, pl, E.get(i, []), isws, summary)):
                    R.close('ptr-arg', 'fn pointers or dyn values passed from workspace code into non-workspace code',
                            f'{name(i)} {where(sp)} -> {d.ins[c]["key"]}')
        if i != run_id and not isws(i):
            continue
        for n in sorted(nb):
            for st in b['blocks'][n]['statements']:
                k = st['kind']
                if isinstance(k, dict) and 'Assign' in k and k['Assign'][0]['projection'] and \
                        d.has_ptr(d.place_ty(b, k['Assign'][0])) and R.on('ptr-store'):
                    R.close('ptr-store', 'fn pointers or dyn values stored into a place in workspace code',
                            f'{name(i)} {where(d.spans.get(st["span"], ("?", 0)))}')
        for kind, c, n, sp, extra in E.get(i, []):
            if n not in nb or kind == 'Unresolved':
                continue
            at = where(sp)
            if kind == 'Drop':
                cls_ = {d.drop_class(extra)} | (summary(c)[1] if R.on('glue-drop') else set())
                if summary(c)[3]:
                    cls_.add('INDIRECT')
                    for x in sorted(summary(c)[3]):
                        listing.append(f'indirect-site\t{at}\t{name(i)}\tdrop {d.tyname(extra)}\t{d.ins[x]["key"]}')
                for cl in sorted(x for x in cls_ if x):
                    sites[(i, f'drop {d.tyname(extra)}', cl)].append(at)
                continue
            ci = d.ins[c]
            if kind_of(ci) == 'Virtual':
                continue
            last = re.sub(r'.*::', '', ci['key'])
            sig = ci['fn_sig']['inputs_and_output'][:-1]
            rclone = last in CLONE_NAMES and any(d.recursive(d.deref(t)) for t in sig)
            if isws(c):
                callgraph[i].add(c)
                if rclone:
                    sites[(i, ci['key'], 'RCLONE')].append(at)
                continue
            key = ci['key']
            cls = std.get(key)
            if cls is None:
                R.close('unclassified', 'unclassified std keys', key)
                listing.append(f'unclassified\t{key}\t{name(i)}\t{at}')
                continue
            if rclone:
                cls = 'RCLONE'
            elif cls == 'LDROP':
                el = None
                if sig:
                    t0 = d.deref(sig[0])
                    tag, v = d.rigid(t0)
                    if tag == 'Adt' and d.adt_name(t0) == 'std::vec::Vec' and d.targs(v):
                        el = d.targs(v)[0]
                cls = 'LDROP' if el is None else ('DROP' if d.recursive(el) else ('LDROP' if d.needs_drop(el) else 'O1'))
            sites[(i, key, cls)].append(at)
            reent, glue, loops, ind = summary(c)
            if ind:
                sites[(i, key, 'INDIRECT')].append(at)
                for x in sorted(ind):
                    listing.append(f'indirect-site\t{at}\t{name(i)}\t{key}\t{d.ins[x]["key"]}')
            for g in sorted(glue - {cls}):
                sites[(i, key, g)].append(at)
            for r in sorted(reent):
                callgraph[i].add(r)
                listing.append(f'reentry\t{name(i)}\t{key}\t{name(r)}\t{at}')
                if d.has_ptr(d.ins[r]['fn_sig']['inputs_and_output'][-1]):
                    R.close('ptr-return', 'workspace code returning a fn pointer or dyn value into non-workspace code',
                            f'{name(r)} (from {key})')
            if reent and loops and R.on('stdloop'):
                std_loops[i] += 1
                listing.append(f'stdloop\t{name(i)}\t{key}\t{at}')
    rec = sccs(wsi, lambda v: callgraph[v])

    # ---- the rule
    def wrapped(cls, i):
        p = path_of(i)
        if R.on('wrapper-path'):
            return (cls, p) in wrappers
        return any(c == cls and w.split('::')[-1] == p.split('::')[-1] for c, w in wrappers)
    viol, vwhere = collections.Counter(), collections.defaultdict(list)
    for (i, callee, cls), at in sorted(sites.items(), key=lambda kv: (name(kv[0][0]), kv[0][1], kv[0][2])):
        if cls == 'O1':
            status = 'ok'
        elif wrapped(cls, i):
            status = 'wrapper'
        elif cls in ('COPY', 'LINEAR', 'LDROP') and (i == run_id or span(i)[0] not in bfiles):
            status = 'ok (outside budgeted files)'
        elif not R.on(f'class-{cls}'):
            status = 'ok (rule off)'
        else:
            status = 'VIOLATION'
            viol[(name(i), callee, cls)] += len(at)
            vwhere[(name(i), callee, cls)] += at
        for w in at:
            listing.append(f'site\t{w}\t{name(i)}\t{callee}\t{cls}\t{status}')
    loops = {}
    for i in wsi:
        be = len(d.back_edges(i))
        n = be + std_loops[i] + (1 if i in rec else 0)
        if n:
            ok = i in bud and R.on('budget')
            listing.append(f'loop\t{name(i)}\t{n}\tback edges {be}, std-loop calls {std_loops[i]}, '
                           f'{"recursive" if i in rec else "not recursive"}\t{"budgeted" if ok else "LOOP"}\t'
                           f'{where(span(i))}')
            if not ok:
                loops[name(i)] = loops.get(name(i), 0) + n
    if run_inner + std_loops[run_id]:
        loops[name(run_id)] = run_inner + std_loops[run_id]
        listing.append(f'loop\t{name(run_id)}\t{run_inner + std_loops[run_id]}\tback edges {run_inner} inside the '
                       f'event loop, std-loop calls {std_loops[run_id]}\tLOOP\t{where(span(run_id))}')

    # ---- the ledgers
    phases = roadmap(root)
    lfmt = []
    for path, what, cur, nc, oldp in ((opts['--open'], 'open ledger', viol, 6, opts.get('--old-open')),
                                      (opts['--loops'], 'loops ledger', {(k,): v for k, v in loops.items()}, 4,
                                       opts.get('--old-loops'))):
        led = ledger(path, nc, what)
        old = ledger(oldp, nc, what) if oldp else None
        tab = '\t'
        for k, (cnt, owner, reason, ln) in sorted(led.items()):
            if owner not in phases:
                R.fail('ledger-owner', f'{path}:{ln}: owner {owner} is not a phase of docs/roadmap.md')
            elif phases[owner] == 'merged':
                R.fail('ledger-merged', f'{path}:{ln}: owner {owner} is a merged phase (the site outlived its owner)')
            if owner == '9b4' and not re.search(r'\bTask \d+[a-z]?\b', reason):
                R.fail('ledger-task', f'{path}:{ln}: a 9b4 line\'s reason names its owning task (`Task N`)')
            if nc == 6 and k[0].startswith(AVL) and k[2] in ('DROP', 'RCLONE'):
                R.fail('ledger-avl', f'{path}:{ln}: avl internals are never ledgered open for a DROP or RCLONE: {k[0]}')
            if k not in cur:
                R.fail('ledger-stale', f'{path}:{ln}: stale {what} line, no such site (delete it): {tab.join(k)}')
            elif cur[k] != cnt:
                R.fail('ledger-count', f'{path}:{ln}: count {cnt}, but the tree has {cur[k]} (set the count; it only '
                                       f'shrinks): {tab.join(k)}')
            if old is not None:
                if k not in old:
                    R.fail('ledger-new', f'{path}:{ln}: a new {what} line (not in {oldp}; the ledger only shrinks): '
                                         f'{tab.join(k)}')
                elif cnt > old[k][0]:
                    R.fail('ledger-raised', f'{path}:{ln}: count raised from {old[k][0]} to {cnt} (the ledger only '
                                            f'shrinks): {tab.join(k)}')
        for k, v in sorted(cur.items()):
            if k in led:
                continue
            if nc == 6:
                R.fail(f'class-{k[2]}', f'{k[2]}: {k[0]} calls {k[1]} {v}x ({", ".join(sorted(set(vwhere[k])))}) '
                                        f'outside a listed wrapper and with no open-ledger line')
            else:
                R.fail('loop', f'loop: {k[0]} has {v} loop(s) on the input path, neither budgeted (a '
                               f'Tracked<&mut Budget> parameter) nor a line of the loops ledger')
            lfmt.append(f'{what}\t' + tab.join(k) + f'\t{v}\t?\t?')
    return listing + lfmt


def clean_pointer_use(d, body, place, edges, isws, summary):
    """A fn pointer or dyn value made in workspace code may only go, as a plain local appearing nowhere else, into the
    same block's call to `Ghost::assume_new_fallback` (Verus's erased ghost closures; its body calls nothing). The
    dump reuses a local across blocks, so each block holding it must hold exactly that pair. A diagnostic: the
    call-site rule is the guarantee."""
    if place['projection']:
        return False
    loc = place['local']
    me = {'local': loc, 'projection': []}

    def count(v):
        if isinstance(v, dict):
            return (v.get('local') == loc and 'projection' in v) + sum(count(x) for x in v.values())
        if isinstance(v, list):
            return sum(count(x) for x in v)
        return 0
    for m, blk in enumerate(body['blocks']):
        if not count(blk):
            continue
        term = blk['terminator']['kind']
        dest = [st for st in blk['statements'] if isinstance(st['kind'], dict) and 'Assign' in st['kind']
                and st['kind']['Assign'][0] == me]
        if count(blk) != 2 or len(dest) != 1 or not (isinstance(term, dict) and 'Call' in term):
            return False
        if not any(isinstance(a, dict) and next(iter(a.values()), {}) == me for a in term['Call']['args']):
            return False
        callee = next((e[1] for e in edges if e[2] == m and e[0] == 'Call'), None)
        if callee is None or (d.ins[callee]['key'] not in GHOST_KEYS and R.on('ghost-pin')):
            return False
    return True


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
