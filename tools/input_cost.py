"""The input-cost gate (9b4 D2): no growth, shift or recursive drop on a network-input path outside the listed
wrappers, and no loop on it that is neither budgeted nor ledgered. Run via scripts/input-cost.sh.

Threat model (controller ruling, Task 2 fix round 5): the gate is a mechanical catch for cost regressions that honest workspace code can introduce, and it fails closed on every construct it cannot analyse. It is not a defence against an author deliberately hiding code from it (such an author can edit the gate itself); that is the job of the review of every diff. Each hiding shape a review found is still closed mechanically where that is cheap.
Named exceptions (spec D2): the erasure check's gap (a value assembled inside a non-workspace generic, below); a
cargo config in a parent directory or $CARGO_HOME (input-cost.sh unsets the environment's rustflags and linker
overrides; the tree's own .cargo/config is refused); third-party crates binding symbols (deps-gate). The server
binary's dump (DIR/bin) is read by the one-event-loop rule, the main-reaches-run check, f4-dump, link-dump and the
erasure check; the cost walk and the creation-site diagnostics read the shell lib's dump.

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
instance (std, vest_lib, verus_builtin, any crate) it is allowed only by an `INDIRECT INSTANCE | targets:
none-from-dump: <claim> | pin HEX16 body HEX16` line of the std table:
- INSTANCE is the full instance name (a line naming only a generic key fails when an instantiation is reached);
- the targets are a reviewed claim the tool cannot check (the dump never shows an indirect call's targets), so a
  line listing targets is refused; what backs the claim is the erasure check. Exactly what the erasure check covers: in every dump (the libraries, the shell lib and the server binary; startup code included), every workspace instance and every std instance whose name names workspace code, each cast of any kind (Reify, ClosureFnPointer, Unsize, Transmute, PtrToPtr, ..) whose source or target type carries, through references, raw pointers, Box/Rc/Arc, tuples, arrays, slices, ADT type arguments and ADT and union fields, a fn pointer of a signature the allowed sites call through or (for a dyn site) any dyn value, and each constant whose type carries one. It does not see a value that reaches that type without a cast or a constant of it in a dumped body: workspace `transmute` is refused at the source, so the remaining shape is a non-workspace generic that builds the value from parts, which a review owns. The three panics are exempt by name (they run once, at exit, per F4).;
- `pin` hashes its indirect sites (std file:line) and direct callees; `body` its canonical MIR (every dump-global id
  replaced by a name: types, fn items by callee, spans as file:line, allocations by kind and content: memory bytes and
  pointers, a fn by its instance, a vtable by its type, a reified fn item by its full instance), over the instance
  and every non-workspace instance its body reaches, so an unrelated workspace edit moves neither and any change
  inside them fails until re-reviewed; a static read or a fn item the dump cannot name, in any of them, fails (the
  dump holds neither a static's path nor its contents).
A class line never vouches for an indirect call. The body-less intrinsics exempt from the pointer-argument rule are
INTRINSIC_NOCALL, by name. Otherwise
every workspace call or drop whose non-workspace closure reaches it is a site of class INDIRECT (an open-ledger line
with an owner, or a failure). Limit: the rule models calls the MIR shows; code reached by link-time symbol binding is
refused at the source (below).

Also fails closed on: a workspace instance without a body; a body-less non-workspace instance whose key is not in the
std table; a body-less third-party (not std/core/alloc) instance classed other than O1 (vest_lib's `write_byte`: its
growth cannot be seen); an Intrinsic statement other than `assume` in a workspace block (an inlined std op); any
`catch_unwind`, `resume_unwind`, `set_hook`,
`take_hook`, `std::thread` use or `impl Drop` in workspace src (source text, comments stripped) or in any dump in DIR
(instance keys); a reached workspace crate with no dump in DIR.

Source rules ban names as tokens in comment- and string-stripped text (cfg_attr, unsafe(..), a macro's $meta and
aliases do not get past them), over every file rustc read for a workspace artifact (the release build's dep-info,
libs and bins: `--bin`, required outside the demos) and every workspace src file and `#[path]`/`include*!` target:
global_allocator, no_mangle, export_name, link_section, linkage, link_name, __rdl_*, __rust_*; `feature(`;
sigaction, rt_sigaction, signal, pthread_create, pthread_atfork, atexit, at_quick_exit, timer_create, SIGEV_THREAD,
sigevent, syscall, SYS_*; asm, global_asm, naked_asm; thread; transmute, transmute_copy; foreign blocks and `extern
crate`; any `libc` token that is not a `libc::NAME` path with NAME in LIBC_ALLOW. A dep-info file outside the tree or
untracked fails. Manifests: no build.rs, proc-macro, `package =` rename, crate-type, [target]/[patch]/[replace] table
or rustflags/linker key; no .cargo/config in the tree. A workspace allocator shim (`<crate>::_::__r..`) in any dump
fails. Binary backstop (`--bin`): no workspace rlib or executable exports an unmangled symbol (beyond main, _start,
rust_eh_personality and the compiler's anon/DW.ref symbols) or a mangled one of no known crate, no workspace fn is
named __rdl_*/__rust_*, and each allocator shim is one jump to std's __rdl_* (disassembled). Third-party crates
binding symbols or registering handlers are deps-gate's allow-list's to review.

One event loop: no workspace loop outside run (lib and startup code, and the server binary walked from its main, from
the binary's own dump in DIR/bin) calls run, a root or Server::new directly or through anything that reaches them,
and the binary's main reaches run. The binary's main is also walked like run's subtree: every instance it reaches
outside run (run is not entered; what the lib walk classed is not classed again) gets the same classes and loop count,
so its loops need a loops-ledger line and its GROW/SHIFT/DROP/RCLONE/INDIRECT sites an open-ledger line. Those lines
may have owner `startup` (once per process, not per datagram); that owner is refused on any other line.

Creation-site diagnostics (extra, not the guarantee): a fn pointer or a value unsized to `dyn` made in a reached
workspace block, unless its one use is an argument of that block's call to `Ghost::assume_new_fallback` or
`Tracked::assume_new_fallback` (Verus's erased ghost and tracked closures; the keys are pinned); the same in a reached std body whose instance name names a workspace path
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
uses the release profile verify.sh tests). Matching the Budget type by its path is a name check: what a budget
parameter does is Verus's (spec §12 B1); the decreases shapes, type positions and call edges B5 wanted checked have no
checker (tools/budget_rules.py was abandoned with phase-9b4-t5a): scaffold FD-5 and ctmir's `cost_rel_mir` (carryover
sc-budget-unticked, TRUSTED.md's input-cost gate row) own them.
"""
import collections, hashlib, importlib.util, json, os, re, sys

STD_DIGEST = '942a1b530c7ea4aa026ec70be242a585fff676c4b2aff1f9ef68df29c01337d6'
STD_CRATES = {'std', 'core', 'alloc'}
OWNERS = {'std::vec::Vec', 'alloc::raw_vec::RawVec', 'alloc::raw_vec::RawVecInner', 'std::collections::VecDeque',
          'std::rc::Rc', 'std::sync::Arc', 'std::collections::BTreeMap', 'std::collections::LinkedList',
          'std::collections::HashMap', 'std::string::String'}
CLASSES = ('O1', 'GROW', 'SHIFT', 'COPY', 'LINEAR', 'LDROP')
WRAPPER_CLASSES = CLASSES[1:] + ('DROP', 'RCLONE')
CLONE_NAMES = {'clone', 'clone_from', 'to_vec', 'to_owned', 'clone_into'}
AVL = ('quic::avl::', 'byteq::avl::')
PANIC_EXEMPT = {'std::rt::panic_fmt', 'core::panicking::panic_nounwind_fmt', 'core::panicking::assert_failed_inner'}
# the callees the ghost-closure exception names: Verus erases a Ghost(..) or Tracked(..) value to one of these (9b4
# Task 6a: each Tracked<&mut Budget> argument), whose body ignores the fn pointer and returns a PhantomData
GHOST_KEYS = {'verus_builtin::Ghost::assume_new_fallback', 'verus_builtin::Tracked::assume_new_fallback'}
INTRINSIC_NOCALL = {'std::intrinsics::size_of_val', 'std::intrinsics::align_of_val'}  # read a vtable, call nothing
LINK_SRC = re.compile(r'\b(global_allocator|no_mangle|export_name|link_section|linkage|link_name|__rdl_\w*|'
                      r'__rust_\w*)\b')
ASM_SRC = re.compile(r'\b(asm|global_asm|naked_asm)\b')  # code the MIR shows only as an opaque block, or not at all
TRANSMUTE_SRC = re.compile(r'\b(transmute|transmute_copy)\b')  # launders a pointer's type past the erasure check
FEATURE_SRC = re.compile(r'\bfeature\s*\(')  # an attribute `feature(..)`, `cfg_attr(.., feature(..))` included
# asynchronous entries: a handler registered here runs with no call path from an input root (a signal per datagram
# through O_ASYNC, a thread, a timer, a fork or exit hook); std::panic::set_hook is F4_SRC's
ASYNC_SRC = re.compile(r'\b(sigaction|rt_sigaction|signal|pthread_create|pthread_atfork|atexit|at_quick_exit|'
                       r'timer_create|SIGEV_THREAD|sigevent|syscall|SYS_\w+)\b')  # libc::clone/fork: LIBC_ALLOW
# foreign declarations: every foreign fn comes through the libc crate (deps-gate's), by an allowed name
FOREIGN_SRC = re.compile(r'\bextern\s*\{|\bextern\s+crate\b')
LIBC_ALLOW = {'AF_INET6', 'bind', 'c_void', 'getrandom', 'IP_MTU_DISCOVER', 'IP_PMTUDISC_PROBE', 'IPPROTO_IP',
              'IPPROTO_IPV6', 'IPV6_DONTFRAG', 'IPV6_MTU_DISCOVER', 'IPV6_PMTUDISC_PROBE', 'IPV6_V6ONLY', 'sa_family_t',
              'setsockopt', 'sockaddr', 'sockaddr_in6', 'SOCK_CLOEXEC', 'SOCK_DGRAM', 'socket', 'socklen_t'}
# F4: what would let a panic be caught (so an unwind's cleanup could run per input call)
F4_SRC = re.compile(r'\b(catch_unwind|resume_unwind|set_hook|take_hook|thread)\b|\bimpl\b[^{};]*\bDrop\s+for\b')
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
        self.allocs = {a['id']: a['alloc'] for a in d['allocs']}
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

    def canon_ty(self, t, full, statics=None):
        """A type id as a name stable across dumps: a fn item by its full instance name (through the calls table, or
        the one instance of its def). A fn item the dump cannot name is recorded in `statics`, so an allowed body that
        names one fails closed."""
        row = self.calls.get(t)
        if row is not None and row.get('resolved') is not None:
            return 'fn ' + full(row['resolved'])
        tag, v = self.rigid(t)
        if tag == 'FnDef':
            if not hasattr(self, '_bydef'):
                self._bydef = collections.defaultdict(list)
                for x in self.ins.values():
                    self._bydef[x['def']].append(x['id'])
            got = self._bydef.get(v[0], [])
            if len(got) == 1:
                return 'fn ' + full(got[0])
            if statics is not None:
                statics.append(f'a fn item the dump cannot name ({self.tyname(t)}, {len(got)} instances of its def)')
            return 'fn ?'
        return self.tyname(t)

    def body_digest(self, iid, full):
        """A digest of the instance's MIR with every dump-global id replaced by a name (types, fn items, spans as
        file:line; const, def and alloc ids dropped). Locals and blocks are numbered within the body, so they are
        already deterministic. Edits elsewhere in the workspace do not move it; any change inside the body does."""
        i = self.ins[iid]
        b = i.get('body')
        statics = []
        if not b:
            sig = [self.canon_ty(t, full, statics) for t in i['fn_sig']['inputs_and_output']]
            return hashlib.sha256(json.dumps(['bodyless', full(iid), sig]).encode()).hexdigest()[:16], statics
        ty = lambda t: self.canon_ty(t, full, statics) if isinstance(t, int) else t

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
                        out[kk] = [[p[0], self.canon_alloc(p[1], full, statics)] for p in (x.get('ptrs') or [])]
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
        return hashlib.sha256(json.dumps(canon, sort_keys=True).encode()).hexdigest()[:16], statics

    def site_ptr_types(self, iid):
        """What an instance's indirect sites call through: the fn-pointer type of a call through a pointer, `dyn` for a
        dyn call or drop, and for a body-less instance every fn pointer or dyn its arguments carry."""
        i = self.ins[iid]
        b = i.get('body')
        if not b:
            out = set()
            for t in i['fn_sig']['inputs_and_output'][:-1]:
                out |= self.ptr_types(t, True)
            return out
        out = set()
        for n in self.normal(iid):
            k = b['blocks'][n]['terminator']['kind']
            if isinstance(k, dict) and 'Call' in k:
                f = k['Call']['func']
                ft = f['Constant']['const_']['ty'] if 'Constant' in f else self.place_ty(b, next(iter(f.values())))
                row = self.calls.get(ft)
                if self.rigid(ft)[0] == 'FnPtr':
                    out.add(self.tyname(ft))
                elif row is None or row.get('resolved') is None:
                    out.add('unknown')
                elif kind_of(self.ins[row['resolved']]) == 'Virtual':
                    out.add('dyn')
            elif isinstance(k, dict) and 'Drop' in k:
                if self.rigid(self.place_ty(b, k['Drop']['place']))[0] == 'Dynamic':
                    out.add('dyn')
        return out

    def canon_alloc(self, aid, full, statics, depth=0):
        """An allocation by kind and content: Memory its bytes and its pointers (recursively), Function the fn's full
        instance name, VTable its type and trait arguments, TypeId its type. A Static is recorded in `statics`: the
        dump holds neither its path nor its contents, so a body that reads one cannot be pinned."""
        a = self.allocs.get(aid)
        if a is None or depth > 16:
            statics.append(f'alloc {aid} (not in the dump)')
            return 'unknown'
        k, v = next(iter(a.items()))
        if k == 'Memory':
            return ['mem', v.get('bytes'), v.get('align'), v.get('mutability'),
                    [[p[0], self.canon_alloc(p[1], full, statics, depth + 1)] for p in (v.get('provenance') or {}).get('ptrs', [])]]
        if k == 'Function':
            fid = v.get('def') if isinstance(v, dict) else None
            if fid in self.ins:
                return ['fn', full(fid)]
            statics.append(f'fn alloc {aid} (its instance is not in the dump)')
            return 'unknown'
        if k == 'VTable':
            ty_, tr = v[0], v[1]
            args = [self.canon_ty(g['Type'], full) if isinstance(g, dict) and 'Type' in g else g
                    for g in ((tr or {}).get('value', {}).get('generic_args', []) if isinstance(tr, dict) else [])]
            return ['vtable', self.canon_ty(ty_, full), args]
        if k == 'TypeId':
            return ['typeid', self.canon_ty(v.get('ty') if isinstance(v, dict) else v, full)]
        statics.append(f'a {k} allocation')
        return 'static'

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
        if tag == 'FnPtr':
            sig = v['value']
            io = sig['inputs_and_output']
            pre = ('unsafe ' if sig.get('safety') == 'Unsafe' else '') + \
                  ('' if sig.get('abi') == 'Rust' else f'extern {sig.get("abi")} ')
            return pre + 'fn(' + ', '.join(n(u) for u in io[:-1]) + ') -> ' + n(io[-1])
        if tag == 'Dynamic':
            return 'dyn'
        return (tag or 'ty').lower()

    def ptr_types(self, t, deep, seen=None):
        """The fn-pointer types (by name) and `dyn` a value of `t` carries (as has_ptr walks it)."""
        seen = set() if seen is None else seen
        if t in seen:
            return set()
        seen.add(t)
        tag, v = self.rigid(t)
        if tag == 'FnPtr':
            return {self.tyname(t)}
        if tag == 'Dynamic':
            return {'dyn'}
        sub = []
        if tag == 'Ref':
            sub = [v[1]]
        elif tag == 'RawPtr':
            sub = [v[0]]
        elif tag == 'Adt':
            sub = list(self.targs(v))
            if deep:
                a = self.adts.get(t)
                if a is None:
                    return {'unknown'}
                sub += [u for var in a['variants'] for u in var['fields']]
        elif tag == 'Tuple':
            sub = list(v)
        elif tag in ('Array', 'Pat'):
            sub = [v[0]]
        elif tag == 'Slice':
            sub = [v]
        elif tag == 'Closure' and deep:
            sub = list(self.targs(v))
        out = set()
        for u in sub:
            out |= self.ptr_types(u, deep, seen)
        return out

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


MANGLED = re.compile(r'^(_ZN|_R)')
RLIB_ALLOW = re.compile(r'^(anon\.[0-9a-f]+\.\d+(\.llvm\.\d+)?|DW\.ref\.rust_eh_personality)$')
EXE_ALLOW = {'main', '_start', 'rust_eh_personality'}


def nm_globals(path):
    import subprocess
    r = subprocess.run(['nm', '--defined-only', path], capture_output=True, text=True)
    if r.returncode != 0:
        raise Fail(f'nm {path} failed: {r.stderr.strip()[:200]}')
    out = []
    for l in r.stdout.splitlines():
        c = l.split()
        if len(c) >= 3 and len(c[-2]) == 1:
            out.append((c[-2], c[-1]))
    return out


def nm_lines(path, *flags):
    import subprocess
    r = subprocess.run(['nm', '--defined-only'] + list(flags) + [path], capture_output=True, text=True)
    if r.returncode != 0:
        raise Fail(f'nm {path} failed: {r.stderr.strip()[:200]}')
    return r.stdout.splitlines()


def dep_info(files, root):
    """The source files rustc read for each artifact in `files`, from the dep-info (.d) beside it (matched by inode,
    since cargo hard-links the uplifted artifact). None for an artifact with no .d."""
    dirs = {os.path.dirname(f) for f in files} | {os.path.join(os.path.dirname(f), 'deps') for f in files}
    by_ino = {}
    for dd in dirs:
        if not os.path.isdir(dd):
            continue
        for fn in os.listdir(dd):
            if not fn.endswith('.d'):
                continue
            rules = {}
            for l in open(os.path.join(dd, fn), encoding='utf-8', errors='replace'):
                if ':' in l and not l.startswith('#'):
                    t, _, deps = l.partition(': ')
                    rules[t.strip()] = deps.split()
            for t, deps in rules.items():
                if os.path.exists(t) and not t.endswith('.d'):
                    by_ino.setdefault(os.stat(t).st_ino, set()).update(deps)
    out = {}
    for f in files:
        got = by_ino.get(os.stat(f).st_ino) if os.path.exists(f) else None
        out[f] = None if got is None else {os.path.normpath(os.path.join(root, x)) for x in got}
    return out


def bin_check(path, root, cat):
    """The backstop for link-time symbol binding, independent of how the source spells it, and the source list.
    `path` holds the JSON messages of the release build verify.sh tests (`cargo build --release
    --message-format=json`). Returns every file rustc read for a workspace artifact (its dep-info), for the source
    rules. Fails on:
    - a workspace artifact other than an rlib or an executable (dylib, cdylib, staticlib), or one with no dep-info;
    - a dep-info file outside the tree, or untracked (ROOT a git checkout);
    - a global symbol in a workspace rlib or executable that is unmangled (main, _start, rust_eh_personality and the
      compiler's anon/DW.ref symbols aside), or that demangles to no path of std, core, alloc or a workspace crate;
    - a workspace fn named __rdl_* or __rust_*;
    - an executable whose __rust_alloc, __rust_dealloc, __rust_realloc or __rust_alloc_zeroed shim is anything but one
      jump to std's __rdl_* of the same name (a #[global_allocator] replaces them)."""
    import subprocess
    arts = []
    try:
        for l in open(path, encoding='utf-8'):
            if l.startswith('{'):
                m = json.loads(l)
                if m.get('reason') == 'compiler-artifact':
                    arts.append(m)
    except (OSError, ValueError) as e:
        raise Fail(f'cannot read the build messages {path}: {e}')
    crates = os.path.normpath(os.path.join(root, 'crates')) + os.sep
    ws_arts = [m for m in arts if os.path.normpath(m['target']['src_path']).startswith(crates)]
    if not ws_arts:
        raise Fail(f'{path}: no workspace artifact (the build messages are of another tree)')
    ws_names = {m['target']['name'].replace('-', '_') for m in ws_arts}
    # the crates a mangled symbol may belong to: the build's own (workspace and dependencies) and the sysroot's
    known = {m['target']['name'].replace('-', '_') for m in arts} | {'core', 'alloc', 'std'}
    r = subprocess.run(['rustc', '--print', 'sysroot'], capture_output=True, text=True, cwd=root)
    if r.returncode != 0:
        raise Fail('rustc --print sysroot failed')
    for dp, _, fs in os.walk(os.path.join(r.stdout.strip(), 'lib', 'rustlib')):
        known |= {re.sub(r'^lib|-[0-9a-f]+\.rlib$', '', x) for x in fs if x.endswith('.rlib')}
    tracked = None
    if os.path.exists(os.path.join(root, '.git')):
        r = subprocess.run(['git', '-C', root, 'ls-files', '-z'], capture_output=True, text=True)
        if r.returncode != 0:
            raise Fail(f'git ls-files failed in {root}')
        tracked = {os.path.normpath(os.path.join(root, x)) for x in r.stdout.split('\0') if x}
    files = []
    for m in ws_arts:
        bad = [k for k in m['target']['kind'] if k not in ('lib', 'rlib', 'bin')]
        if bad:
            R.close('bin-kind', cat, f'{m["target"]["name"]}: a {"/".join(bad)} target (only rlibs and executables '
                                     f'are examined)')
        files += [f for f in m['filenames'] if f.endswith('.rlib')] + ([m['executable']] if m.get('executable') else [])
    srcs = set()
    for f, deps in dep_info(files, root).items():
        if deps is None:
            R.close('dep-src', cat, f'{os.path.basename(f)} has no dep-info: what rustc read is unknown')
            continue
        for x in sorted(deps):
            inroot = (x + os.sep).startswith(os.path.normpath(root) + os.sep)
            if not inroot or (tracked is not None and x not in tracked):
                R.close('dep-src', cat, f'{os.path.basename(f)} reads {x}, outside the tree or untracked')
            elif x.endswith('.rs'):
                srcs.add(x)
    for f in files:
        raw = nm_lines(f)
        dem = nm_lines(f, '-C')
        if len(raw) != len(dem):
            raise Fail(f'nm {f}: demangled and raw listings differ in length')
        exe = not f.endswith('.rlib')
        for r_, d_ in zip(raw, dem):
            rc, dc = r_.split(None, 2), d_.split(None, 2)
            if len(rc) < 3 or len(rc[1]) != 1:
                continue
            typ, sym, name = rc[1], rc[2], dc[2] if len(dc) == 3 else rc[2]
            seg = re.sub(r'.*::', '', re.sub(r'<.*', '', name))
            if (seg.startswith('__rdl_') or seg.startswith('__rust_')) and name.split('::')[0].lstrip('<') in ws_names:
                R.close('bin-symbols', cat, f'{os.path.basename(f)} defines `{name}`: a workspace fn named like '
                                            f'std\'s allocator shims')
            if not typ.isupper():
                continue
            if not MANGLED.match(sym):
                if not ((exe and sym in EXE_ALLOW) or RLIB_ALLOW.match(sym)):
                    R.close('bin-symbols', cat, f'{os.path.basename(f)} exports `{sym}` unmangled')
            elif MANGLED.match(name) or not (re.search(r'([A-Za-z_]\w*)::', name) and
                                              re.search(r'([A-Za-z_]\w*)::', name).group(1) in known | {'__rustc'}
                                              or re.match(r'^<(str|\[|[iu](8|16|32|64|128|size)\b|f(32|64)\b|bool|char)',
                                                          name)):
                R.close('bin-symbols', cat, f'{os.path.basename(f)} exports `{sym}` (`{name}`): not a path of std, '
                                            f'core, alloc or a workspace crate')
        if exe:
            sized = {}
            for l in nm_lines(f, '-C', '-S'):
                c = l.split(None, 3)
                if len(c) == 4:
                    sized[c[3]] = (int(c[0], 16), int(c[1], 16))
            for k in ('alloc', 'dealloc', 'realloc', 'alloc_zeroed'):
                shim = sized.get(f'__rustc::__rust_{k}')
                if shim is None:
                    if k in ('alloc', 'dealloc'):
                        R.close('bin-alloc', cat, f'{os.path.basename(f)} has no __rustc::__rust_{k} shim')
                    continue
                r = subprocess.run(['objdump', '-d', '--no-show-raw-insn', '-C', f'--start-address={shim[0]:#x}',
                                    f'--stop-address={shim[0] + shim[1]:#x}', f], capture_output=True, text=True)
                ins = [l.split('\t', 1)[1].strip() for l in r.stdout.splitlines()
                       if re.match(r'^\s+[0-9a-f]+:\t', l) and '\t' in l]
                if r.returncode != 0 or len(ins) != 1 or \
                        not re.fullmatch(r'jmp\s+[0-9a-f]+ <__rustc::__rdl_%s>' % k, ins[0]):
                    if R.on('bin-alloc'):
                        R.close('bin-alloc', cat, f'{os.path.basename(f)}: __rustc::__rust_{k} is {ins}, not one jump '
                                                  f'to std\'s __rustc::__rdl_{k} (a #[global_allocator] replaces it)')
    return srcs


def _constants(st):
    """The types of the constants a statement uses."""
    out = []

    def w(v):
        if isinstance(v, dict):
            if 'const_' in v and isinstance(v['const_'], dict) and 'ty' in v['const_']:
                out.append(v['const_']['ty'])
            for x in v.values():
                w(x)
        elif isinstance(v, list):
            for x in v:
                w(x)
    w(st['kind'])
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
                   '--old-loops', '--std-digest', '--bin') and i + 1 < len(argv):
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


def event_loops(dd, ws, targets, skip, rule_on):
    """(instance, callee, file:line) for each loop outside `skip` that calls a target or something that reaches one: a
    natural loop (normal blocks) whose blocks call it, or a call into non-workspace code whose closure loops and
    re-enters code that reaches it (an iterating std fn). Over every workspace instance with a body in dump `dd`."""
    isw = lambda i: dd.ins[i]['krate'] in ws
    memo = {}

    def reaches(i):
        if i in memo:
            return memo[i]
        seen, wk, hit = {i}, [i], False
        while wk and not hit:
            x = wk.pop()
            if dd.ins[x]['key'] in targets:
                hit = True
                break
            if not dd.ins[x].get('body'):
                continue
            for e in dd.edges(x):
                if e[1] is not None and e[1] not in seen:
                    seen.add(e[1])
                    wk.append(e[1])
        memo[i] = hit
        return hit

    def loops_in(x):
        b = dd.ins[x]['body']['blocks']
        preds = collections.defaultdict(set)
        for n in dd.normal(x):
            for t, uw in dd.succ(b[n]['terminator']):
                if not uw:
                    preds[t].add(n)
        out = set()
        for s_, h in dd.back_edges(x):
            body, wk = {h, s_}, [s_]
            while wk:
                y = wk.pop()
                for q in preds[y]:
                    if q not in body:
                        body.add(q)
                        wk.append(q)
            out |= body
        return out
    found = []
    for i, x in dd.ins.items():
        if not isw(i) or not x.get('body') or x['key'] in skip:
            continue
        lb = loops_in(i) if dd.back_edges(i) else set()
        for kind, c, n, sp, _ in dd.edges(i):
            if c is None:
                continue
            ck = dd.ins[c]['key']
            if n in lb and (ck in targets or reaches(c)):
                found.append((norm(x['name']), ck, f'{sp[0]}:{sp[1]}'))
            elif not isw(c) and rule_on('event-loop-std') and reaches(c):
                # an iterating non-workspace callee whose closure reaches a target
                sn, wk, loopy = {c}, [c], False
                while wk:
                    y = wk.pop()
                    if isw(y) or not dd.ins[y].get('body'):
                        continue
                    loopy = loopy or bool(dd.back_edges(y))
                    for e in dd.edges(y):
                        if e[1] is not None and e[1] not in sn:
                            sn.add(e[1])
                            wk.append(e[1])
                if loopy:
                    found.append((norm(x['name']), ck, f'{sp[0]}:{sp[1]}'))
    return found


def main_walk(bd, ws, main_id, run_key, done, std, allowed, wrappers, viol, vwhere, loops, main_keys, listing, fn):
    """The binary's main, walked like run's subtree: every instance it reaches outside run's subtree (run is not
    entered; instances the lib walk already classed are not classed again) gets the same classes and loop count, and its
    violations and loops join the ledgers' current sets (their keys in `main_keys`: owner `startup` may hold them). An
    indirect call reached here is allowed only if the lib walk reached and checked the same allowed instance (its pins
    are checked there)."""
    isw = lambda i: bd.ins[i]['krate'] in ws
    nm = lambda i: norm(bd.ins[i]['name'])
    full = lambda i: normkey(nm(i))
    seen, wk, E = {main_id}, [main_id], {}
    while wk:
        i = wk.pop()
        x = bd.ins[i]
        if not x.get('body') or x['key'] == run_key or (isw(i) and nm(i) in done):
            continue
        E[i] = bd.edges(i)
        for e in E[i]:
            if e[1] is not None and e[1] not in seen:
                seen.add(e[1])
                wk.append(e[1])
    unseen = set()
    for i in seen:
        x = bd.ins[i]
        if isw(i):
            if not x.get('body') and x['key'] != run_key:
                R.close('bodyless-ws', 'workspace instances without a body', f'{fn}: {nm(i)}')
            for k, c, blk, sp, extra in E.get(i, []):
                if k == 'Unresolved':
                    R.close('unresolved', 'unresolved calls', f'{fn}: {nm(i)} {sp[0]}:{sp[1]}: {extra}')
        else:
            if any(e[0] == 'Unresolved' for e in E.get(i, [])) or (
                    not x.get('body') and x['key'] not in INTRINSIC_NOCALL and
                    any(bd.has_ptr(t, deep=True) for t in x['fn_sig']['inputs_and_output'][:-1])):
                if full(i) not in allowed:
                    unseen.add(i)
            if not x.get('body') and std.get(x['key']) is None:
                R.close('bodyless-std', 'body-less non-workspace keys not in the std table', x['key'])
                listing.append(f'bodyless\t{x["key"]}\tUNCLASSIFIED\t(from main)')
    memo = {}

    def closure(c):
        if c in memo:
            return memo[c]
        reent, glue, loopy, ind, sn, w2 = set(), set(), False, set(), {c}, [c]
        while w2:
            y = w2.pop()
            yi = bd.ins[y]
            if yi['key'] == 'std::ptr::drop_glue' and kind_of(yi) == 'Shim':
                cl = bd.drop_class(bd.deref(yi['fn_sig']['inputs_and_output'][0]))
                if cl:
                    glue.add(cl)
            if y in unseen:
                ind.add(y)
            if y not in E:
                continue
            loopy = loopy or bool(bd.back_edges(y))
            for e in E[y]:
                z = e[1]
                if z is None:
                    continue
                if isw(z):
                    reent.add(z)
                elif z not in sn:
                    sn.add(z)
                    w2.append(z)
        memo[c] = (reent, glue, loopy, ind)
        return memo[c]
    for i in sorted(seen):
        x = bd.ins[i]
        if not isw(i) or i not in E:
            continue
        sites, stdl = collections.defaultdict(list), 0
        for kind, c, n, sp, extra in E[i]:
            at = f'{sp[0]}:{sp[1]}'
            if kind == 'Drop':
                cls_ = {bd.drop_class(extra)} | closure(c)[1]
                if closure(c)[3]:
                    cls_.add('INDIRECT')
                for cl in cls_ - {None}:
                    sites[(f'drop {bd.tyname(extra)}', cl)].append(at)
            elif kind == 'Call' and not isw(c) and kind_of(bd.ins[c]) != 'Virtual':
                ci = bd.ins[c]
                cls = std.get(ci['key'])
                if cls is None:
                    R.close('unclassified', 'unclassified std keys', ci['key'])
                    listing.append(f'unclassified\t{ci["key"]}\t{nm(i)}\t{at}\t(from main)')
                    continue
                last = re.sub(r'.*::', '', ci['key'])
                sig = ci['fn_sig']['inputs_and_output'][:-1]
                if last in CLONE_NAMES and any(bd.recursive(bd.deref(t)) for t in sig):
                    cls = 'RCLONE'
                elif cls == 'LDROP':
                    t0 = bd.deref(sig[0]) if sig else None
                    tag, v = bd.rigid(t0) if t0 is not None else (None, None)
                    el = bd.targs(v)[0] if tag == 'Adt' and bd.adt_name(t0) == 'std::vec::Vec' and bd.targs(v) else None
                    cls = 'LDROP' if el is None else ('DROP' if bd.recursive(el) else ('LDROP' if bd.needs_drop(el) else 'O1'))
                reent, glue, loopy, ind = closure(c)
                for cl in {cls} | glue | ({'INDIRECT'} if ind else set()):
                    sites[(ci['key'], cl)].append(at)
                if reent and loopy:
                    stdl += 1
        path = bd.defname.get(i, nm(i))
        for (callee, cl), at in sorted(sites.items()):
            ok = cl in ('O1', 'COPY', 'LINEAR', 'LDROP') or (cl, path) in wrappers
            for w in at:
                listing.append(f'site\t{w}\t{nm(i)}\t{callee}\t{cl}\t{"ok" if ok else "VIOLATION (from main)"}')
            if not ok:
                k = (nm(i), callee, cl)
                viol[k] += len(at)
                vwhere[k] += at
                main_keys.add(k)
        n = len(bd.back_edges(i)) + stdl + (1 if any(e[1] == i for e in E[i]) else 0)
        if n:
            loops[nm(i)] = loops.get(nm(i), 0) + n
            main_keys.add((nm(i),))
            listing.append(f'loop\t{nm(i)}\t{n}\t(from main)\tLOOP')


def run(opts):
    root = os.path.abspath(opts['--src'])
    if '--bin' not in opts and '--std-digest' not in opts and R.on('bin-required'):
        raise Fail('--bin is required (the release build\'s JSON messages): without it the source list, the binary '
                   'backstop and the allocator check do not run; only the demos (with --std-digest) may omit it')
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
            if m and re.fullmatch(r'targets: \S.*', tg) and not tg.startswith('targets: none-from-dump:'):
                R.fail('indirect-form', f'{opts["--std"]}:{n}: an allowance cannot list targets: the dump shows only '
                                        f'direct calls, never an indirect call\'s targets; write `targets: '
                                        f'none-from-dump: <the reviewed claim>`: {l!r}')
                continue
            if not m or not re.fullmatch(r'targets: none-from-dump: \S.*', tg):
                raise Fail(f'{opts["--std"]}:{n}: an allowance is `INDIRECT INSTANCE | targets: none-from-dump: <what '
                           f'the indirect call reaches, and why: a reviewed claim, since the dump cannot show an '
                           f'indirect call\'s targets> | pin HEX16 body HEX16` (INSTANCE the full instance name): {l!r}')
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

    # ---- source rules: names banned as tokens over every file rustc read (dep-info, via --bin) plus every workspace src
    # file and #[path]/include! target; the manifests and any .cargo/config in the tree
    f4 = 'panic catchers or workspace Drop impls (an unwind could run cleanup per input call)'
    lk = 'link-time symbol bindings or unstable features in workspace src (code reached by symbol, not by a call)'
    ak = ('asynchronous entry registrations in workspace src (a signal, thread, timer, fork or exit handler runs with no '
          'call path from an input root)')
    pk = ('source or build the rules cannot read (#[path]/include!, dep-info, build.rs, proc-macro, cargo config, '
          'renames, foreign blocks, libc aliases, asm, transmute)')
    tracked = None
    if os.path.isdir(os.path.join(root, '.git')) or os.path.isfile(os.path.join(root, '.git')):
        import subprocess
        r = subprocess.run(['git', '-C', root, 'ls-files', '-z'], capture_output=True, text=True)
        if r.returncode != 0:
            raise Fail(f'git ls-files failed in {root}')
        tracked = {os.path.normpath(os.path.join(root, x)) for x in r.stdout.split('\0') if x}
    for c, cdir in sorted(wsc.items()):
        ct = open(os.path.join(cdir, 'Cargo.toml'), encoding='utf-8').read()
        if os.path.exists(os.path.join(cdir, 'build.rs')) or re.search(r'(?m)^\s*build\s*=', ct):
            R.close('build-src', pk, f'{os.path.relpath(cdir, root)}: a build script')
        if re.search(r'(?m)^\s*proc-macro\s*=\s*true', ct):
            R.close('build-src', pk, f'{os.path.relpath(cdir, root)}: a proc-macro crate')
    # the build's own configuration: a dependency renamed (`package =`, which hides its name from the libc rule), a
    # crate-type, a [target.*] table or rustflags/linker key in a workspace manifest, or a .cargo/config anywhere in the
    # tree (link-args, a linker script) fail
    manifests = [os.path.join(root, 'Cargo.toml')] + [os.path.join(cdir, 'Cargo.toml') for cdir in wsc.values()]
    for mf in manifests:
        if not os.path.isfile(mf):
            continue
        t = open(mf, encoding='utf-8').read()
        for m in re.finditer(r'(?m)^.*\bpackage\s*=.*$|^\s*crate-type\s*=.*$|^\s*\[\s*(target|patch|replace)\b.*$|'
                             r'^\s*(rustflags|linker|rustc-link-arg\w*)\s*=.*$', t):
            if R.on('cargo-src'):
                R.close('cargo-src', pk, f'{os.path.relpath(mf, root)}:{t.count(chr(10), 0, m.start()) + 1} '
                                         f'`{m.group(0).strip()}`')
    for dp, dn, fs in os.walk(root):
        dn[:] = [x for x in dn if not (dp == root and x in ('target', '.git'))]
        if os.path.basename(dp) == '.cargo':
            for fn in fs:
                if fn.startswith('config'):
                    R.close('cargo-src', pk, f'{os.path.relpath(os.path.join(dp, fn), root)}: a cargo config')
    queue = [f for c, cdir in sorted(wsc.items()) for f in rs_files(os.path.join(cdir, 'src'))]
    if '--bin' in opts:
        got_ = bin_check(opts['--bin'], root, lk)  # what rustc read, from the release build's dep-info
        if R.on('dep-read'):
            queue += sorted(got_)
    read_ = set()
    while queue:
        f = os.path.normpath(queue.pop(0))
        if f in read_:
            continue
        read_.add(f)
        raw = open(f, encoding='utf-8', errors='replace').read()
        s = acc.strip(raw)
        at = lambda m: f'{os.path.relpath(f, root)}:{s.count(chr(10), 0, m.start()) + 1} `{" ".join(m.group(0).split())}`'
        for rx, rule, cat in ((F4_SRC, 'f4-src', f4), (LINK_SRC, 'link-src', lk), (FEATURE_SRC, 'feature-src', lk),
                              (ASYNC_SRC, 'async-src', ak), (FOREIGN_SRC, 'foreign-src', pk), (ASM_SRC, 'asm-src', pk),
                              (TRANSMUTE_SRC, 'transmute-src', pk)):
            for m in rx.finditer(s):
                R.close(rule, cat, at(m))
        for m in re.finditer(r'\blibc\b', s):
            q = re.match(r'libc\s*::\s*(\w+)', s[m.start():])
            if (q is None or q.group(1) not in LIBC_ALLOW) and R.on('libc-src'):
                R.close('libc-src', pk, at(m) + ' (every libc item is a `libc::NAME` path with NAME in LIBC_ALLOW)')
        for m in re.finditer(r'#\s*\[\s*path\b|\binclude(?:_str|_bytes)?\s*!', s):
            lit = re.match(r'#\s*\[\s*path\s*=\s*"([^"\\]*)"\s*\]|include(?:_str|_bytes)?\s*!\s*[(\[{]\s*"([^"\\]*)"\s*[)\]}]',
                           raw[m.start():])
            tgt = None
            if lit:
                tgt = os.path.normpath(os.path.join(os.path.dirname(f), lit.group(1) or lit.group(2)))
            inroot = tgt is not None and (tgt + os.sep).startswith(os.path.normpath(root) + os.sep)
            if tgt is None or not inroot or not os.path.isfile(tgt) or (tracked is not None and tgt not in tracked):
                R.close('path-src', pk, at(m) + ' (not a string literal naming a tracked file inside the tree)')
            elif R.on('path-src'):
                queue.append(tgt)
    # every dump: DIR/mir-*.json and a binary's own dump in DIR/bin/ (input-cost.sh dumps the server binary there, so
    # main.rs meets the dump-side rules like the lib)
    dumps = sorted(fn for fn in os.listdir(opts['--dump']) if fn.startswith('mir-') and fn.endswith('.json'))
    if os.path.isdir(os.path.join(opts['--dump'], 'bin')):
        dumps += sorted(os.path.join('bin', fn) for fn in os.listdir(os.path.join(opts['--dump'], 'bin'))
                        if fn.startswith('mir-') and fn.endswith('.json'))
    for fn in dumps:
        text = open(os.path.join(opts['--dump'], fn), encoding='utf-8').read()
        for m in F4_KEY.finditer(text):
            k = m.group(1)
            if k.startswith('<') and not re.match(r'<(%s)::' % '|'.join(map(re.escape, sorted(ws))), k):
                continue  # a std type's own Drop impl
            R.close('f4-dump', f4, f'{fn}: {k}')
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
    unallowed, erased, allowed_checked = set(), {}, set()
    wsname = re.compile(r'(?<![\w:])(%s)::|\{closure@crates/' % '|'.join(map(re.escape, sorted(ws))))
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
        # the body pin covers the instance and every non-workspace instance its body reaches (std or registry code:
        # workspace edits never move it), each canonicalized; any of them reading a static or naming a fn item the
        # dump cannot name fails the allowance
        parts, statics, sn, wk = [], [], {i}, [i]
        while wk:
            x = wk.pop()
            dg, st_ = d.body_digest(x, full)
            parts.append((full(x), dg))
            statics += [f'{full(x)}: {z}' for z in st_]
            for e in (E.get(x, []) if R.on('indirect-callees') else []):
                if e[1] is not None and not isws(e[1]) and e[1] not in sn:
                    sn.add(e[1])
                    wk.append(e[1])
        body = hashlib.sha256(json.dumps(sorted(parts)).encode()).hexdigest()[:16]
        if a is not None:
            targets, want, ln, wbody = a
            if statics and R.on('indirect-static'):
                R.fail('indirect-static', f'{opts["--std"]}:{ln}: INDIRECT {fn_} reads {"; ".join(sorted(set(statics)))}: '
                                          f'the dump shows neither a static\'s path nor its contents, so the body '
                                          f'cannot be pinned and no allowance covers it')
            # erasure: what the indirect sites call through; a workspace value erased into that type anywhere in the
            # dumps (startup included) could be what they call. A diverging instance (a panic) is exempt: it runs once,
            # at exit (F4).
            if fn_ not in PANIC_EXEMPT or not R.on('panic-exempt-name'):
                erased.setdefault(i, (fn_, ln, d.site_ptr_types(i)))
            if want != pin:
                R.fail('indirect-pin', f'{opts["--std"]}:{ln}: the pin of INDIRECT {fn_} is {want}, but its indirect '
                                       f'sites and callees now give {pin} (re-review the allowance, then set the pin): '
                                       f'{"; ".join(sorted(set(whys)))}')
            if wbody != body and R.on('indirect-body'):
                R.fail('indirect-body', f'{opts["--std"]}:{ln}: the body of INDIRECT {fn_} has digest {body}, not '
                                        f'{wbody}: its code changed (re-review the allowance, then set the body pin)')
            listing.append(f'indirect-allowed\t{fn_}\t{"; ".join(sorted(set(whys)))}\tpin {pin} body {body}\t{targets}')
            allowed_checked.add(fn_)
        else:
            unallowed.add(i)
            listing.append(f'indirect\t{fn_}\t{"; ".join(sorted(set(whys)))}\tpin {pin} body {body}')

    if erased and R.on('indirect-erasure'):
        want_ = set().union(*(v[2] for v in erased.values()))
        for fn in dumps:
            dd = d if fn == f'mir-{shell}.json' else Dump(os.path.join(opts['--dump'], fn))
            dd.ws_crates = ws
            for x in dd.ins.values():
                if not x.get('body') or not (x['krate'] in ws or wsname.search(x['name'])):
                    continue
                for n_, blk in enumerate(x['body']['blocks']):
                    for st in blk['statements'] + [blk['terminator']]:  # a constant can sit in a call's arguments
                        k = st['kind']
                        got = set()
                        if isinstance(k, dict) and 'Assign' in k and isinstance(k['Assign'][1], dict):
                            rv = k['Assign'][1]
                            if 'Cast' in rv:
                                # any cast kind (Reify, ClosureFnPointer, Unsize, Transmute, PtrToPtr, ..): what it
                                # makes or what it takes, through fields and unions
                                got = dd.ptr_types(rv['Cast'][2], True)
                                try:
                                    got |= dd.ptr_types(dd.op_ty(x['body'], rv['Cast'][1]), True)
                                except Fail:
                                    got.add('unknown')
                        for c_ in _constants(st):
                            got |= dd.ptr_types(c_, True)
                        for f_, ln_, sig in erased.values():
                            hit = got & (sig | {'unknown'}) if sig else set()
                            if 'unknown' in sig:
                                hit = got
                            if hit:
                                R.fail('indirect-erasure', f'{opts["--std"]}:{ln_}: INDIRECT {f_} calls through '
                                                           f'{sorted(sig)}, and {norm(x["name"])} ({fn}) makes a value '
                                                           f'of that type ({sorted(hit)}): it could be what the allowed '
                                                           f'site calls')

    # ---- body-less instances, a dump per workspace crate
    dumped = {fn[4:-5] for fn in dumps if os.sep not in fn}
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

    # ---- one event loop: run's. No other loop (in the lib, startup included, or in the server binary from its main)
    # may call run, a root or Server::new, directly or through anything that reaches them; and the binary's main must
    # reach run. The binary's dump (DIR/bin) is walked from main for both.
    targets = set(roots) | {f'{shell}::run', f'{shell}::Server::new'}
    main_keys = set()  # ledger keys found only by the walk from the binary's main (startup code)
    if R.on('event-loop'):
        for who, ck, at in event_loops(d, ws, targets, {f'{shell}::run'}, R.on):
            R.close('event-loop', f'event loops outside {shell}::run (a loop around run, a root or Server::new)',
                    f'{who} -> {ck} at {at}')
    for fn in [x for x in dumps if x.startswith('bin' + os.sep)]:
        bd = Dump(os.path.join(opts['--dump'], fn))
        bws = ws | {bd.crate}
        bd.ws_crates = bws
        mains = [i for i, x in bd.ins.items() if x['key'] == f'{bd.crate}::main' and x.get('body')]
        if len(mains) != 1:
            R.fail('main-run', f'{fn}: {len(mains)} `main` instances with a body (want 1)')
            continue
        seen_, wk_ = {mains[0]}, [mains[0]]
        while wk_:
            y = wk_.pop()
            if not bd.ins[y].get('body'):
                continue
            for e in bd.edges(y):
                if e[1] is not None and e[1] not in seen_:
                    seen_.add(e[1])
                    wk_.append(e[1])
        if not any(bd.ins[y]['key'] == f'{shell}::run' for y in seen_):
            R.fail('main-run', f'{fn}: the binary\'s main does not reach {shell}::run (the gate\'s walk starts at run)')
        if R.on('event-loop'):
            for who, ck, at in event_loops(bd, bws, targets, {f'{shell}::run'}, R.on):
                R.close('event-loop', f'event loops outside {shell}::run (a loop around run, a root or Server::new)',
                        f'{fn}: {who} -> {ck} at {at}')
        if R.on('main-walk'):
            main_walk(bd, bws, mains[0], f'{shell}::run', {name(i) for i in wsi} | {name(run_id)}, std, allowed_checked,
                      wrappers, viol, vwhere, loops, main_keys, listing, fn)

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
            if owner == 'startup' and R.on('ledger-startup'):
                if k not in main_keys:
                    R.fail('ledger-startup', f'{path}:{ln}: owner `startup` is only for a site or loop the walk from '
                                             f'the binary\'s main reaches outside run\'s subtree: {tab.join(k)}')
            elif owner not in phases:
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
    same block's call to `Ghost::assume_new_fallback` or `Tracked::assume_new_fallback` (Verus's erased ghost and
    tracked closures; each body calls nothing). The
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
