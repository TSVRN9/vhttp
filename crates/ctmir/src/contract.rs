//! **What a Verus contract says of a run** (trusted statement; docs/x86/source.md). `meets(m, i, f)` is the one premise that
//! joins Verus to the MIR semantics: the body `insts[i]`, run by `sem_eff` on arguments that satisfy `f`'s `requires`, does
//! not panic or run into undefined behaviour, and returns what `f`'s `ensures` says. `f` is the exec function itself, so its
//! contract is read by Verus and not copied.
//!
//! `Repr` says how a value of a Verus type lies in memory. Its instances are part of the statement.
use crate::mir::*;
use crate::sem::{callee_of, inst_body, rigid, tfuel};
use crate::sem_eff::*;
use crate::sem_heap::apart;
use crate::sem_eff_agree::mem_ok;
use crate::sem_eff_ev::*;
use crate::sem_eff_run::*;
use crate::sem_eff_ty::*;
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// What a run starts from, and what it leaves: memory, and the exchanges with the kernel so far.
pub struct At { pub mem: Mem, pub io: Io }

/// Bytes of memory, by object and offset: `ex` those a value alone may reach, `sh` those it shares.
pub struct Foot { pub ex: ISet<(nat, nat)>, pub sh: ISet<(nat, nat)> }

pub open spec fn no_foot() -> Foot { Foot { ex: ISet::empty(), sh: ISet::empty() } }

pub open spec fn join(a: Foot, b: Foot) -> Foot { Foot { ex: a.ex.union(b.ex), sh: a.sh.union(b.sh) } }

/// Two values can be held at once: neither reaches what the other has alone.
pub open spec fn apart2(a: Foot, b: Foot) -> bool { a.ex.disjoint(b.ex) && a.ex.disjoint(b.sh) && a.sh.disjoint(b.ex) }

/// `n` bytes at `p`.
pub open spec fn span(p: PV, mem: Mem, n: nat) -> ISet<(nat, nat)> {
    match target(mem, p, n) { Some((id, off)) => ISet::new(|x: (nat, nat)| x.0 == id && off <= x.1 < off + n), None => ISet::empty() }
}

/// **How the values of a type lie in memory.**
pub trait Repr: Sized {
    /// The bytes `v.bs`, at type `v.ty`, and what they point to in `s`, are this value.
    spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool;

    /// `o` is this value, up to what the `final`s of its `&mut`s are.
    spec fn now(self, o: Self) -> bool;

    /// The memory it reaches.
    spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot;

    /// What the function may change through it (`&mut`) is, in `s`, what the value's `final` says.
    #[verifier::prophetic]
    spec fn left(self, m: MirCrate, s: At, v: EV) -> bool;
}

/// The arguments of a function, a tuple.
pub trait Args: Sized + core::marker::Tuple {
    spec fn all_hold(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool;

    spec fn all_now(self, o: Self) -> bool;

    spec fn apart(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool;

    /// The memory the arguments reach.
    spec fn reach(self, m: MirCrate, s: At, vs: Seq<EV>) -> Foot;

    #[verifier::prophetic]
    spec fn all_left(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool;
}

// ------------------------------------------------------------------ the premise

/// The environment never fails an allocation, and the address of a function is a word that is not null.
pub open spec fn gives(e: EEnv) -> bool {
    &&& forall|sh: Seq<crate::sem_heap::BShape>, n: nat, al: nat| (#[trigger] (e.heap)(sh, n, al)) is Some
    &&& forall|i: InstanceDef| 0 < (#[trigger] (e.func)(i)) <= u64::MAX
}

/// Every global of the dump that is memory can be read: none points to a `TypeId` or to a static whose value the dump lacks.
pub open spec fn globs_read(m: MirCrate, e: EEnv) -> bool { forall|k: int| 0 <= k < m.allocs@.len() && m.allocs@[k].alloc is Memory ==> (#[trigger] glob_mem(m, e).objs[k]).live }

/// Live objects lie apart, as those that `new_obj` makes.
pub open spec fn spread(mem: Mem) -> bool {
    forall|j: int, k: int| 0 <= j < k < mem.objs.len() && (#[trigger] mem.objs[j]).live && (#[trigger] mem.objs[k]).live && mem.objs[j].size > 0 && mem.objs[k].size > 0
        ==> apart(mem.objs[j].addr, mem.objs[j].size, mem.objs[k].addr, mem.objs[k].size)
}

pub open spec fn no_gd(bs: Seq<AB>) -> bool { forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) matches AB::By(_, Some(Prov::Obj { gd, .. })) ==> gd.len() == 0) }

/// No pointer in `vs`, or in memory past the globals, was projected through an enum. Asked under `EEnv::strict` only, where a pointer
/// whose record of an enum is not true is refused.
pub open spec fn bare(m: MirCrate, mem: Mem, vs: Seq<EV>) -> bool {
    &&& forall|j: int| 0 <= j < vs.len() ==> no_gd((#[trigger] vs[j]).bs)
    &&& forall|k: int| m.allocs@.len() <= k < mem.objs.len() ==> no_gd((#[trigger] mem.objs[k]).bytes)
}

/// Nothing in `f` is in a global that can be written, which the function may write by its name whatever its arguments are.
pub open spec fn off_statics(m: MirCrate, mem: Mem, f: Foot) -> bool {
    forall|x: (nat, nat)| (#[trigger] f.ex.contains(x) || #[trigger] f.sh.contains(x)) && x.0 < m.allocs@.len() && x.0 < mem.objs.len() ==> !mem.objs[x.0 as int].wr
}

/// The next step of `c` is `alloc`'s panic for a capacity or a layout that is too large, or for no memory: a panic function of `alloc`, or
/// `expect_failed` in the `Option::expect` that checks a `VecDeque`'s new length.
pub open spec fn gives_up(m: MirCrate, c: Cfg) -> bool {
    c.stk.len() > 0 && match inst_body(m, c.stk.last().inst) {
        Some(b) => c.stk.last().bb < b.blocks@.len() && match b.blocks@[c.stk.last().bb as int].terminator.kind {
            TerminatorKind::Call { func, .. } => match callee_of(m, func) {
                Some((j, _)) => j < m.insts@.len() && panics(m.insts@[j as int]) && (m.insts@[j as int].krate@ == b"alloc"@ || m.insts@[j as int].key@ == b"core::option::expect_failed"@ && c.stk.len() > 1 && new_len(m, c.stk[c.stk.len() - 2].inst)),
                None => false,
            },
            _ => false,
        },
        None => false,
    }
}

/// `insts[j]` adds to the length of a `VecDeque` and calls `expect("capacity overflow")` on the sum.
pub open spec fn new_len(m: MirCrate, j: nat) -> bool {
    j < m.insts@.len() && {
        let k = m.insts@[j as int].key@;
        k == b"alloc::collections::VecDeque::reserve"@ || k == b"alloc::collections::VecDeque::reserve_exact"@ || k == b"alloc::collections::VecDeque::append"@
            || k == b"alloc::collections::vec_deque::VecDeque::reserve"@ || k == b"alloc::collections::vec_deque::VecDeque::reserve_exact"@
            || k == b"alloc::collections::vec_deque::VecDeque::append"@
    }
}

/// The configuration whose step ends the run, if one of the next `n` does.
pub open spec fn last_cfg(m: MirCrate, e: EEnv, c: Cfg, n: nat) -> Option<Cfg>
    decreases n,
{
    if n == 0 { None } else { match step(m, e, c) { St::Go(c1) => last_cfg(m, e, c1, (n - 1) as nat), St::Halt(_) => Some(c) } }
}

/// The run of `insts[i]` ends because `alloc` gives up. vstd's contracts do not speak of it.
pub open spec fn no_memory(m: MirCrate, e: EEnv, i: nat, vs: Seq<EV>, s: At, n: nat) -> bool {
    match inst_body(m, i) {
        Some(b) => match enter(m, e, s.mem, i, b, vs, None, None) {
            Ok((m1, f)) => last_cfg(m, e, Cfg { mem: m1, stk: seq![f], io: s.io }, n) matches Some(c) && gives_up(m, c),
            Err(_) => false,
        },
        None => false,
    }
}

pub open spec fn ret_ty(m: MirCrate, i: nat) -> Ty { match inst_body(m, i) { Some(b) => if b.locals@.len() > 0 { b.locals@[0].ty } else { 0 }, None => 0 } }

/// The result `bs`, in what the run left, is one that `f`'s `ensures` allows on `a`, for some `final`s of `a`'s `&mut` arguments
/// that memory at the return bears out. They are chosen here and not given: where memory does not determine them (`&mut Ghost<T>`,
/// a `&mut` inside a `&mut`), which values they are is not known. A caller that does not write through a returned `&mut` sees
/// exactly what memory has at the return.
#[verifier::prophetic]
pub open spec fn returned<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, a: A, vs: Seq<EV>, s: At, bs: Seq<AB>) -> bool {
    exists|a2: A, r: R| a.all_now(a2) && a2.all_left(m, s, vs) && #[trigger] call_ensures(f, a2, r) && r.holds(m, s, EV { ty: ret_ty(m, i), bs })
}

/// `vs` has the number and the types of the parameters of `insts[i]`.
pub open spec fn typed(m: MirCrate, i: nat, vs: Seq<EV>) -> bool {
    inst_body(m, i) matches Some(b) && vs.len() == b.arg_count && vs.len() < b.locals@.len() && forall|j: int| 0 <= j < vs.len() ==> (#[trigger] vs[j]).ty == b.locals@[j + 1].ty
}

/// A call `f`'s contract speaks of: memory with the globals in it as the program starts with them, arguments that hold `a`, apart, and
/// satisfy `requires`.
pub open spec fn call_ok<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, s: At) -> bool {
    &&& typed(m, i, vs) && gives(e) && glob_ok(m, e) && globs_read(m, e)
    &&& mem_ok(m, e, s.mem) && spread(s.mem) && (e.strict ==> bare(m, s.mem, vs)) && off_statics(m, s.mem, a.reach(m, s, vs))
    &&& a.all_hold(m, s, vs) && a.apart(m, s, vs)
    &&& call_requires(f, a)
}

/// One run of `insts[i]`, `n` steps long.
#[verifier::prophetic]
pub open spec fn meets_at<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, e: EEnv, a: A, vs: Seq<EV>, s: At, n: nat) -> bool {
    call_ok(m, i, f, e, a, vs, s) ==> match eff_run(m, e, i, vs, s.mem, s.io, n) {
        EOut::Ret(bs, mem, io) => returned(m, i, f, a, vs, At { mem, io }, bs),
        EOut::Stop(Er::Ub(_), _) => false,
        EOut::Stop(Er::Panic, _) => no_memory(m, e, i, vs, s, n),
        // no address left, a construct without a meaning, a run that ended the process or has not ended
        _ => true,
    }
}

/// **The premise** (docs/x86/source.md §1): `insts[i]` is `f`, as its contract describes it. With `strict` it also says that
/// the aliasing checks find nothing, which is claimed of safe code only. It is of runs without `EEnv::num` (`mem_ok`).
#[verifier::prophetic]
pub open spec fn meets<A: Args, R: Repr, F: FnOnce<A, Output = R>>(m: MirCrate, i: nat, f: F, strict: bool) -> bool {
    forall|e: EEnv, a: A, vs: Seq<EV>, s: At, n: nat| (e.strict ==> strict) ==> #[trigger] meets_at(m, i, f, e, a, vs, s, n)
}

// ------------------------------------------------------------------ values without pointers

pub open spec fn int_at(m: MirCrate, v: EV, t: CTy, x: nat) -> bool { prim(m, v.ty) == Some(t) && v.bs == enc(x, pbytes(t), None) }

macro_rules! repr_int {
    ($($t:ty, $c:expr, $u:ty;)*) => { $( verus! {
impl Repr for $t {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { int_at(m, v, $c, (self as $u) as nat) }

    open spec fn now(self, o: Self) -> bool { self == o }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { no_foot() }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}
    } )* };
}

repr_int! {
    u8, CTy::U8, u8; u16, CTy::U16, u16; u32, CTy::U32, u32; u64, CTy::U64, u64; u128, CTy::U128, u128; usize, CTy::Usize, usize;
}

impl Repr for bool {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { int_at(m, v, CTy::Bool, if self { 1 } else { 0 }) }

    open spec fn now(self, o: Self) -> bool { self == o }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { no_foot() }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

/// A type of no bytes.
pub open spec fn empty_at(m: MirCrate, v: EV) -> bool { szal(m, v.ty) matches Some((n, _)) && n == 0 && v.bs.len() == 0 }

/// Named, since `tools/rfc_quantity.py` reads an `impl` by its type's name.
pub type Unit = ();

impl Repr for Unit {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { empty_at(m, v) }

    open spec fn now(self, o: Self) -> bool { self == o }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { no_foot() }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

/// Ghost code is erased: any ghost value is there.
impl<T> Repr for Ghost<T> {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { empty_at(m, v) }

    open spec fn now(self, o: Self) -> bool { self == o }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { no_foot() }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

// ------------------------------------------------------------------ pointers

/// The `n` bytes at `p`, aligned to `al`, in a live object.
pub open spec fn there(mem: Mem, p: PV, n: nat, al: nat) -> bool { p.addr > 0 && al > 0 && p.addr % al == 0 && (n > 0 ==> target(mem, p, n) is Some) }

pub open spec fn bytes_at(mem: Mem, p: PV, n: nat) -> Seq<AB> {
    match target(mem, p, n) { Some((id, off)) => part(mem.objs[id as int].bytes, off, n), None => seq![] }
}

/// The value of the sized type `q` at `p`.
pub open spec fn cell(m: MirCrate, mem: Mem, q: Ty, p: PV) -> EV { EV { ty: q, bs: match szal(m, q) { Some((n, _)) => bytes_at(mem, p, n), None => seq![] } } }

/// `v` is a thin pointer, a reference of mutability `mu` to a sized type: the type, and where it points.
pub open spec fn thin(m: MirCrate, v: EV, mu: Mutability) -> Option<(Ty, PV)> {
    match (rigid(m, v.ty), dec_pv(v.bs)) { (Some(RigidTy::Ref(_, q, k)), Some(p)) => if k == mu && szal(m, q) is Some && v.bs == enc_pv(p) { Some((q, p)) } else { None }, _ => None }
}

/// `p` can be a reference to `n` bytes that safe code holds: a `&mut` is not derived from a `&`, and nothing wrote what a `&`
/// refers to since it was made. Only `EEnv::strict` tells such a pointer from another. A reference to no bytes may come from
/// anywhere: `&mut []` is a pointer to a constant.
pub open spec fn fresh(mem: Mem, p: PV, n: nat, mu: Mutability) -> bool {
    &&& p.prov matches Some(Prov::Obj { id, .. }) ==> id < mem.objs.len() && mem.objs[id as int].live
    &&& n > 0 ==> (since_of(p) matches Some(t) ==> mu is Not && (target(mem, p, n) matches Some((id, off)) ==> unwritten(mem.log, t, id, off, n)))
}

/// The `n` bytes at `p` can be written.
pub open spec fn may_write(mem: Mem, p: PV, n: nat) -> bool { n > 0 ==> (target(mem, p, n) matches Some((id, _)) && mem.objs[id as int].wr) }

/// `v` refers to a value of a sized type that is there.
pub open spec fn refers(m: MirCrate, s: At, v: EV, mu: Mutability) -> bool {
    thin(m, v, mu) matches Some((q, p)) && there(s.mem, p, szal(m, q)->Some_0.0, szal(m, q)->Some_0.1) && fresh(s.mem, p, szal(m, q)->Some_0.0, mu)
}

pub open spec fn cell_foot<T: Repr>(x: T, m: MirCrate, s: At, v: EV, mu: Mutability) -> Foot {
    let (q, p) = thin(m, v, mu)->Some_0;
    let (own, f) = (span(p, s.mem, szal(m, q)->Some_0.0), x.foot(m, s, cell(m, s.mem, q, p)));
    if mu is Mut { Foot { ex: own.union(f.ex), sh: f.sh } } else { Foot { ex: ISet::empty(), sh: own.union(f.ex).union(f.sh) } }
}

impl<T: Repr> Repr for &T {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        refers(m, s, v, Mutability::Not) && { let (q, p) = thin(m, v, Mutability::Not)->Some_0; (*self).holds(m, s, cell(m, s.mem, q, p)) }
    }

    open spec fn now(self, o: Self) -> bool { (*self).now(*o) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { cell_foot(*self, m, s, v, Mutability::Not) }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

impl<T: Repr> Repr for &mut T {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        &&& refers(m, s, v, Mutability::Mut)
        &&& { let (q, p) = thin(m, v, Mutability::Mut)->Some_0; (*self).holds(m, s, cell(m, s.mem, q, p))
            && may_write(s.mem, p, szal(m, q)->Some_0.0)
            // what it refers to does not refer back to it
            && { let (own, f) = (span(p, s.mem, szal(m, q)->Some_0.0), (*self).foot(m, s, cell(m, s.mem, q, p))); own.disjoint(f.ex) && own.disjoint(f.sh) } }
    }

    open spec fn now(self, o: Self) -> bool { (*self).now(*o) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { cell_foot(*self, m, s, v, Mutability::Mut) }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool {
        refers(m, s, v, Mutability::Mut) && { let (q, p) = thin(m, v, Mutability::Mut)->Some_0; (*final(self)).holds(m, s, cell(m, s.mem, q, p)) }
    }
}

// ------------------------------------------------------------------ argument lists

impl Args for Unit {
    open spec fn all_hold(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { vs.len() == 0 }

    open spec fn all_now(self, o: Self) -> bool { true }

    open spec fn apart(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { true }

    open spec fn reach(self, m: MirCrate, s: At, vs: Seq<EV>) -> Foot { no_foot() }

    open spec fn all_left(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { true }
}

impl<A: Repr> Args for (A,) {
    open spec fn all_hold(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { vs.len() == 1 && self.0.holds(m, s, vs[0]) }

    open spec fn all_now(self, o: Self) -> bool { self.0.now(o.0) }

    open spec fn apart(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { true }

    open spec fn reach(self, m: MirCrate, s: At, vs: Seq<EV>) -> Foot { self.0.foot(m, s, vs[0]) }

    #[verifier::prophetic]
    open spec fn all_left(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { self.0.left(m, s, vs[0]) }
}

impl<A: Repr, B: Repr> Args for (A, B) {
    open spec fn all_hold(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { vs.len() == 2 && self.0.holds(m, s, vs[0]) && self.1.holds(m, s, vs[1]) }

    open spec fn all_now(self, o: Self) -> bool { self.0.now(o.0) && self.1.now(o.1) }

    open spec fn apart(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { apart2(self.0.foot(m, s, vs[0]), self.1.foot(m, s, vs[1])) }

    open spec fn reach(self, m: MirCrate, s: At, vs: Seq<EV>) -> Foot { join(self.0.foot(m, s, vs[0]), self.1.foot(m, s, vs[1])) }

    #[verifier::prophetic]
    open spec fn all_left(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { self.0.left(m, s, vs[0]) && self.1.left(m, s, vs[1]) }
}

} // verus!
