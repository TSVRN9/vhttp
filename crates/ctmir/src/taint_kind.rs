//! The secret-reach check's kind tables (verified against `k_closed`): beside the reach `t`, which is deep and
//! field-insensitive (a node is tainted when the local, or anything it points to, may hold a secret), these tables per
//! (fn, local), each counting only where `t` holds it (`kb`):
//! - `o`: a byte of the local's own storage that is no address may be secret;
//! - `p`, `p1`, `p2`: an address byte (a pointer, or a pointer's metadata) in its own storage, one dereference away, or
//!   further away may be secret (`kl`);
//! - `k`: a tag of an enum the local reaches (in its own storage, behind its pointers, or in memory a pun views as an
//!   enum) may be secret.
//!
//! The address bits are kept for two contexts, because std's buffer code is one instance for every element type: `p`, `p1`,
//! `p2` hold over every call of the fn, `q`, `q1`, `q2` over its clean calls, those whose arguments carry no secret address
//! in their own storage or one dereference away (`kcl`). A followed callee's result is read in its call's context; the flow
//! test and the heap model's terms are asked of the tables for every call.
//!
//! What a read of a place yields (`krd`) follows the place's type: no own byte that is no address when every byte of the
//! type is one (`addr_ty`), no address when the type holds no pointer (`ptr_free`), no tag when it reaches no enum
//! (`enum_free`). Read in the local's own storage (no `Deref`), its own bits; read behind a pointer, `t` (deep) for the
//! bytes that are no address and the address bit of that distance for the others. Read where the location depends on a
//! secret (`kld`: an address read on the way, each at its distance, or a tainted index), every kind. A buffer's length (`len_place`, spec D7) carries only its index locals, as in `t`.
//!
//! The rules, in every analysed fn (one with a body that is no manifest root):
//! - an assignment writes its rvalue's bits (`krv`) into its place (`kwrite`): into the place local's `o` when the place
//!   has no `Deref`, into its address bits at the place's distance (`klv`), into its tag bit always, and every bit when the place's location depends on a secret or when
//!   the write is a pun (`wpun`: the place lies inside a union, a type not known, or under a `Downcast`, so its bytes
//!   may be read back under another type) and any bit is set (`wv`; docs/rca/2026-12-08-taint-pun-write.md); a cast,
//!   a unary or binary op mixes its operands' own bytes into both own bits (`kbin`); a cast that may make or read an enum
//!   from other bytes (`pun`), a raw-pointer aggregate and an aggregate of a union take their operands' `t` as tags; a
//!   borrow's own bits are its place's location (`kld`), its tag bit its place local's, its address bits the place's one
//!   dereference further; a cast with a side that is not `thin` (`apun`: other bytes may be read as an address behind the
//!   pointer, or written over one) takes `t` for the addresses behind it; a `Discriminant` is secret when
//!   the tag it reads may be (in own storage: an own bit and the tag bit; behind a pointer: the tag bit);
//! - when the place local is not free (`lfree`), a write through it may land in what its rvalue's base locals reach
//!   (`alias_ok`, the reach's alias rule): their tag bits take its tag bit, and its `t` after a pun; a borrow of a
//!   local's own storage gives that local `o` from the borrow's `t` (what is written through it lands there); and the
//!   addresses written through it land where the rvalue read them, at their distance, or anywhere behind it after an
//!   `apun` (`kl_back`);
//! - a `copy_nonoverlapping` gives its destination's base the tag bit when any of its locals is tainted, and, as the alias
//!   rule, its source's base the destination's tag bit; the addresses go from one to the other at their distance
//!   (`kl_cno`);
//! - a call writes into its destination, when taint reaches the result (`ret_in`), the callee's return local's bits when
//!   the reach follows the callee (`follows`); for a manifest root (`root_fn`), both own bits and the tag bit only when
//!   an argument's tag bit is set (ct-check's theorem, `ct_out`, gives two runs whose secret arguments have one shape
//!   (`shape_eq`: the same variants, the same lengths) outputs of one shape, so a root's result tags depend only on its
//!   arguments' tags) and every address bit; for a heap row (`hrow`), own bits only when an argument's own bytes may be
//!   secret (the address the allocator returns is a function of the heap's shape and the arguments,
//!   `sem_heap::lemma_heap_out`: the allocator, `APol`, sees no block's bytes) and behind it what is behind the
//!   arguments; else every bit; gives the callee's parameter `k + 1` argument `k`'s bits;
//!   and gives argument `k`'s base local, when it is not free or is read through a part, the callee's parameter's tag bit
//!   (followed), or else the tag bit when the call may write through it (`kcond`) and its type reaches an enum;
//! - a drop gives its glue's parameter (a pointer to the place) the place's location as own bits, its local's tag bit and the
//!   addresses in and behind the place;
//! - a source has every bit.
//!
//! A local whose `t` is unset needs no bit (`km`). The refined flow test `kflow_ok` asks what `flow_ok` asks of `t`, of
//! the own bits of the value a decision reads (`kown`): a branch, an assert, a division, a shift amount, a pointer offset,
//! a `cast_vt` cast and a copy's count; a branch or an assert on a bool asks only of its bool byte, the accept table's
//! bit (`taint_acc::aown`); an index is still checked on `t`. `lemma_flow_kflow` shows every fn `flow_ok`
//! passes `kflow_ok`.
#[allow(unused_imports)]
use crate::look::*;
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
#[cfg(verus_keep_ghost)]
use crate::taint_org::{ptr_free, pfuel};
#[cfg(verus_keep_ghost)]
use crate::taint_acc::aown;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ types

/// A struct with no field (`PhantomData`, `Global`): no byte.
pub open spec fn fieldless(m: MirCrate, t: Ty) -> bool {
    adt_row(m, t) matches Some(a) && a.kind is Struct && forall|v: int| 0 <= v < a.variants@.len() ==> (#[trigger] a.variants@[v]).fields@.len() == 0
}

/// Every byte of the type's values is an address: a raw pointer or a reference (with its metadata), a pattern type over
/// one, or a one-variant struct whose first field is one and whose other fields are `fieldless` (`NonNull`, `Unique`, a
/// `Box` in `Global`), within `fuel` levels.
pub open spec fn addr_ty(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    match rigid(m, t) {
        Some(RigidTy::RawPtr(_, _)) => true,
        Some(RigidTy::Ref(_, _, _)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && addr_ty(m, base, (fuel - 1) as nat),
        Some(RigidTy::Adt(_, _)) => fuel > 0 && match adt_row(m, t) {
            Some(a) => a.kind is Struct && a.variants@.len() == 1 && a.variants@[0].fields@.len() >= 1
                && addr_ty(m, a.variants@[0].fields@[0], (fuel - 1) as nat)
                && forall|q: int| 1 <= q < a.variants@[0].fields@.len() ==> fieldless(m, #[trigger] a.variants@[0].fields@[q]),
            None => false,
        },
        _ => false,
    }
}

/// The type reaches no enum, within `fuel` levels: a scalar, `str`, `!` or a fn; a pattern type, an array, a slice, a
/// pointer or a tuple over such; or a struct whose fields and type arguments are such (a type argument may name what
/// the struct's pointers reach, as `RawVec<T>`'s does).
pub open spec fn enum_free(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
                | RigidTy::Never | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
                RigidTy::Pat(e, _) => enum_free(m, e, f),
                RigidTy::Array(e, _) => enum_free(m, e, f),
                RigidTy::Slice(e) => enum_free(m, e, f),
                RigidTy::RawPtr(e, _) => enum_free(m, e, f),
                RigidTy::Ref(_, e, _) => enum_free(m, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> enum_free(m, #[trigger] ts@[k], f),
                RigidTy::Adt(_, args) => match adt_row(m, t) {
                    Some(a) => a.kind is Struct
                        && (forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
                            ==> enum_free(m, #[trigger] a.variants@[v].fields@[k], f))
                        && forall|k: int| 0 <= k < args.0@.len() ==> match #[trigger] args.0@[k] {
                            GenericArgKind::Type(u) => enum_free(m, u, f),
                            GenericArgKind::Unknown(_) => false,
                            _ => true,
                        },
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

/// Every pointer the type's own storage holds points to memory that holds no pointer (`ptr_free`, or a `str`), within
/// `fuel` levels: through a value of such a type no address behind it is read or written.
pub open spec fn thin(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
                | RigidTy::Never | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
                RigidTy::RawPtr(e, _) => rigid(m, e) == Some(RigidTy::Str) || ptr_free(m, e, pfuel()),
                RigidTy::Ref(_, e, _) => rigid(m, e) == Some(RigidTy::Str) || ptr_free(m, e, pfuel()),
                RigidTy::Pat(e, _) => thin(m, e, f),
                RigidTy::Array(e, _) => thin(m, e, f),
                RigidTy::Slice(e) => thin(m, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> thin(m, #[trigger] ts@[k], f),
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => (a.kind is Struct || a.kind is Enum)
                        && forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
                            ==> thin(m, #[trigger] a.variants@[v].fields@[k], f),
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

pub open spec fn thfuel() -> nat { 8 }

pub open spec fn afuel() -> nat { 6 }

pub open spec fn efuel() -> nat { 12 }

/// Local `l`'s type reaches no enum.
pub open spec fn lef(m: MirCrate, b: Body, l: nat) -> bool { l < b.locals@.len() && enum_free(m, b.locals@[l as int].ty, efuel()) }

// ------------------------------------------------------------------ the tables and what a read yields

/// The kind tables of one dump, per (fn, local) as `t`. The address bits (`p`, `p1`, `p2`) are kept twice: `p..` hold over
/// every call of the fn, `q..` over its calls whose arguments carry no secret address in their own storage or one
/// dereference away (`kcl`); `o` and `k` serve both.
pub ghost struct KTabs {
    pub o: Seq<Seq<bool>>,
    pub p: Seq<Seq<bool>>,
    pub k: Seq<Seq<bool>>,
    pub p1: Seq<Seq<bool>>,
    pub p2: Seq<Seq<bool>>,
    pub q: Seq<Seq<bool>>,
    pub q1: Seq<Seq<bool>>,
    pub q2: Seq<Seq<bool>>,
}

/// The tables with the two contexts' address bits exchanged.
pub open spec fn sw(kt: KTabs) -> KTabs { KTabs { p: kt.q, p1: kt.q1, p2: kt.q2, q: kt.p, q1: kt.p1, q2: kt.p2, ..kt } }

/// Seen from context `cx` (true: clean calls only), whose own address bits are `kt.p..`, the tables of context `c`.
pub open spec fn sel(kt: KTabs, cx: bool, c: bool) -> KTabs { if c == cx { kt } else { sw(kt) } }

/// A value's bits: (own byte that is no address, own address byte, reached tag, an address one dereference away, an
/// address further away).
pub type KV = (bool, bool, bool, bool, bool);

pub open spec fn kall(v: bool) -> KV { (v, v, v, v, v) }

/// Node `(i, l)` is tainted and has bit `x`.
pub open spec fn kb(t: Seq<Seq<bool>>, x: Seq<Seq<bool>>, i: nat, l: nat) -> bool { in_t(t, i as int, l as int) && in_t(x, i as int, l as int) }

/// Node `(i, l)` has bit `x`, or is untainted (where its bits do not count).
pub open spec fn km(t: Seq<Seq<bool>>, x: Seq<Seq<bool>>, i: nat, l: nat) -> bool { !in_t(t, i as int, l as int) || in_t(x, i as int, l as int) }

/// The number of `Deref`s along a projection.
pub open spec fn nd(ps: Seq<ProjectionElem>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 { 0 } else { nd(ps.drop_last()) + if ps.last() is Deref { 1nat } else { 0nat } }
}

/// An address `n` dereferences away from local `y`'s own storage may be secret (from 2 on, one bit).
pub open spec fn kl(t: Seq<Seq<bool>>, kt: KTabs, i: nat, y: nat, n: nat) -> bool {
    if n == 0 { kb(t, kt.p, i, y) } else if n == 1 { kb(t, kt.p1, i, y) } else { kb(t, kt.p2, i, y) }
}

/// An address `n` or more dereferences away may be secret.
pub open spec fn klu(t: Seq<Seq<bool>>, kt: KTabs, i: nat, y: nat, n: nat) -> bool {
    kl(t, kt, i, y, n) || kl(t, kt, i, y, n + 1) || kl(t, kt, i, y, 2)
}

/// Local `y` has the address bits: `a` at `n` dereferences, `d` at `n + 1`, `e` further.
pub open spec fn klv(t: Seq<Seq<bool>>, kt: KTabs, i: nat, y: nat, n: nat, a: bool, d: bool, e: bool) -> bool {
    &&& n == 0 && a ==> km(t, kt.p, i, y)
    &&& (n == 0 && d) || (n == 1 && a) ==> km(t, kt.p1, i, y)
    &&& e || (n >= 1 && d) || (n >= 2 && a) ==> km(t, kt.p2, i, y)
}

/// Where place `p` lies may depend on a secret: an address read on the way (the local's own under a first `Deref`, one
/// dereference away under a second, further away under a third), or a tainted index.
pub open spec fn kld(t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place) -> bool {
    ||| nd(p.projection@) >= 1 && kl(t, kt, i, p.local as nat, 0)
    ||| nd(p.projection@) >= 2 && kl(t, kt, i, p.local as nat, 1)
    ||| nd(p.projection@) >= 3 && kl(t, kt, i, p.local as nat, 2)
    ||| any_t(t, i, idx_locals(p.projection@))
}

/// What a read of place `p` of fn `i` (body `b`) yields.
pub open spec fn krd(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place) -> KV {
    let y = p.local as nat;
    let l = kld(t, kt, i, p);
    let o0 = nd(p.projection@) == 0;
    if len_place(m, tp, b, p) {
        kall(any_t(t, i, idx_locals(p.projection@)))
    } else {
        match tplace_ty(m, b, p) {
            Some(u) => (
                !addr_ty(m, u, afuel()) && ((if o0 { kb(t, kt.o, i, y) } else { in_t(t, i as int, y as int) }) || l),
                !ptr_free(m, u, pfuel()) && (kl(t, kt, i, y, nd(p.projection@)) || l),
                !enum_free(m, u, efuel()) && (kb(t, kt.k, i, y) || l),
                !ptr_free(m, u, pfuel()) && (kl(t, kt, i, y, nd(p.projection@) + 1) || l),
                !ptr_free(m, u, pfuel()) && (kl(t, kt, i, y, 2) || l),
            ),
            None => kall(in_t(t, i as int, y as int) || l),
        }
    }
}

/// What an operand yields (a constant: nothing secret).
pub open spec fn kop(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand) -> KV {
    match o { Operand::Copy(p) => krd(m, tp, b, t, kt, i, p), Operand::Move(p) => krd(m, tp, b, t, kt, i, p), _ => kall(false) }
}

/// Some own byte of the value may be secret.
pub open spec fn own(v: KV) -> bool { v.0 || v.1 }

pub open spec fn kown(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand) -> bool { own(kop(m, tp, b, t, kt, i, o)) }

/// The operands' bits, joined.
pub open spec fn kops(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, os: Seq<Operand>) -> KV {
    (
        exists|k: int| 0 <= k < os.len() && (#[trigger] kop(m, tp, b, t, kt, i, os[k])).0,
        exists|k: int| 0 <= k < os.len() && (#[trigger] kop(m, tp, b, t, kt, i, os[k])).1,
        exists|k: int| 0 <= k < os.len() && (#[trigger] kop(m, tp, b, t, kt, i, os[k])).2,
        exists|k: int| 0 <= k < os.len() && (#[trigger] kop(m, tp, b, t, kt, i, os[k])).3,
        exists|k: int| 0 <= k < os.len() && (#[trigger] kop(m, tp, b, t, kt, i, os[k])).4,
    )
}

/// A computed value: every own byte may carry any operand's own bytes; it reaches the operands' tags and addresses.
pub open spec fn kbin(x: KV, y: KV) -> KV { (own(x) || own(y), own(x) || own(y), x.2 || y.2, x.3 || y.3, x.4 || y.4) }

/// A cast that may read an enum's tag out of other bytes, or make other bytes of one: either side's type reaches an enum
/// (or the operand's type is not found).
pub open spec fn pun(m: MirCrate, b: Body, o: Operand, ty: Ty) -> bool {
    !enum_free(m, ty, efuel()) || match crate::taint::op_ty(m, b, o) { Some(s) => !enum_free(m, s, efuel()), None => true }
}

/// A cast that may read an address behind a pointer out of other bytes, or write other bytes over one: either side's type
/// is not `thin` (or the operand's type is not found).
pub open spec fn apun(m: MirCrate, b: Body, o: Operand, ty: Ty) -> bool {
    !thin(m, ty, thfuel()) || match crate::taint::op_ty(m, b, o) { Some(s) => !thin(m, s, thfuel()), None => true }
}

/// An aggregate that views its operands' bytes under another type: a raw pointer (from a data pointer and metadata), or
/// an ADT that is no struct or enum (a union), or one whose type is not found.
pub open spec fn agg_pun(m: MirCrate, b: Body, ak: AggregateKind, p: Place) -> bool {
    ak is RawPtr || match tplace_ty(m, b, p) {
        Some(u) => match rigid(m, u) {
            Some(RigidTy::Adt(_, _)) => !(adt_row(m, u) matches Some(a) && (a.kind is Struct || a.kind is Enum)),
            Some(_) => false,
            None => true,
        },
        None => true,
    }
}

/// An aggregate that is a pun for the addresses behind its pointers: `agg_pun`, but no raw pointer of a `thin` type.
pub open spec fn agg_apun(m: MirCrate, b: Body, ak: AggregateKind, p: Place) -> bool {
    agg_pun(m, b, ak, p) && !(ak is RawPtr && (tplace_ty(m, b, p) matches Some(u) && thin(m, u, thfuel())))
}

/// The rvalue (assigned to `p`) is a pun.
pub open spec fn rv_pun(m: MirCrate, b: Body, rv: Rvalue, p: Place) -> bool {
    match rv { Rvalue::Cast(_, o, ty) => pun(m, b, o, ty), Rvalue::Aggregate(ak, _) => agg_pun(m, b, ak, p), _ => false }
}

/// A borrow of place `q`: its address depends on where `q` lies; it reaches what `q`'s local reaches, `q` itself one
/// dereference away.
pub open spec fn kref(t: Seq<Seq<bool>>, kt: KTabs, i: nat, q: Place) -> KV {
    let l = kld(t, kt, i, q);
    let n = nd(q.projection@);
    (l, l, kb(t, kt.k, i, q.local as nat) || l, kl(t, kt, i, q.local as nat, n) || l, klu(t, kt, i, q.local as nat, n + 1) || l)
}

/// A `Discriminant` of place `q`: the tag in the local's own storage (own bits and the tag bit) or behind a pointer
/// (the tag bit), or one read where the location depends on a secret.
pub open spec fn kdisc(t: Seq<Seq<bool>>, kt: KTabs, i: nat, q: Place) -> bool {
    let y = q.local as nat;
    ||| nd(q.projection@) == 0 && (kb(t, kt.o, i, y) || kb(t, kt.p, i, y)) && kb(t, kt.k, i, y)
    ||| nd(q.projection@) > 0 && kb(t, kt.k, i, y)
    ||| kld(t, kt, i, q)
}

/// What rvalue `rv`, assigned to `p`, yields.
pub open spec fn krv(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, rv: Rvalue, p: Place) -> KV {
    match rv {
        Rvalue::Use(o, _) => kop(m, tp, b, t, kt, i, o),
        Rvalue::Repeat(o, _) => kop(m, tp, b, t, kt, i, o),
        Rvalue::CopyForDeref(q) => krd(m, tp, b, t, kt, i, q),
        Rvalue::Cast(_, o, ty) => {
            let x = kop(m, tp, b, t, kt, i, o);
            {
                let u = apun(m, b, o, ty) && any_t(t, i, op_locals(o));
                (own(x), own(x), x.2 || (pun(m, b, o, ty) && any_t(t, i, op_locals(o))), x.3 || u, x.4 || u)
            }
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => {
            kall(any_t(t, i, op_idx(o)))
        },
        Rvalue::UnaryOp(_, o) => {
            let x = kop(m, tp, b, t, kt, i, o);
            (own(x), own(x), x.2, x.3, x.4)
        },
        Rvalue::BinaryOp(_, x, y) => kbin(kop(m, tp, b, t, kt, i, x), kop(m, tp, b, t, kt, i, y)),
        Rvalue::CheckedBinaryOp(_, x, y) => kbin(kop(m, tp, b, t, kt, i, x), kop(m, tp, b, t, kt, i, y)),
        Rvalue::Aggregate(ak, os) => {
            let x = kops(m, tp, b, t, kt, i, os@);
            let u = agg_apun(m, b, ak, p) && any_t(t, i, ops_locals(os@));
            if agg_pun(m, b, ak, p) { (own(x), own(x), x.2 || any_t(t, i, ops_locals(os@)), x.3 || u, x.4 || u) } else { x }
        },
        Rvalue::Ref(_, _, q) => kref(t, kt, i, q),
        Rvalue::AddressOf(_, q) => kref(t, kt, i, q),
        Rvalue::Reborrow(_, _, q) => kref(t, kt, i, q),
        Rvalue::Discriminant(q) => {
            let w = kdisc(t, kt, i, q);
            (w, w, false, false, false)
        },
        Rvalue::Len(q) => {
            kall(any_t(t, i, idx_locals(q.projection@)))
        },
        Rvalue::ThreadLocalRef(_) => kall(false),
        Rvalue::Unknown(_) => kall(true),
    }
}

// ------------------------------------------------------------------ the rules

/// A type whose bytes other types may view: an ADT that is no struct or enum (a union), or one the mirror does not know.
pub open spec fn pun_ty(m: MirCrate, u: Ty) -> bool {
    match rigid(m, u) {
        Some(RigidTy::Adt(_, _)) => !(adt_row(m, u) matches Some(a) && (a.kind is Struct || a.kind is Enum)),
        Some(_) => false,
        None => true,
    }
}

/// Among the first `n` steps of `ps` from type `t`, one is a `Downcast` or starts from a `pun_ty` or from no type.
pub open spec fn wpun_along(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> bool
    decreases n,
{
    if n == 0 { false } else {
        wpun_along(m, t, ps, (n - 1) as nat) || ps[n - 1] is Downcast
            || match ttys_along(m, t, ps, (n - 1) as nat) { Some(u) => pun_ty(m, u), None => true }
    }
}

/// **A write into place `p` is a pun**: the place lies inside a union (or a value of a type not known), or under a
/// `Downcast` (the model keeps the fields of whichever variant is stored, `ctcore::sem`'s `PE::Variant`, so a field
/// written under one variant may be read under another's field type); the bytes it writes may be read back under any
/// other type.
pub open spec fn wpun(m: MirCrate, b: Body, p: Place) -> bool {
    if p.local < b.locals@.len() { wpun_along(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len()) } else { true }
}

/// Some bit of `v`.
pub open spec fn kany(v: KV) -> bool { v.0 || v.1 || v.2 || v.3 || v.4 }

/// The bits a write of `v` into `p` leaves: all of them, when any is set and the write is a pun.
pub open spec fn wv(m: MirCrate, b: Body, p: Place, v: KV) -> KV {
    if wpun(m, b, p) { kall(kany(v)) } else { v }
}

/// A write of bits `v0` into place `p` of fn `i` (body `b`): every write goes through here, so a pun is never typed by
/// its value alone (`lemma_kwrite_pun`).
pub open spec fn kwrite(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place, v0: KV) -> bool {
    let v = wv(m, b, p, v0);
    let z = p.local as nat;
    let l = kld(t, kt, i, p);
    let o0 = nd(p.projection@) == 0;
    &&& o0 && (v.0 || l) ==> km(t, kt.o, i, z)
    &&& klv(t, kt, i, z, nd(p.projection@), v.1 || l, v.3 || l, v.4 || l)
    &&& v.2 || l ==> km(t, kt.k, i, z)
}

/// The alias rule's tags: when place local `z` is not free, each base local of the rvalue a write through `z` may land in
/// takes `z`'s tag bit, and `z`'s taint after a pun.
pub open spec fn kback(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, rv: Rvalue, p: Place) -> bool {
    !lfree(m, b, z) ==> forall|k: int| 0 <= k < rv_bases(rv).len() && alias_ok(m, b, rv, #[trigger] rv_bases(rv)[k])
        && (kb(t, kt.k, i, z) || (rv_pun(m, b, rv, p) && in_t(t, i as int, z as int))) ==> km(t, kt.k, i, rv_bases(rv)[k])
}

/// The place operand `o` read or copied takes, behind the pointers it yielded, the address bits `c1` (one dereference from
/// the value) and `c2` (further), when `f` or its local is not free or is read through a part (`alias_ok`).
pub open spec fn kl_op(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand, f: bool, c1: bool, c2: bool) -> bool {
    match o {
        Operand::Copy(p) => f || p.projection@.len() > 0 || !lfree(m, b, p.local as nat) ==> klv(t, kt, i, p.local as nat, nd(p.projection@), false, c1, c2),
        Operand::Move(p) => f || p.projection@.len() > 0 || !lfree(m, b, p.local as nat) ==> klv(t, kt, i, p.local as nat, nd(p.projection@), false, c1, c2),
        _ => true,
    }
}

/// The alias rule's addresses: what is written through place local `z`, when it is not free, `n` dereferences away lands in
/// what its rvalue read at the matching distance (a borrow's place one dereference nearer); after a pun (`apun`,
/// `agg_apun`), any byte written may be an address there, so `z`'s taint does.
pub open spec fn kl_back(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, rv: Rvalue, p: Place) -> bool {
    let c1 = kl(t, kt, i, z, 1);
    let c2 = kl(t, kt, i, z, 2);
    let f = rv_proj(rv);
    !lfree(m, b, z) ==> match rv {
        Rvalue::Ref(_, _, q) => klv(t, kt, i, q.local as nat, nd(q.projection@), c1, c2, c2),
        Rvalue::AddressOf(_, q) => klv(t, kt, i, q.local as nat, nd(q.projection@), c1, c2, c2),
        Rvalue::Reborrow(_, _, q) => klv(t, kt, i, q.local as nat, nd(q.projection@), c1, c2, c2),
        Rvalue::CopyForDeref(q) => klv(t, kt, i, q.local as nat, nd(q.projection@), false, c1, c2),
        Rvalue::Use(o, _) => kl_op(m, b, t, kt, i, o, f, c1, c2),
        Rvalue::Repeat(o, _) => kl_op(m, b, t, kt, i, o, f, c1, c2),
        Rvalue::UnaryOp(_, o) => kl_op(m, b, t, kt, i, o, f, c1, c2),
        Rvalue::Cast(_, o, ty) => {
            let u = apun(m, b, o, ty) && in_t(t, i as int, z as int);
            kl_op(m, b, t, kt, i, o, f, c1 || u, c2 || u)
        },
        Rvalue::BinaryOp(_, x, y) => kl_op(m, b, t, kt, i, x, f, c1, c2) && kl_op(m, b, t, kt, i, y, f, c1, c2),
        Rvalue::CheckedBinaryOp(_, x, y) => kl_op(m, b, t, kt, i, x, f, c1, c2) && kl_op(m, b, t, kt, i, y, f, c1, c2),
        Rvalue::Aggregate(ak, os) => {
            let u = agg_apun(m, b, ak, p) && in_t(t, i as int, z as int);
            forall|k: int| 0 <= k < os@.len() ==> kl_op(m, b, t, kt, i, #[trigger] os@[k], f, c1 || u, c2 || u)
        },
        _ => true,
    }
}

/// A borrow, into not-free local `z`, of place `q` in its local's own storage: what is written through `z` lands in that
/// storage, so the local takes its own non-address bit from `z`'s taint (its address bits: `kl_back`).
pub open spec fn kob(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, q: Place) -> bool {
    !lfree(m, b, z) && nd(q.projection@) == 0 && in_t(t, i as int, z as int) ==> km(t, kt.o, i, q.local as nat)
}

pub open spec fn kown_back(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Ref(_, _, q) => kob(m, b, t, kt, i, z, q),
        Rvalue::AddressOf(_, q) => kob(m, b, t, kt, i, z, q),
        Rvalue::Reborrow(_, _, q) => kob(m, b, t, kt, i, z, q),
        _ => true,
    }
}

/// The pointer operand `o` holds, or where it is read, may be secret.
pub open spec fn kl_at(t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand) -> bool {
    match o {
        Operand::Copy(p) => kld(t, kt, i, p) || kl(t, kt, i, p.local as nat, nd(p.projection@)),
        Operand::Move(p) => kld(t, kt, i, p) || kl(t, kt, i, p.local as nat, nd(p.projection@)),
        _ => false,
    }
}

/// The dereferences of operand `o`'s place.
pub open spec fn ond(o: Operand) -> nat {
    match o { Operand::Copy(p) => nd(p.projection@), Operand::Move(p) => nd(p.projection@), _ => 0 }
}

/// A `copy_nonoverlapping`'s addresses: the bytes `src` points to, one dereference from it, go one dereference from `dst`,
/// both of one type (a view under another type is a cast, `apun`); where the copy reads, writes and ends, all of them; and,
/// as the alias rule, what is written further from `dst` lands further from `src`.
pub open spec fn kl_cno(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, c: CopyNonOverlapping) -> bool {
    let l = kl_at(t, kt, i, c.src) || kl_at(t, kt, i, c.dst) || kown(m, tp, b, t, kt, i, c.count);
    let n = ond(c.src) + 1;
    &&& forall|d: int| #![trigger op_base(c.dst)[d]] 0 <= d < op_base(c.dst).len() ==> {
        let a = op_base(c.src).len() > 0 && kl(t, kt, i, op_base(c.src)[0], n);
        let e = op_base(c.src).len() > 0 && kl(t, kt, i, op_base(c.src)[0], 2);
        klv(t, kt, i, op_base(c.dst)[d], ond(c.dst) + 1, a || l, e || l, e || l)
    }
    &&& forall|d: int, k: int| 0 <= d < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
        && (!lfree(m, b, #[trigger] op_base(c.dst)[d]) || op_proj(c.dst)) && (!lfree(m, b, #[trigger] op_base(c.src)[k]) || op_proj(c.src))
        ==> klv(t, kt, i, op_base(c.src)[k], n, false, kl(t, kt, i, op_base(c.dst)[d], 2), kl(t, kt, i, op_base(c.dst)[d], 2))
}

/// A `copy_nonoverlapping` (as `*dst = *src`): `dst`'s base takes the tag bit when any local of the copy is tainted; and,
/// as the alias rule, `src`'s base takes `dst`'s.
pub open spec fn k_cno(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, c: CopyNonOverlapping) -> bool {
    &&& forall|d: int| 0 <= d < op_base(c.dst).len() && (any_t(t, i, cno_in(c)) || any_t(t, i, op_locals(c.dst)))
        ==> km(t, kt.k, i, #[trigger] op_base(c.dst)[d])
    &&& forall|d: int, k: int| 0 <= d < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
        && kb(t, kt.k, i, #[trigger] op_base(c.dst)[d]) && (!lfree(m, b, op_base(c.dst)[d]) || op_proj(c.dst))
        && (!lfree(m, b, #[trigger] op_base(c.src)[k]) || op_proj(c.src)) ==> km(t, kt.k, i, op_base(c.src)[k])
}

pub open spec fn k_stmt(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => {
            &&& kwrite(m, b, t, kt, i, p, krv(m, tp, b, t, kt, i, rv, p))
            &&& kback(m, b, t, kt, i, p.local as nat, rv, p)
            &&& kown_back(m, b, t, kt, i, p.local as nat, rv)
            &&& kl_back(m, b, t, kt, i, p.local as nat, rv, p)
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } => kwrite(m, b, t, kt, i, place, kall(false)),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => k_cno(m, b, t, kt, i, c) && kl_cno(m, tp, b, t, kt, i, c),
        _ => true,
    }
}

/// Fn `j` is a manifest root with a body: ct-check runs it, and its CT theorem (`pipeline::ct_out`) gives two runs on
/// arguments of equal shape (`ctcore::ct::shape_eq`: the same enum variants, at every depth, and the same lengths) results
/// of equal shape, so a root's result reveals no tag its arguments do not.
pub open spec fn root_fn(m: MirCrate, pol: Policy, j: nat) -> bool { inst_body(m, j) is Some && root_path(pol, fn_path(m, j)) }

/// Fn `j` is one the heap model has a row for (`taint::hmod`) and no `exclude` names, so every call of it is checked
/// against the model's terms (`taint_heap::hsites_ok`).
pub open spec fn hrow(m: MirCrate, tp: TPol, j: nat) -> bool { hmod(m, j) is Some && !(has(tp.excludes@, fn_path(m, j))) }

/// The call is clean: no argument carries a secret address in its own storage or one dereference away.
pub open spec fn kcl(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, args: Seq<Operand>) -> bool {
    !kops(m, tp, b, t, kt, i, args).1 && !kops(m, tp, b, t, kt, i, args).3
}

/// What a call yields into its destination: nothing unless taint reaches the result (`ret_in`); then the callee's return
/// local's bits, in the tables `kc` of the call's context, when the reach follows it; a root's own bytes and addresses, and
/// its tags only when an argument's may be secret (a buffer's length is public, spec D7, so equal tags are equal shapes:
/// `root_fn`); **a heap row's (`hrow`) own bytes only when an argument's own bytes may be secret**, the addresses the
/// allocator returns being a function of the heap's shape and the arguments and never of a block's bytes
/// (`sem_heap::lemma_heap_out`), and behind its result what is behind its arguments (`realloc`'s copy keeps the old block's
/// bytes in place, `lemma_heap_out`'s `kept`; a fresh block holds none); else every bit.
pub open spec fn kret(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, kc: KTabs, i: nat, b: Body, func: Operand, args: Seq<Operand>) -> KV {
    let rc = ret_in(m, pol, tp, t, o, i, func, args);
    let x = kops(m, tp, b, t, kt, i, args);
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) { (rc && kb(t, kc.o, j, 0), rc && kb(t, kc.p, j, 0), rc && kb(t, kc.k, j, 0), rc && kb(t, kc.p1, j, 0), rc && kb(t, kc.p2, j, 0)) }
            else if root_fn(m, pol, j) { (rc, rc, rc && x.2, rc, rc) }
            else if hrow(m, tp, j) { (rc && own(x), rc && own(x), rc, rc && x.3, rc && x.4) }
            else { kall(rc) },
        None => kall(rc),
    }
}

/// The call may write through its arguments (the reach's argument rule).
pub open spec fn kcond(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, i: nat, b: Body, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    call_in(m, tp, t, i, func, args) || call_orig(m, o, func) || (in_t(t, i as int, dest.local as int) && !lfree(m, b, dest.local as nat))
}

/// Argument `k`'s base local `y` takes the tag bit: from the callee's parameter when the reach follows the callee, and
/// from the destination when that is not free and `y`'s type reaches an enum (the result may point into what `y`
/// reaches, and the caller's writes through it land there: CT-PROVE5, docs/rca/2026-12-08-taint-kind-args-back.md);
/// else when the call may write through it and its type reaches an enum (a callee that writes a tag through a pointer
/// whose type reaches none views it through a pun, which gave the pointer the caller's taint as its tag, `pun`).
pub open spec fn kback_in(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place, k: int, y: nat) -> bool
{
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) {
            kb(t, kt.k, j, (k + 1) as nat) || (kb(t, kt.k, i, dest.local as nat) && !lfree(m, b, dest.local as nat) && !lef(m, b, y))
        } else { kcond(m, tp, t, o, i, b, func, args, dest) && !lef(m, b, y) },
        None => kcond(m, tp, t, o, i, b, func, args, dest) && !lef(m, b, y),
    }
}

/// The address bits (one dereference from the argument, further) argument `k`'s place takes back from the call: a followed
/// callee's, from its parameter; a heap row's, further ones from a result that is not free (a reallocated block's pointers
/// are the old block's), and both when `write_bytes` writes a secret byte (it may write over an address); any other
/// callee's, both when the call may write through its arguments (`kcond`).
pub open spec fn kl_ret(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, kc: KTabs, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place, k: int) -> (bool, bool)
{
    let w = kcond(m, tp, t, o, i, b, func, args, dest);
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) { (kl(t, kc, j, (k + 1) as nat, 1), kl(t, kc, j, (k + 1) as nat, 2)) }
            else if hrow(m, tp, j) {
                let x = hmod(m, j) == Some(crate::sem_heap::HeapFn::WriteBytes) && args.len() > 1 && kown(m, tp, b, t, kt, i, args[1]);
                (x, x || (!lfree(m, b, dest.local as nat) && klu(t, kt, i, dest.local as nat, 1)))
            } else { (w, w) },
        None => (w, w),
    }
}

/// The callee's parameters take the arguments' address bits, in the tables `kc`.
pub open spec fn kl_fwd(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, kc: KTabs, i: nat, j: nat, args: Seq<Operand>) -> bool {
    forall|k: int| 0 <= k < args.len() ==> {
        let x = #[trigger] kop(m, tp, b, t, kt, i, args[k]);
        klv(t, kc, j, (k + 1) as nat, 0, x.1, x.3, x.4)
    }
}

/// A call's addresses, run in the callee's context `c` (the tables `sel(kt, cx, c)`): its parameters take the arguments' in
/// that context and in the one for every call; what the caller writes through a destination that is not free lands in what
/// the followed callee's return local reaches (and, by the callee's own rules, in the arguments it came from); and the
/// arguments' places take back `kl_ret`.
pub open spec fn kl_call(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, c: bool, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    let kc = sel(kt, cx, c);
    &&& match call_target(m, func, args.len()) {
        Some(j) => {
            &&& inst_body(m, j) is Some ==> kl_fwd(m, tp, b, t, kt, sel(kt, cx, false), i, j, args) && kl_fwd(m, tp, b, t, kt, kc, i, j, args)
            &&& follows(m, pol, tp, j) && !lfree(m, b, dest.local as nat)
                ==> klv(t, kc, j, 0, 0, false, kl(t, kt, i, dest.local as nat, 1), kl(t, kt, i, dest.local as nat, 2))
        },
        None => true,
    }
    &&& forall|k: int| 0 <= k < args.len() ==> {
        let e = kl_ret(m, pol, tp, t, o, kt, kc, i, b, func, args, dest, k);
        kl_op(m, b, t, kt, i, #[trigger] args[k], false, e.0, e.1)
    }
}

/// The call rule in context `cx`: the callee runs in the clean context when the call is clean (`kcl`), or in the one for
/// every call.
pub open spec fn k_call(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    ||| kcl(m, tp, b, t, kt, i, args) && k_call_in(m, pol, tp, t, o, kt, cx, true, i, b, func, args, dest)
    ||| k_call_in(m, pol, tp, t, o, kt, cx, false, i, b, func, args, dest)
}

pub open spec fn k_call_in(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, c: bool, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    &&& kwrite(m, b, t, kt, i, dest, kret(m, pol, tp, t, o, kt, sel(kt, cx, c), i, b, func, args))
    &&& kl_call(m, pol, tp, t, o, kt, cx, c, i, b, func, args, dest)
    &&& match call_target(m, func, args.len()) {
        Some(j) => inst_body(m, j) is Some ==> forall|k: int| 0 <= k < args.len() ==> {
            let x = #[trigger] kop(m, tp, b, t, kt, i, args[k]);
            &&& x.0 ==> km(t, kt.o, j, (k + 1) as nat)
            &&& x.2 ==> km(t, kt.k, j, (k + 1) as nat)
        },
        None => true,
    }
    &&& forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_base(args[k]).len()
        && (!lfree(m, b, #[trigger] op_base(args[k])[q]) || op_proj(args[k]))
        && kback_in(m, pol, tp, t, o, kt, i, b, func, args, dest, k, op_base(args[k])[q]) ==> km(t, kt.k, i, op_base(args[k])[q])
}

/// A drop: its glue's parameter (a pointer to the place) takes the place's location as own bits, its local's tag bit, and
/// the addresses in and behind the place, in the context for every call (nothing reads a glue's result).
pub open spec fn k_drop(m: MirCrate, t: Seq<Seq<bool>>, kt: KTabs, cx: bool, i: nat, b: Body, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(g)) => inst_body(m, g) is Some ==> {
            let l = kld(t, kt, i, p);
            let n = nd(p.projection@);
            &&& l ==> km(t, kt.o, g, 1)
            &&& klv(t, sel(kt, cx, false), g, 1, 0, l, l || kl(t, kt, i, p.local as nat, n), l || klu(t, kt, i, p.local as nat, n + 1))
            &&& kb(t, kt.k, i, p.local as nat) || l ==> km(t, kt.k, g, 1)
        },
        _ => true,
    }
}

pub open spec fn k_term(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => k_call(m, pol, tp, t, o, kt, cx, i, b, func, args@, destination),
        TerminatorKind::Drop { place, .. } => k_drop(m, t, kt, cx, i, b, place),
        _ => true,
    }
}

pub open spec fn k_fn(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> k_stmt(m, tp, t, kt, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> k_term(m, pol, tp, t, o, kt, cx, i, b, #[trigger] b.blocks@[bb].terminator.kind)
}

/// A source's bits: every one, in both contexts.
pub open spec fn ksrc(t: Seq<Seq<bool>>, kt: KTabs, i: nat, l: nat) -> bool {
    &&& km(t, kt.o, i, l) && km(t, kt.k, i, l)
    &&& km(t, kt.p, i, l) && km(t, kt.p1, i, l) && km(t, kt.p2, i, l)
    &&& km(t, kt.q, i, l) && km(t, kt.q1, i, l) && km(t, kt.q2, i, l)
}

/// **The kinds are closed**: every source has every bit, and every analysed fn is closed under the rules, in the context
/// for every call and in the clean one.
pub open spec fn k_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs) -> bool {
    &&& forall|i: nat, l: nat| #[trigger] src_node(m, tp, i, l) ==> ksrc(t, kt, i, l)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i)
        ==> k_fn(m, pol, tp, t, o, kt, false, i, inst_body(m, i)->Some_0) && k_fn(m, pol, tp, t, o, sw(kt), true, i, inst_body(m, i)->Some_0)
}

// ------------------------------------------------------------------ the refined flow test

/// A binary op's time or address depends on the own bytes of its operands: a division's (both), a shift's or an
/// offset's (the right one); an op the mirror does not know, both.
pub open spec fn kbin_ok(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, op: BinOp, x: Operand, y: Operand) -> bool {
    &&& (op is Div || op is Rem || op is Unknown) ==> !kown(m, tp, b, t, kt, i, x) && !kown(m, tp, b, t, kt, i, y)
    &&& (op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked || op is Offset) ==> !kown(m, tp, b, t, kt, i, y)
}

pub open spec fn krv_vt_ok(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::BinaryOp(op, x, y) => kbin_ok(m, tp, b, t, kt, i, op, x, y),
        Rvalue::CheckedBinaryOp(op, x, y) => kbin_ok(m, tp, b, t, kt, i, op, x, y),
        Rvalue::Cast(k, o, ty) => cast_vt(m, b, k, o, ty) ==> !kown(m, tp, b, t, kt, i, o),
        _ => true,
    }
}

pub open spec fn kstmt_flow_ok(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => idx_ok(t, i, p.projection@) && rv_iok(t, i, rv) && krv_vt_ok(m, tp, b, t, kt, i, rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => idx_ok(t, i, place.projection@),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => op_iok(t, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            op_iok(t, i, c.src) && op_iok(t, i, c.dst) && op_iok(t, i, c.count) && !kown(m, tp, b, t, kt, i, c.count),
        _ => true,
    }
}

pub open spec fn kterm_flow_ok(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::SwitchInt { discr, targets: _ } => !aown(m, tp, b, t, kt, at, i, discr),
        TerminatorKind::Assert { cond, .. } => !aown(m, tp, b, t, kt, at, i, cond),
        _ => term_flow_ok(t, i, tk),
    }
}

/// **Fn `i`'s flows are clean, by kind**: no opaque statement, and no value whose own bytes may be secret decides a
/// branch or an assert (a bool's: its bool byte, `taint_acc::aown` over the accept table `at`), or feeds a `kbin_ok` or
/// `cast_vt` operand or a copy's count; and no tainted local indexes a place.
pub open spec fn kflow_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body) -> bool {
    &&& !body_opq(b)
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> kstmt_flow_ok(m, tp, b, t, kt, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> kterm_flow_ok(m, tp, b, t, kt, at, i, #[trigger] b.blocks@[bb].terminator.kind)
}

// ------------------------------------------------------------------ every bit is tainted

/// A place read yields a secret bit only when one of its locals is tainted.
pub proof fn lemma_krd_t(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place)
    ensures ({ let v = krd(m, tp, b, t, kt, i, p); kany(v) ==> any_t(t, i, place_locals(p)) }),
{
    let v = krd(m, tp, b, t, kt, i, p);
    let ls = place_locals(p);
    assert(ls[0] == p.local as nat);
    if any_t(t, i, idx_locals(p.projection@)) {
        let k = choose|k: int| 0 <= k < idx_locals(p.projection@).len() && in_t(t, i as int, #[trigger] idx_locals(p.projection@)[k] as int);
        assert(ls[k + 1] == idx_locals(p.projection@)[k]);
    }
}

pub proof fn lemma_kop_t(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand)
    ensures ({ let v = kop(m, tp, b, t, kt, i, o); kany(v) ==> any_t(t, i, op_locals(o)) }),
{
    match o {
        Operand::Copy(p) => lemma_krd_t(m, tp, b, t, kt, i, p),
        Operand::Move(p) => lemma_krd_t(m, tp, b, t, kt, i, p),
        _ => {},
    }
}

/// **The refined test is a relaxation**: a fn whose flows are clean on `t` is clean by kind.
pub proof fn lemma_flow_kflow(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body)
    requires flow_ok(m, t, i, b),
    ensures kflow_ok(m, tp, t, kt, at, i, b),
{
    assert forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        implies kstmt_flow_ok(m, tp, b, t, kt, i, #[trigger] b.blocks@[bb].statements@[k]) by {
        let s = b.blocks@[bb].statements@[k];
        assert(stmt_flow_ok(m, b, t, i, s));
        match s.kind {
            StatementKind::Assign(_, rv) => match rv {
                Rvalue::BinaryOp(_, x, y) => { lemma_kop_t(m, tp, b, t, kt, i, x); lemma_kop_t(m, tp, b, t, kt, i, y); },
                Rvalue::CheckedBinaryOp(_, x, y) => { lemma_kop_t(m, tp, b, t, kt, i, x); lemma_kop_t(m, tp, b, t, kt, i, y); },
                Rvalue::Cast(_, o, _) => lemma_kop_t(m, tp, b, t, kt, i, o),
                _ => {},
            },
            StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_kop_t(m, tp, b, t, kt, i, c.count),
            _ => {},
        }
    }
    assert forall|bb: int| 0 <= bb < b.blocks@.len() implies kterm_flow_ok(m, tp, b, t, kt, at, i, #[trigger] b.blocks@[bb].terminator.kind) by {
        let tk = b.blocks@[bb].terminator.kind;
        assert(term_flow_ok(t, i, tk));
        match tk {
            TerminatorKind::SwitchInt { discr, .. } => crate::taint_acc::lemma_aown_t(m, tp, b, t, kt, at, i, discr),
            TerminatorKind::Assert { cond, .. } => crate::taint_acc::lemma_aown_t(m, tp, b, t, kt, at, i, cond),
            _ => {},
        }
    }
}

} // verus!
