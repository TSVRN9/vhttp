//! The secret-reach check's kind tables (verified against `k_closed`): beside the reach `t`, which is deep and
//! field-insensitive (a node is tainted when the local, or anything it points to, may hold a secret), three tables per
//! (fn, local), each counting only where `t` holds it (`kb`):
//! - `o`: a byte of the local's own storage that is no address may be secret;
//! - `p`: an address byte of its own storage (a pointer, or a pointer's metadata) may be secret;
//! - `k`: a tag of an enum the local reaches (in its own storage, behind its pointers, or in memory a pun views as an
//!   enum) may be secret.
//!
//! What a read of a place yields (`krd`) follows the place's type: no own byte that is no address when every byte of the
//! type is one (`addr_ty`), no address when the type holds no pointer (`ptr_free`), no tag when it reaches no enum
//! (`enum_free`). Read in the local's own storage (no `Deref`), its own bits; read behind a pointer, `t` (deep). Read
//! where the location depends on a secret (`kld`: the local's own address under a first `Deref`, `t` under a second, a
//! tainted index), every kind. A buffer's length (`len_place`, spec D7) carries only its index locals, as in `t`.
//!
//! The rules, in every analysed fn (one with a body that is no manifest root):
//! - an assignment writes its rvalue's bits (`krv`) into its place (`kwrite`): into the place local's own bits when the
//!   place has no `Deref`, into its tag bit always, and every bit when the place's location depends on a secret or when
//!   the write is a pun (`wpun`: the place lies inside a union, a type not known, or under a `Downcast`, so its bytes
//!   may be read back under another type) and any bit is set (`wv`; docs/rca/2026-12-08-taint-pun-write.md); a cast,
//!   a unary or binary op mixes its operands' own bytes into both own bits (`kbin`); a cast that may make or read an enum
//!   from other bytes (`pun`), a raw-pointer aggregate and an aggregate of a union take their operands' `t` as tags; a
//!   borrow's own bits are its place's location (`kld`), its tag bit its place local's; a `Discriminant` is secret when
//!   the tag it reads may be (in own storage: an own bit and the tag bit; behind a pointer: the tag bit);
//! - when the place local is not free (`lfree`), a write through it may land in what its rvalue's base locals reach
//!   (`alias_ok`, the reach's alias rule): their tag bits take its tag bit, and its `t` after a pun; and a borrow of a
//!   local's own storage gives that local both own bits from the borrow's `t` (what is written through it lands there);
//! - a `copy_nonoverlapping` gives its destination's base the tag bit when any of its locals is tainted, and, as the alias
//!   rule, its source's base the destination's tag bit;
//! - a call writes into its destination, when taint reaches the result (`ret_in`), the callee's return local's bits when
//!   the reach follows the callee (`follows`); for a manifest root (`root_fn`), both own bits and the tag bit only when
//!   an argument's tag bit is set (ct-check's theorem, `ct_out`, gives two runs whose secret arguments have one shape
//!   (`shape_eq`: the same variants, the same lengths) outputs of one shape, so a root's result tags depend only on its
//!   arguments' tags); else every bit; gives the callee's parameter `k + 1` argument `k`'s bits;
//!   and gives argument `k`'s base local, when it is not free or is read through a part, the callee's parameter's tag bit
//!   (followed), or else the tag bit when the call may write through it (`kcond`) and its type reaches an enum;
//! - a drop gives its glue's parameter (a pointer to the place) the place's location as own bits and its local's tag bit;
//!   and gives the place's local, when the value is not free (`dfree`), the glue's parameter's tag bit
//!   (followed), or else the tag bit when taint enters the drop or its glue originates it (`drop_in`) and its type
//!   reaches an enum: the glue writes through the borrows the value holds, as a callee through its arguments;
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

pub open spec fn afuel() -> nat { 6 }

pub open spec fn efuel() -> nat { 12 }

/// Local `l`'s type reaches no enum.
pub open spec fn lef(m: MirCrate, b: Body, l: nat) -> bool { l < b.locals@.len() && enum_free(m, b.locals@[l as int].ty, efuel()) }

// ------------------------------------------------------------------ the tables and what a read yields

/// The kind tables of one dump, per (fn, local) as `t`.
pub ghost struct KTabs {
    pub o: Seq<Seq<bool>>,
    pub p: Seq<Seq<bool>>,
    pub k: Seq<Seq<bool>>,
}

/// A value's bits: (own byte that is no address, own address byte, reached tag).
pub type KV = (bool, bool, bool);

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

/// Where place `p` lies may depend on a secret: its local's own address under a `Deref`, an address behind it under a
/// second, or a tainted index.
pub open spec fn kld(t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place) -> bool {
    ||| nd(p.projection@) >= 1 && kb(t, kt.p, i, p.local as nat)
    ||| nd(p.projection@) >= 2 && in_t(t, i as int, p.local as int)
    ||| any_t(t, i, idx_locals(p.projection@))
}

/// What a read of place `p` of fn `i` (body `b`) yields.
pub open spec fn krd(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place) -> KV {
    let y = p.local as nat;
    let l = kld(t, kt, i, p);
    let o0 = nd(p.projection@) == 0;
    if len_place(m, tp, b, p) {
        let v = any_t(t, i, idx_locals(p.projection@));
        (v, v, v)
    } else {
        match tplace_ty(m, b, p) {
            Some(u) => (
                !addr_ty(m, u, afuel()) && ((if o0 { kb(t, kt.o, i, y) } else { in_t(t, i as int, y as int) }) || l),
                !ptr_free(m, u, pfuel()) && ((if o0 { kb(t, kt.p, i, y) } else { in_t(t, i as int, y as int) }) || l),
                !enum_free(m, u, efuel()) && (kb(t, kt.k, i, y) || l),
            ),
            None => {
                let v = in_t(t, i as int, y as int) || l;
                (v, v, v)
            },
        }
    }
}

/// What an operand yields (a constant: nothing secret).
pub open spec fn kop(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, o: Operand) -> KV {
    match o { Operand::Copy(p) => krd(m, tp, b, t, kt, i, p), Operand::Move(p) => krd(m, tp, b, t, kt, i, p), _ => (false, false, false) }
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
    )
}

/// A computed value: every own byte may carry any operand's own bytes; it reaches the operands' tags.
pub open spec fn kbin(x: KV, y: KV) -> KV { (own(x) || own(y), own(x) || own(y), x.2 || y.2) }

/// A cast that may read an enum's tag out of other bytes, or make other bytes of one: either side's type reaches an enum
/// (or the operand's type is not found).
pub open spec fn pun(m: MirCrate, b: Body, o: Operand, ty: Ty) -> bool {
    !enum_free(m, ty, efuel()) || match crate::taint::op_ty(m, b, o) { Some(s) => !enum_free(m, s, efuel()), None => true }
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

/// The rvalue (assigned to `p`) is a pun.
pub open spec fn rv_pun(m: MirCrate, b: Body, rv: Rvalue, p: Place) -> bool {
    match rv { Rvalue::Cast(_, o, ty) => pun(m, b, o, ty), Rvalue::Aggregate(ak, _) => agg_pun(m, b, ak, p), _ => false }
}

/// A borrow of place `q`: its address depends on where `q` lies; it reaches what `q`'s local reaches.
pub open spec fn kref(t: Seq<Seq<bool>>, kt: KTabs, i: nat, q: Place) -> KV {
    let l = kld(t, kt, i, q);
    (l, l, kb(t, kt.k, i, q.local as nat) || l)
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
            (own(x), own(x), x.2 || (pun(m, b, o, ty) && any_t(t, i, op_locals(o))))
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => {
            let v = any_t(t, i, op_idx(o));
            (v, v, v)
        },
        Rvalue::UnaryOp(_, o) => {
            let x = kop(m, tp, b, t, kt, i, o);
            (own(x), own(x), x.2)
        },
        Rvalue::BinaryOp(_, x, y) => kbin(kop(m, tp, b, t, kt, i, x), kop(m, tp, b, t, kt, i, y)),
        Rvalue::CheckedBinaryOp(_, x, y) => kbin(kop(m, tp, b, t, kt, i, x), kop(m, tp, b, t, kt, i, y)),
        Rvalue::Aggregate(ak, os) => {
            let x = kops(m, tp, b, t, kt, i, os@);
            if agg_pun(m, b, ak, p) { (own(x), own(x), x.2 || any_t(t, i, ops_locals(os@))) } else { x }
        },
        Rvalue::Ref(_, _, q) => kref(t, kt, i, q),
        Rvalue::AddressOf(_, q) => kref(t, kt, i, q),
        Rvalue::Reborrow(_, _, q) => kref(t, kt, i, q),
        Rvalue::Discriminant(q) => {
            let w = kdisc(t, kt, i, q);
            (w, w, false)
        },
        Rvalue::Len(q) => {
            let v = any_t(t, i, idx_locals(q.projection@));
            (v, v, v)
        },
        Rvalue::ThreadLocalRef(_) => (false, false, false),
        Rvalue::Unknown(_) => (true, true, true),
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
pub open spec fn kany(v: KV) -> bool { v.0 || v.1 || v.2 }

/// The bits a write of `v` into `p` leaves: all of them, when any is set and the write is a pun.
pub open spec fn wv(m: MirCrate, b: Body, p: Place, v: KV) -> KV {
    if wpun(m, b, p) { (kany(v), kany(v), kany(v)) } else { v }
}

/// A write of bits `v0` into place `p` of fn `i` (body `b`): every write goes through here, so a pun is never typed by
/// its value alone (`lemma_kwrite_pun`).
pub open spec fn kwrite(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place, v0: KV) -> bool {
    let v = wv(m, b, p, v0);
    let z = p.local as nat;
    let l = kld(t, kt, i, p);
    let o0 = nd(p.projection@) == 0;
    &&& o0 && (v.0 || l) ==> km(t, kt.o, i, z)
    &&& o0 && (v.1 || l) ==> km(t, kt.p, i, z)
    &&& v.2 || l ==> km(t, kt.k, i, z)
}

/// The alias rule's tags: when place local `z` is not free, each base local of the rvalue a write through `z` may land in
/// takes `z`'s tag bit, and `z`'s taint after a pun.
pub open spec fn kback(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, rv: Rvalue, p: Place) -> bool {
    !lfree(m, b, z) ==> forall|k: int| 0 <= k < rv_bases(rv).len() && alias_ok(m, b, rv, #[trigger] rv_bases(rv)[k])
        && (kb(t, kt.k, i, z) || (rv_pun(m, b, rv, p) && in_t(t, i as int, z as int))) ==> km(t, kt.k, i, rv_bases(rv)[k])
}

/// A borrow, into not-free local `z`, of place `q` in its local's own storage: what is written through `z` lands in that
/// storage, so the local takes both own bits from `z`'s taint.
pub open spec fn kob(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, q: Place) -> bool {
    !lfree(m, b, z) && nd(q.projection@) == 0 && in_t(t, i as int, z as int) ==> km(t, kt.o, i, q.local as nat) && km(t, kt.p, i, q.local as nat)
}

pub open spec fn kown_back(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, z: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Ref(_, _, q) => kob(m, b, t, kt, i, z, q),
        Rvalue::AddressOf(_, q) => kob(m, b, t, kt, i, z, q),
        Rvalue::Reborrow(_, _, q) => kob(m, b, t, kt, i, z, q),
        _ => true,
    }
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
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } => kwrite(m, b, t, kt, i, place, (false, false, false)),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => k_cno(m, b, t, kt, i, c),
        _ => true,
    }
}

/// Fn `j` is a manifest root with a body: ct-check runs it, and its CT theorem (`pipeline::ct_out`) gives two runs on
/// arguments of equal shape (`ctcore::ct::shape_eq`: the same enum variants, at every depth, and the same lengths) results
/// of equal shape, so a root's result reveals no tag its arguments do not.
pub open spec fn root_fn(m: MirCrate, pol: Policy, j: nat) -> bool { inst_body(m, j) is Some && root_path(pol, fn_path(m, j)) }

/// What a call yields into its destination: nothing unless taint reaches the result (`ret_in`); then the callee's return
/// local's bits when the reach follows it; a root's own bytes, and its tags only when an argument's may be secret (a
/// buffer's length is public, spec D7, so equal tags are equal shapes: `root_fn`); else every bit.
pub open spec fn kret(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body, func: Operand, args: Seq<Operand>) -> KV {
    let rc = ret_in(m, pol, tp, t, o, i, func, args);
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) { (rc && kb(t, kt.o, j, 0), rc && kb(t, kt.p, j, 0), rc && kb(t, kt.k, j, 0)) }
            else if root_fn(m, pol, j) { (rc, rc, rc && kops(m, tp, b, t, kt, i, args).2) }
            else { (rc, rc, rc) },
        None => (rc, rc, rc),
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

pub open spec fn k_call(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    &&& kwrite(m, b, t, kt, i, dest, kret(m, pol, tp, t, o, kt, i, b, func, args))
    &&& match call_target(m, func, args.len()) {
        Some(j) => inst_body(m, j) is Some ==> forall|k: int| 0 <= k < args.len() ==> {
            let x = #[trigger] kop(m, tp, b, t, kt, i, args[k]);
            &&& x.0 ==> km(t, kt.o, j, (k + 1) as nat)
            &&& x.1 ==> km(t, kt.p, j, (k + 1) as nat)
            &&& x.2 ==> km(t, kt.k, j, (k + 1) as nat)
        },
        None => true,
    }
    &&& forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_base(args[k]).len()
        && (!lfree(m, b, #[trigger] op_base(args[k])[q]) || op_proj(args[k]))
        && kback_in(m, pol, tp, t, o, kt, i, b, func, args, dest, k, op_base(args[k])[q]) ==> km(t, kt.k, i, op_base(args[k])[q])
}

/// The dropped place's local takes the tag bit from its glue `g` (`kback_in`'s argument route).
pub open spec fn kdrop_back(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body, g: nat, p: Place) -> bool {
    if follows(m, pol, tp, g) { kb(t, kt.k, g, 1) } else { drop_in(t, o, i, g, p) && !lef(m, b, p.local as nat) }
}

/// A drop: its glue's parameter (a pointer to the place) takes the place's location as own bits, and its local's tag bit;
/// the place's local, the value not `dfree`, takes the glue's back (`kdrop_back`).
pub open spec fn k_drop(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(g)) => {
            &&& inst_body(m, g) is Some ==> {
                let l = kld(t, kt, i, p);
                &&& l ==> km(t, kt.o, g, 1) && km(t, kt.p, g, 1)
                &&& kb(t, kt.k, i, p.local as nat) || l ==> km(t, kt.k, g, 1)
            }
            &&& !dfree(m, b, p) && kdrop_back(m, pol, tp, t, o, kt, i, b, g, p)
                ==> km(t, kt.k, i, p.local as nat)
        },
        _ => true,
    }
}

pub open spec fn k_term(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => k_call(m, pol, tp, t, o, kt, i, b, func, args@, destination),
        TerminatorKind::Drop { place, .. } => k_drop(m, pol, tp, t, o, kt, i, b, place),
        _ => true,
    }
}

pub open spec fn k_fn(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> k_stmt(m, tp, t, kt, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> k_term(m, pol, tp, t, o, kt, i, b, #[trigger] b.blocks@[bb].terminator.kind)
}

/// **The kinds are closed**: every source has every bit, and every analysed fn is closed under the rules.
pub open spec fn k_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs) -> bool {
    &&& forall|i: nat, l: nat| #[trigger] src_node(m, tp, i, l) ==> km(t, kt.o, i, l) && km(t, kt.p, i, l) && km(t, kt.k, i, l)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> k_fn(m, pol, tp, t, o, kt, i, inst_body(m, i)->Some_0)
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
    ensures ({ let v = krd(m, tp, b, t, kt, i, p); (v.0 || v.1 || v.2) ==> any_t(t, i, place_locals(p)) }),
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
    ensures ({ let v = kop(m, tp, b, t, kt, i, o); (v.0 || v.1 || v.2) ==> any_t(t, i, op_locals(o)) }),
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
