//! The secret-reach check's accept table (verified against `a_closed`): beside the kind tables (`taint_kind`), one bit per
//! (fn, local), counting only where `t` holds it (`kb`): a bool byte of the local's own storage may be secret. A decision
//! on a bool (a branch on it, an assert) reads one bool byte, so it is secret only when this bit is (`aown`): an accept
//! bit a `verdict` root returns beside a secret payload (`vacc`: its result tuple's bool fields, declared public) stays
//! public while the payload's own bytes (`kt.o`, which hold the bool bytes too) are secret.
//!
//! What a read of a place yields (`krd_a`): nothing when the place's type holds no bool in its own storage (`bool_free`);
//! else, in the local's own storage (no `Deref`), its bit; behind a pointer, `t` (deep); and set where the location depends
//! on a secret (`kld`).
//!
//! The rules, in every analysed fn (one with a body that is no manifest root):
//! - an assignment into a place with no `Deref` writes its rvalue's bit (`arv`) into the place local, and the location's
//!   (`a_write`): a use, what it reads; a cast, a unary or binary op, any own byte of its operands (`kown`, which reads
//!   bool bytes too) or their bool bytes; an aggregate, its operands' bits (a pun, `agg_pun`, also their own bytes); a
//!   borrow, its location; a `Discriminant`, `kdisc`; a `Len` or `PtrMetadata`, its index locals; one the mirror does not
//!   know, set. A write behind a pointer lands in memory `t` covers;
//! - a borrow of a local's own storage into a local that is not free and is tainted gives that local the bit (what is
//!   written through the pointer lands there: `kob`'s rule);
//! - a `SetDiscriminant` writes its location's bit;
//! - a call writes into its destination, when taint reaches the result (`ret_in`), the callee's return local's bit when
//!   the reach follows the callee, nothing when the callee is a `vacc` root, else the bit; and gives the callee's parameter
//!   `k + 1` argument `k`'s bit;
//! - a source has it.
//!
//! Drops need no rule: a drop glue's parameter is a pointer, whose own storage holds no bool. `lemma_krd_a_t` shows a bit
//! is read only from a tainted local, so the flow test stays a relaxation of `flow_ok` (`taint_kind::lemma_flow_kflow`).
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ types

/// The type's own storage holds no bool, within `fuel` levels: a scalar that is no bool, `str`, `!`, a fn, a pointer; or a
/// pattern type, an array, a slice, a tuple, a struct or an enum built of such (a pointer's pointee is not own storage).
pub open spec fn bool_free(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never
                | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::RawPtr(_, _) | RigidTy::Ref(_, _, _) => true,
                RigidTy::Pat(e, _) => bool_free(m, e, f),
                RigidTy::Array(e, _) => bool_free(m, e, f),
                RigidTy::Slice(e) => bool_free(m, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> bool_free(m, #[trigger] ts@[k], f),
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => (a.kind is Struct || a.kind is Enum)
                        && forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
                            ==> bool_free(m, #[trigger] a.variants@[v].fields@[k], f),
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

pub open spec fn bfuel() -> nat { 12 }

/// An accept tuple: a tuple with a bool field, each field a bool or `bool_free` (its bool bytes are its bool fields).
pub open spec fn acc_ty(m: MirCrate, t: Ty) -> bool {
    match rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => (exists|k: int| 0 <= k < ts@.len() && rigid(m, #[trigger] ts@[k]) == Some(RigidTy::Bool))
            && forall|k: int| 0 <= k < ts@.len() ==> rigid(m, #[trigger] ts@[k]) == Some(RigidTy::Bool) || bool_free(m, ts@[k], bfuel()),
        _ => false,
    }
}

/// Fn `j` is a `verdict` root whose result is an accept tuple: a manifest root a `verdict` entry names (ct-check runs its
/// body); its result's bool fields are accept bits, declared public by the entry, beside a payload that stays secret.
pub open spec fn vacc(m: MirCrate, pol: Policy, tp: TPol, j: nat) -> bool {
    &&& root_path(pol, fn_path(m, j)) && has(tp.verdicts@, fn_path(m, j))
    &&& inst_body(m, j) matches Some(b) && b.locals@.len() > 0 && acc_ty(m, b.locals@[0].ty)
}

// ------------------------------------------------------------------ reads

/// What a read of place `p` of fn `i` (body `b`) yields of bool bytes.
pub open spec fn krd_a(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, p: Place) -> bool {
    let y = p.local as nat;
    let l = kld(t, kt, i, p);
    match tplace_ty(m, b, p) {
        Some(u) => !bool_free(m, u, bfuel()) && ((if nd(p.projection@) == 0 { kb(t, at, i, y) } else { in_t(t, i as int, y as int) }) || l),
        None => in_t(t, i as int, y as int) || l,
    }
}

pub open spec fn kop_a(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, o: Operand) -> bool {
    match o { Operand::Copy(p) => krd_a(m, b, t, kt, at, i, p), Operand::Move(p) => krd_a(m, b, t, kt, at, i, p), _ => false }
}

pub open spec fn kops_a(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, os: Seq<Operand>) -> bool {
    exists|k: int| 0 <= k < os.len() && #[trigger] kop_a(m, b, t, kt, at, i, os[k])
}

/// A computed value's bool bytes: any own byte or bool byte of the operand.
pub open spec fn kmix_a(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, o: Operand) -> bool {
    kown(m, tp, b, t, kt, i, o) || kop_a(m, b, t, kt, at, i, o)
}

/// What rvalue `rv`, assigned to `p`, yields of bool bytes.
pub open spec fn arv(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, rv: Rvalue, p: Place) -> bool {
    match rv {
        Rvalue::Use(o, _) => kop_a(m, b, t, kt, at, i, o),
        Rvalue::Repeat(o, _) => kop_a(m, b, t, kt, at, i, o),
        Rvalue::CopyForDeref(q) => krd_a(m, b, t, kt, at, i, q),
        Rvalue::Cast(_, o, _) => kmix_a(m, tp, b, t, kt, at, i, o),
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => any_t(t, i, op_idx(o)),
        Rvalue::UnaryOp(_, o) => kmix_a(m, tp, b, t, kt, at, i, o),
        Rvalue::BinaryOp(_, x, y) => kmix_a(m, tp, b, t, kt, at, i, x) || kmix_a(m, tp, b, t, kt, at, i, y),
        Rvalue::CheckedBinaryOp(_, x, y) => kmix_a(m, tp, b, t, kt, at, i, x) || kmix_a(m, tp, b, t, kt, at, i, y),
        Rvalue::Aggregate(ak, os) => kops_a(m, b, t, kt, at, i, os@) || (agg_pun(m, b, ak, p) && own(kops(m, tp, b, t, kt, i, os@))),
        Rvalue::Ref(_, _, q) => kld(t, kt, i, q),
        Rvalue::AddressOf(_, q) => kld(t, kt, i, q),
        Rvalue::Reborrow(_, _, q) => kld(t, kt, i, q),
        Rvalue::Discriminant(q) => kdisc(t, kt, i, q),
        Rvalue::Len(q) => any_t(t, i, idx_locals(q.projection@)),
        Rvalue::ThreadLocalRef(_) => false,
        Rvalue::Unknown(_) => true,
    }
}

/// The place's type is `bool`: every byte of it is a bool byte.
pub open spec fn place_bool(m: MirCrate, b: Body, p: Place) -> bool {
    tplace_ty(m, b, p) matches Some(u) && rigid(m, u) == Some(RigidTy::Bool)
}

/// **What a decision on operand `o` reads of its own bytes**: a bool's, its bool byte (`kop_a`); else any own byte
/// (`kown`).
pub open spec fn aown(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, o: Operand) -> bool {
    match o {
        Operand::Copy(p) => if place_bool(m, b, p) { krd_a(m, b, t, kt, at, i, p) } else { kown(m, tp, b, t, kt, i, o) },
        Operand::Move(p) => if place_bool(m, b, p) { krd_a(m, b, t, kt, at, i, p) } else { kown(m, tp, b, t, kt, i, o) },
        _ => kown(m, tp, b, t, kt, i, o),
    }
}

// ------------------------------------------------------------------ the rules

/// A write of bit `v` into place `p` of fn `i`: into the place local when the place has no `Deref`.
/// `kv` is the write's kind bits: a pun (`wpun`) writes bool bytes from any of them.
pub open spec fn a_write(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, p: Place, v: bool, kv: KV) -> bool {
    nd(p.projection@) == 0 && (v || (wpun(m, b, p) && kany(kv)) || kld(t, kt, i, p)) ==> km(t, at, i, p.local as nat)
}

/// A borrow, into not-free local `z`, of a place in its local's own storage: what is written through `z` lands there.
pub open spec fn a_ob(m: MirCrate, b: Body, t: Seq<Seq<bool>>, at: Seq<Seq<bool>>, i: nat, z: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::Ref(_, _, q) => !lfree(m, b, z) && nd(q.projection@) == 0 && in_t(t, i as int, z as int) ==> km(t, at, i, q.local as nat),
        Rvalue::AddressOf(_, q) => !lfree(m, b, z) && nd(q.projection@) == 0 && in_t(t, i as int, z as int) ==> km(t, at, i, q.local as nat),
        Rvalue::Reborrow(_, _, q) => !lfree(m, b, z) && nd(q.projection@) == 0 && in_t(t, i as int, z as int) ==> km(t, at, i, q.local as nat),
        _ => true,
    }
}

pub open spec fn a_stmt(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => a_write(m, b, t, kt, at, i, p, arv(m, tp, b, t, kt, at, i, rv, p), krv(m, tp, b, t, kt, i, rv, p))
            && a_ob(m, b, t, at, i, p.local as nat, rv),
        StatementKind::SetDiscriminant { place, variant_index: _ } => a_write(m, b, t, kt, at, i, place, false, (false, false, false)),
        _ => true,
    }
}

/// What a call yields into its destination's bool bytes: nothing unless taint reaches the result (`ret_in`); then the
/// callee's return local's bit when the reach follows it, nothing for a `vacc` root (its bool fields are declared public
/// and its other fields hold none), else the bit.
pub open spec fn aret(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, at: Seq<Seq<bool>>, i: nat, func: Operand, args: Seq<Operand>) -> bool {
    let rc = ret_in(m, pol, tp, t, o, i, func, args);
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) { rc && kb(t, at, j, 0) } else if vacc(m, pol, tp, j) { false } else { rc },
        None => rc,
    }
}

pub open spec fn a_call(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    &&& a_write(m, b, t, kt, at, i, dest, aret(m, pol, tp, t, o, at, i, func, args), kret(m, pol, tp, t, o, kt, i, b, func, args))
    &&& match call_target(m, func, args.len()) {
        Some(j) => inst_body(m, j) is Some ==> forall|k: int| 0 <= k < args.len() && #[trigger] kop_a(m, b, t, kt, at, i, args[k])
            ==> km(t, at, j, (k + 1) as nat),
        None => true,
    }
}

pub open spec fn a_term(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => a_call(m, pol, tp, t, o, kt, at, i, b, func, args@, destination),
        _ => true,
    }
}

pub open spec fn a_fn(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> a_stmt(m, tp, t, kt, at, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> a_term(m, pol, tp, t, o, kt, at, i, b, #[trigger] b.blocks@[bb].terminator.kind)
}

/// **The accept table is closed**: every source has the bit, and every analysed fn is closed under the rules.
pub open spec fn a_closed(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, at: Seq<Seq<bool>>) -> bool {
    &&& forall|i: nat, l: nat| #[trigger] src_node(m, tp, i, l) ==> km(t, at, i, l)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> a_fn(m, pol, tp, t, o, kt, at, i, inst_body(m, i)->Some_0)
}

// ------------------------------------------------------------------ every bit is tainted

/// A place read yields a secret bool byte only when one of its locals is tainted.
pub proof fn lemma_krd_a_t(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, p: Place)
    ensures krd_a(m, b, t, kt, at, i, p) ==> any_t(t, i, place_locals(p)),
{
    let ls = place_locals(p);
    assert(ls[0] == p.local as nat);
    if any_t(t, i, idx_locals(p.projection@)) {
        let k = choose|k: int| 0 <= k < idx_locals(p.projection@).len() && in_t(t, i as int, #[trigger] idx_locals(p.projection@)[k] as int);
        assert(ls[k + 1] == idx_locals(p.projection@)[k]);
    }
}

/// A decision's operand yields a secret own byte only when one of its locals is tainted.
pub proof fn lemma_aown_t(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, o: Operand)
    ensures aown(m, tp, b, t, kt, at, i, o) ==> any_t(t, i, op_locals(o)),
{
    lemma_kop_t(m, tp, b, t, kt, i, o);
    match o {
        Operand::Copy(p) => lemma_krd_a_t(m, b, t, kt, at, i, p),
        Operand::Move(p) => lemma_krd_a_t(m, b, t, kt, at, i, p),
        _ => {},
    }
}

} // verus!
