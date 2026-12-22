//! `sem_eff_agree::plain`, checked (`x_plain`): the closure `lower_inst` translates is `sem`'s closed set, and a look at each block that is
//! reached finds no std model or policy row that stands for a body, no reference to memory with an `UnsafeCell`, and the few casts `plain_rv` bounds.
use crate::eval_tab::*;
use crate::look::{x_is_leaf, x_vec_int};
#[cfg(verus_keep_ghost)]
use crate::lower::FnInfo;
use crate::lower_fn::{lower_inst, reach};
#[cfg(verus_keep_ghost)]
use crate::lower_fn::{idx_of, lemma_from_closed, lemma_marks};
use crate::lower_term::Keys;
use crate::mir::*;
use crate::policy::Policy;
#[cfg(verus_keep_ghost)]
use crate::policy::cpol;
#[cfg(verus_keep_ghost)]
use crate::rel::{marks, ord_set, ords};
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::{body_fn, plain, plain_rv, plain_stmt, plain_term, same_mut};
use crate::sem_eff_okx::{x_leaf_of, x_rust_call};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_xt::cx_ok;
use crate::sem_eff_xt::{x_frozen, x_pointee, x_rigid, Cx};
use vstd::prelude::*;

verus! {

fn x_body_fn(c: &Cx, pol: &Policy, j: usize, g: &GenericArgs) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> body_fn(*c.m, cpol(*pol), j as nat, *g),
{
    j < c.m.insts.len() && !x_is_leaf(c.m, pol, c.m.insts[j].key.as_slice(), g) && !x_rust_call(&c.m.insts[j]) && x_leaf_of(&c.m.insts[j]).is_none()
}

fn x_plain_term(c: &Cx, pol: &Policy, b: &Body, t: &TerminatorKind) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> plain_term(*c.m, cpol(*pol), *b, *t),
{
    match t {
        TerminatorKind::Call { func, target, .. } => target.is_none() || match t_callee_of(c.m, &c.tb, func) { Some((j, g)) => x_body_fn(c, pol, j, g), None => true },
        TerminatorKind::Drop { place, .. } => {
            let t = match t_place_ty(c.m, &c.tb, b, place) { Some(t) => t, None => return true };
            let d = match t_drop_row(c.m, &c.tb, t) { Some(d) => d, None => return true };
            if d.empty { return true; }
            if x_vec_int(c.m, t) { return false; }
            let j = match t_inst_idx(c.m, &c.tb, d.glue) { Some(j) => j, None => return true };
            let gb = match t_inst_body(c.m, &c.tb, j) { Some(gb) => gb, None => return true };
            j < c.m.insts.len() && gb.locals.len() > 1 && x_leaf_of(&c.m.insts[j]).is_none() && matches!(x_pointee(c, gb.locals[1].ty), Some(u) if u == t)
        },
        _ => true,
    }
}

fn x_same_mut(c: &Cx, t: Ty, u: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> same_mut(*c.m, t, u),
{
    match (x_rigid(c, t), x_rigid(c, u)) {
        (Some(RigidTy::Ref(_, _, Mutability::Not)), Some(RigidTy::Ref(_, _, Mutability::Not))) => true,
        (Some(RigidTy::Ref(_, _, Mutability::Mut)), Some(RigidTy::Ref(_, _, Mutability::Mut))) => true,
        _ => false,
    }
}

fn x_plain_stmt(c: &Cx, b: &Body, s: &Statement) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> plain_stmt(*c.m, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(_, Rvalue::Ref(_, BorrowKind::Shared, p)) => match t_place_ty(c.m, &c.tb, b, p) { Some(t) => x_frozen(c, t, c.fuel), None => true },
        StatementKind::Assign(_, Rvalue::Cast(CastKind::Subtype, x, to)) => matches!(t_op_ty(c.m, &c.tb, b, x), Some(u) if u == *to),
        StatementKind::Assign(_, Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize), x, to)) => match t_op_ty(c.m, &c.tb, b, x) { Some(t) => x_same_mut(c, t, *to), None => true },
        _ => true,
    }
}

/// Block `k` of `b`, as `plain` asks.
pub open spec fn plain_blk(m: MirCrate, pol: CallPolicy, b: Body, k: int) -> bool {
    plain_term(m, pol, b, b.blocks@[k].terminator.kind) && forall|i: int| 0 <= i < b.blocks@[k].statements@.len() ==> plain_stmt(m, b, #[trigger] b.blocks@[k].statements@[i])
}

fn x_plain_blk(c: &Cx, pol: &Policy, b: &Body, k: usize) -> (r: bool)
    requires cx_ok(*c), k < b.blocks@.len(),
    ensures r ==> plain_blk(*c.m, cpol(*pol), *b, k as int),
{
    let bl = &b.blocks[k];
    if !x_plain_term(c, pol, b, &bl.terminator.kind) { return false; }
    for i in 0..bl.statements.len()
        invariant cx_ok(*c), *bl == b.blocks@[k as int], forall|l: int| 0 <= l < i ==> plain_stmt(*c.m, *b, #[trigger] bl.statements@[l]),
    {
        if !x_plain_stmt(c, b, &bl.statements[i]) { return false; }
    }
    true
}

/// The blocks `s` of `insts[j]`, closed under what they lead to, are plain.
pub open spec fn plain_fn(m: MirCrate, pol: CallPolicy, j: nat, s: Seq<bool>) -> bool {
    inst_body(m, j) matches Some(b) && b.spread_arg is None && s.len() == b.blocks@.len() && marks(s).contains(0)
        && forall|k: int| 0 <= k < s.len() && #[trigger] s[k] ==> succs_in(b.blocks@[k].terminator.kind, marks(s)) && plain_blk(m, pol, b, k)
}

fn x_plain_fn(c: &Cx, pol: &Policy, j: usize) -> (r: Option<Ghost<Seq<bool>>>)
    requires cx_ok(*c),
    ensures r matches Some(s) ==> plain_fn(*c.m, cpol(*pol), j as nat, s@),
{
    let b = t_inst_body(c.m, &c.tb, j)?;
    if b.spread_arg.is_some() { return None; }
    let s = reach(b)?;
    for k in 0..s.len()
        invariant cx_ok(*c), s@.len() == b.blocks@.len(), forall|i: int| 0 <= i < k && #[trigger] s@[i] ==> plain_blk(*c.m, cpol(*pol), *b, i),
    {
        if s[k] && !x_plain_blk(c, pol, b, k) { return None; }
    }
    proof { lemma_marks(s@, 0); }
    Some(Ghost(s@))
}

pub open spec fn cut(rf: spec_fn(nat) -> Set<nat>, infos: Seq<FnInfo>, ss: Seq<Seq<bool>>) -> spec_fn(nat) -> Set<nat> { |j: nat| rf(j).intersect(marks(ss[idx_of(infos, j)])) }

/// A closed set stays closed when its blocks are cut to others closed under what they lead to.
proof fn lemma_cut(m: MirCrate, pol: CallPolicy, infos: Seq<FnInfo>, rf: spec_fn(nat) -> Set<nat>, ss: Seq<Seq<bool>>)
    requires
        closed(m, pol, ord_set(ords(infos)), rf), forall|j: nat| #[trigger] ord_set(ords(infos)).contains(j) <==> exists|k: int| 0 <= k < infos.len() && #[trigger] ords(infos)[k] == j,
        ss.len() == infos.len(), forall|k: int| 0 <= k < infos.len() ==> plain_fn(m, pol, infos[k].inst as nat, #[trigger] ss[k]),
    ensures plain(m, pol, ord_set(ords(infos)), cut(rf, infos, ss)),
{
    let (s, r2) = (ord_set(ords(infos)), cut(rf, infos, ss));
    assert forall|j: nat| #[trigger] s.contains(j) implies plain_fn(m, pol, j, ss[idx_of(infos, j)]) by {
        let k = choose|k: int| 0 <= k < infos.len() && #[trigger] ords(infos)[k] == j;
        assert(infos[k].inst as nat == j);
        let h = idx_of(infos, j);
        assert(plain_fn(m, pol, infos[h].inst as nat, ss[h]));
    }
    assert forall|j: nat| #[trigger] s.contains(j) implies body_in(m, pol, s, r2, j) && inst_body(m, j)->Some_0.spread_arg is None by {
        let z = ss[idx_of(infos, j)];
        let b = inst_body(m, j)->Some_0;
        assert(plain_fn(m, pol, j, z) && body_in(m, pol, s, rf, j));
        assert forall|bb: nat| #[trigger] r2(j).contains(bb) implies bb < b.blocks@.len() && block_ok(m, pol, b, b.blocks@[bb as int]) && succs_in(b.blocks@[bb as int].terminator.kind, r2(j))
            && callees_in(m, pol, b, b.blocks@[bb as int].terminator.kind, s) by {
            assert(rf(j).contains(bb));
            lemma_marks(z, bb);
            assert(z[bb as int]);
        }
    }
    assert forall|j: nat, bb: nat| s.contains(j) && #[trigger] r2(j).contains(bb) implies ({
        let b = inst_body(m, j)->Some_0;
        let k = b.blocks@[bb as int];
        plain_term(m, pol, b, k.terminator.kind) && forall|i: int| 0 <= i < k.statements@.len() ==> plain_stmt(m, b, #[trigger] k.statements@[i])
    }) by {
        let z = ss[idx_of(infos, j)];
        assert(plain_fn(m, pol, j, z));
        lemma_marks(z, bb);
        assert(z[bb as int]);
        assert(plain_blk(m, pol, inst_body(m, j)->Some_0, bb as int));
    }
}

/// **`plain`, checked**: the closed set and its blocks, which hold `insts[i]`.
pub fn x_plain_set(c: &Cx, pol: &Policy, i: usize) -> (r: Option<(Ghost<Set<nat>>, Ghost<spec_fn(nat) -> Set<nat>>)>)
    requires cx_ok(*c),
    ensures r matches Some((s, rs)) ==> plain(*c.m, cpol(*pol), s@, rs@) && s@.contains(i as nat),
{
    if i >= c.m.insts.len() { return None; }
    let mut keys: Keys = Vec::new();
    let (p, infos) = match lower_inst(c.m, pol, i, &mut keys) { Ok(x) => x, Err(_) => return None };
    let ghost mut ss: Seq<Seq<bool>> = seq![];
    for k in 0..infos.len()
        invariant cx_ok(*c), ss.len() == k, forall|l: int| 0 <= l < k ==> plain_fn(*c.m, cpol(*pol), infos@[l].inst as nat, #[trigger] ss[l]),
    {
        let s = x_plain_fn(c, pol, infos[k].inst)?;
        proof { ss = ss.push(s@); }
    }
    let ghost rf = lemma_from_closed(*c.m, *pol, i as nat, p, infos@);
    proof {
        lemma_cut(*c.m, cpol(*pol), infos@, rf, ss);
        assert(ords(infos@)[0] == i as nat);
    }
    Some((Ghost(ord_set(ords(infos@))), Ghost(cut(rf, infos@, ss))))
}

} // verus!
