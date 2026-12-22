//! Coverage of the relative-cost run (carryover sc-budget-unticked): every item of the crate that takes `byteq`'s Budget
//! is a `cost-root` of the policy, so a budgeted fn cannot be left out of the run: `pipeline` refuses the dump and names
//! it. The run then says of each root whether its ticks pay its steps (`cost_rel_mir`) or why not.
#[allow(unused_imports)]
use crate::json::bytes_eq;
use crate::mir::*;
use crate::policy::Policy;
use vstd::prelude::*;

verus! {

pub open spec fn budget_name() -> Seq<u8> { b"byteq::budget::Budget"@ }

/// `t` is the Budget.
pub open spec fn is_budget(m: MirCrate, t: Ty) -> bool {
    exists|k: int| 0 <= k < m.adts@.len() && (#[trigger] m.adts@[k]).ty == t && m.adts@[k].name@ == budget_name()
}

/// `t` is the Budget or a reference to it.
pub open spec fn budget_ref(m: MirCrate, t: Ty) -> bool {
    is_budget(m, t) || exists|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t
        && (m.tys@[k].kind matches TyKind::RigidTy(RigidTy::Ref(_, u, _)) && is_budget(m, u))
}

pub open spec fn budget_gen(m: MirCrate, g: GenericArgKind) -> bool {
    g matches GenericArgKind::Type(u) && budget_ref(m, u)
}

/// `t` carries the Budget: itself, a reference to it, or a wrapper of either (`Tracked<&mut Budget>`).
pub open spec fn budget_ty(m: MirCrate, t: Ty) -> bool {
    budget_ref(m, t) || exists|k: int| 0 <= k < m.tys@.len() && (#[trigger] m.tys@[k]).id == t
        && (m.tys@[k].kind matches TyKind::RigidTy(RigidTy::Adt(_, gs))
            && exists|g: int| 0 <= g < gs.0@.len() && budget_gen(m, #[trigger] gs.0@[g]))
}

/// A parameter of `b` carries the Budget (locals `1..=arg_count` are the parameters).
pub open spec fn budgeted(m: MirCrate, b: Body) -> bool {
    exists|a: int| 1 <= a <= b.arg_count && a < b.locals@.len() && budget_ty(m, (#[trigger] b.locals@[a]).ty)
}

/// Item `k`, no ghost fn, is instance `i`, whose body takes the Budget.
pub open spec fn budget_item(m: MirCrate, k: int, i: int) -> bool {
    !crate::rel::item_ghost(m, k) && m.items@[k].inst == Some(m.insts@[i].id) && (m.insts@[i].body matches Some(b) && budgeted(m, b))
}

/// **Coverage**: every item that takes the Budget is a cost root. (A generic item has no instance of its own; its
/// instances are read in the program of each root that reaches them.)
pub open spec fn budget_covered(m: MirCrate, pol: Policy) -> bool {
    forall|k: int, i: int| 0 <= k < m.items@.len() && 0 <= i < m.insts@.len() && #[trigger] budget_item(m, k, i)
        ==> crate::rel::views(pol.cost_roots@).contains(m.insts@[i].key@)
}

fn is_budget_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == is_budget(*m, t),
{
    let mut k: usize = 0;
    while k < m.adts.len()
        invariant k <= m.adts@.len(), forall|q: int| 0 <= q < k ==> !((#[trigger] m.adts@[q]).ty == t && m.adts@[q].name@ == budget_name()),
        decreases m.adts.len() - k,
    {
        if m.adts[k].ty == t && bytes_eq(m.adts[k].name.as_slice(), b"byteq::budget::Budget") { return true; }
        k += 1;
    }
    false
}

fn budget_ref_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == budget_ref(*m, t),
{
    if is_budget_x(m, t) { return true; }
    let mut k: usize = 0;
    while k < m.tys.len()
        invariant k <= m.tys@.len(), !is_budget(*m, t),
            forall|q: int| 0 <= q < k ==> !((#[trigger] m.tys@[q]).id == t
                && (m.tys@[q].kind matches TyKind::RigidTy(RigidTy::Ref(_, u, _)) && is_budget(*m, u))),
        decreases m.tys.len() - k,
    {
        if m.tys[k].id == t {
            if let TyKind::RigidTy(RigidTy::Ref(_, u, _)) = &m.tys[k].kind { if is_budget_x(m, *u) { return true; } }
        }
        k += 1;
    }
    false
}

fn budget_gens_x(m: &MirCrate, gs: &Vec<GenericArgKind>) -> (r: bool)
    ensures r == exists|g: int| 0 <= g < gs@.len() && budget_gen(*m, #[trigger] gs@[g]),
{
    let mut g: usize = 0;
    while g < gs.len()
        invariant g <= gs@.len(), forall|q: int| 0 <= q < g ==> !budget_gen(*m, #[trigger] gs@[q]),
        decreases gs.len() - g,
    {
        if let GenericArgKind::Type(u) = &gs[g] { if budget_ref_x(m, *u) { assert(budget_gen(*m, gs@[g as int])); return true; } }
        g += 1;
    }
    false
}

fn budget_ty_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == budget_ty(*m, t),
{
    if budget_ref_x(m, t) { return true; }
    let mut k: usize = 0;
    while k < m.tys.len()
        invariant k <= m.tys@.len(), !budget_ref(*m, t),
            forall|q: int| 0 <= q < k ==> !((#[trigger] m.tys@[q]).id == t
                && (m.tys@[q].kind matches TyKind::RigidTy(RigidTy::Adt(_, gs))
                    && exists|g: int| 0 <= g < gs.0@.len() && budget_gen(*m, #[trigger] gs.0@[g]))),
        decreases m.tys.len() - k,
    {
        if m.tys[k].id == t {
            if let TyKind::RigidTy(RigidTy::Adt(_, gs)) = &m.tys[k].kind { if budget_gens_x(m, &gs.0) { return true; } }
        }
        k += 1;
    }
    false
}

fn budgeted_x(m: &MirCrate, b: &Body) -> (r: bool)
    ensures r == budgeted(*m, *b),
{
    let mut a: usize = 1;
    while a < b.locals.len() && a <= b.arg_count
        invariant 1 <= a, forall|q: int| 1 <= q < a && q < b.locals@.len() ==> !budget_ty(*m, (#[trigger] b.locals@[q]).ty),
        decreases b.locals.len() - a,
    {
        if budget_ty_x(m, b.locals[a].ty) { return true; }
        a += 1;
    }
    false
}

fn has_root(rs: &Vec<Vec<u8>>, p: &Vec<u8>) -> (r: bool)
    ensures r ==> crate::rel::views(rs@).contains(p@),
{
    let mut k: usize = 0;
    while k < rs.len()
        decreases rs.len() - k,
    {
        if bytes_eq(rs[k].as_slice(), p.as_slice()) {
            proof { assert(crate::rel::views(rs@)[k as int] == p@); }
            return true;
        }
        k += 1;
    }
    false
}

/// `r` is the key of one of the crate's own items: `<krate::T as Tr>::f` does not start with the crate's name, so a run
/// that selects its roots by that prefix alone would skip a trait impl's fns with no line.
pub fn own_key(m: &MirCrate, r: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < m.insts.len()
        decreases m.insts.len() - i,
    {
        if bytes_eq(m.insts[i].key.as_slice(), r.as_slice()) {
            let mut k: usize = 0;
            while k < m.items.len()
                invariant i < m.insts@.len(),
                decreases m.items.len() - k,
            {
                if let Some(d) = &m.items[k].inst { if *d == m.insts[i].id { return true; } }
                k += 1;
            }
        }
        i += 1;
    }
    false
}

/// The instance of an item that takes the Budget and is no cost root; `None` proves `budget_covered`.
pub fn uncovered(m: &MirCrate, pol: &Policy) -> (r: Option<usize>)
    ensures
        r is None ==> budget_covered(*m, *pol),
        r matches Some(k) ==> k < m.insts@.len(),
{
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            i <= m.insts@.len(),
            forall|k: int, q: int| 0 <= k < m.items@.len() && 0 <= q < i && #[trigger] budget_item(*m, k, q)
                ==> crate::rel::views(pol.cost_roots@).contains(m.insts@[q].key@),
        decreases m.insts.len() - i,
    {
        let hit = match &m.insts[i].body { Some(b) => budgeted_x(m, b), None => false };
        let mut k: usize = 0;
        while hit && k < m.items.len()
            invariant
                i < m.insts@.len(), k <= m.items@.len(),
                hit ==> forall|q: int| 0 <= q < k && #[trigger] budget_item(*m, q, i as int)
                    ==> crate::rel::views(pol.cost_roots@).contains(m.insts@[i as int].key@),
            decreases m.items.len() - k,
        {
            if let Some(d) = &m.items[k].inst {
                if *d == m.insts[i].id && !crate::lower_fn::x_item_ghost(m, k) && !has_root(&pol.cost_roots, &m.insts[i].key) { return Some(i); }
            }
            k += 1;
        }
        i += 1;
    }
    None
}

} // verus!
