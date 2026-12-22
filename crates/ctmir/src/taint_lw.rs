//! The secret-reach check's length writes (verified against `taint::len_write_ok`): an assignment of an analysed fn
//! writes nothing tainted into a `length` entry's field, so the read rule's premise (spec D7: a buffer's length is
//! public) is checked where the field is written rather than reviewed; and it views no tainted pointer as one to memory
//! that holds such a struct (`taint::pun_ok`).
use crate::json::bytes_eq;
use crate::look::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::policy::Policy;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_flow::x_op_ty;
use crate::taint_len::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

/// `nv` of what `rv` carries (`rv_carries`).
pub fn carried_x(m: &MirCrate, tp: &TPol, b: &Body, rv: &Rvalue) -> (r: Vec<usize>)
    ensures nv(r@) == rv_carries(*m, *tp, *b, *rv),
{
    let mut fl: Vec<usize> = Vec::new();
    match rv {
        Rvalue::Use(o, _) => {
            let lr = match o { Operand::Copy(q) | Operand::Move(q) => x_len_place(m, tp, b, q), _ => false };
            if lr { x_op_idx(o, &mut fl); } else { x_rv_flows(rv, &mut fl); }
        },
        Rvalue::AddressOf(_, q) | Rvalue::Ref(_, _, q) | Rvalue::Reborrow(_, _, q) => {
            if x_len_dest(m, tp, b, q) { x_idx_locals(&q.projection, &mut fl); } else { x_rv_flows(rv, &mut fl); }
        },
        _ => x_rv_flows(rv, &mut fl),
    }
    proof { assert(nv(fl@) =~= rv_carries(*m, *tp, *b, *rv)); }
    fl
}

/// Whether some local of operand `o` is tainted in row `i`.
fn op_tx(t: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == any_t(tview(t@, off@), i as nat, op_locals(*o)),
{
    let mut v: Vec<usize> = Vec::new();
    x_op_locals(o, &mut v);
    proof { assert(nv(v@) =~= op_locals(*o)); }
    any_x(t, off, i, &v)
}

/// `pl_free(m, tp, t, fuel)` (only implied).
fn x_pl_free(m: &MirCrate, tp: &TPol, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> pl_free(*m, *tp, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
        | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Never => true,
        RigidTy::RawPtr(e, _) | RigidTy::Ref(_, e, _) => x_len_free(m, tp, *e, 8),
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) => x_pl_free(m, tp, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> pl_free(*m, *tp, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_pl_free(m, tp, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, _) => match x_adt_row(m, t) {
            Some(a) => {
                if !(matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)) { return false; }
                let mut v: usize = 0;
                while v < a.variants.len()
                    invariant v <= a.variants@.len(), f + 1 == fuel,
                        forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                            ==> pl_free(*m, *tp, #[trigger] a.variants@[vv].fields@[q], f as nat),
                    decreases a.variants.len() - v,
                {
                    let fs = &a.variants[v].fields;
                    let mut k: usize = 0;
                    while k < fs.len()
                        invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields, f + 1 == fuel,
                            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                                ==> pl_free(*m, *tp, #[trigger] a.variants@[vv].fields@[q], f as nat),
                            forall|q: int| 0 <= q < k ==> pl_free(*m, *tp, #[trigger] fs@[q], f as nat),
                        decreases fs.len() - k,
                    {
                        if !x_pl_free(m, tp, fs[k], f) { return false; }
                        k += 1;
                    }
                    v += 1;
                }
                true
            },
            None => false,
        },
        _ => false,
    }
}

/// `ptee(m, tp, t, fuel)` (when it returns one).
fn x_ptee(m: &MirCrate, tp: &TPol, t: Ty, fuel: usize) -> (r: Option<Ty>)
    ensures r is Some ==> r == ptee(*m, *tp, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return None; }
    match x_rigid(m, t) {
        Some(RigidTy::RawPtr(e, _)) | Some(RigidTy::Ref(_, e, _)) => Some(*e),
        Some(RigidTy::Pat(e, _)) => x_ptee(m, tp, *e, fuel - 1),
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, t) {
            Some(a) => {
                if !matches!(a.kind, AdtKind::Struct) || a.variants.len() != 1 { return None; }
                let fs = &a.variants[0].fields;
                if fs.len() == 0 { return None; }
                let mut k: usize = 1;
                while k < fs.len()
                    invariant 1 <= k <= fs@.len(), forall|q: int| 1 <= q < k ==> pl_free(*m, *tp, #[trigger] fs@[q], lfuel()),
                    decreases fs.len() - k,
                {
                    if !x_pl_free(m, tp, fs[k], 8) { return None; }
                    k += 1;
                }
                x_ptee(m, tp, fs[0], fuel - 1)
            },
            None => None,
        },
        _ => None,
    }
}

/// `peel(m, t, fuel)`.
fn x_peel(m: &MirCrate, t: Ty, fuel: usize) -> (r: Ty)
    ensures r == peel(*m, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return t; }
    match x_rigid(m, t) {
        Some(RigidTy::Array(e, _)) | Some(RigidTy::Slice(e)) => x_peel(m, *e, fuel - 1),
        Some(RigidTy::Adt(_, ga)) => match x_adt_row(m, t) {
            Some(a) => if bytes_eq(a.name.as_slice(), b"std::mem::MaybeUninit") && ga.0.len() >= 1 {
                match &ga.0[0] { GenericArgKind::Type(e) => x_peel(m, *e, fuel - 1), _ => t }
            } else { t },
            None => t,
        },
        _ => t,
    }
}

/// `in_vec(m, b, q, e)` (only implied).
fn x_in_vec(m: &MirCrate, b: &Body, q: &Place, e: Ty) -> (r: bool)
    ensures r ==> in_vec(*m, *b, *q, e),
{
    if q.local >= b.locals.len() { return false; }
    let mut k: usize = q.projection.len();
    loop
        invariant k <= q.projection@.len(), q.local < b.locals@.len(),
            forall|j: int| k <= j < q.projection@.len() ==> #[trigger] q.projection@[j] is Field,
        decreases k,
    {
        if let Some(u) = x_ttys_along(m, b.locals[q.local].ty, &q.projection, k) {
            if x_vec_elem(m, u) == Some(e) {
                proof { assert(vec_step(*m, *b, *q, e, k as nat)); }
                return true;
            }
        }
        if k == 0 || !matches!(q.projection[k - 1], ProjectionElem::Field(_, _)) { return false; }
        k -= 1;
    }
}

/// `vec_only(m, b, s, l, e)` (only implied).
fn x_vec_only(m: &MirCrate, b: &Body, s: &Statement, l: usize, e: Ty) -> (r: bool)
    ensures r ==> vec_only(*m, *b, *s, l as nat, e),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => match rv {
            Rvalue::Use(Operand::Copy(q), _) | Rvalue::Use(Operand::Move(q), _) => p.local != l || x_in_vec(m, b, q, e),
            Rvalue::AddressOf(_, q) | Rvalue::Ref(_, _, q) | Rvalue::Reborrow(_, _, q) => p.local != l && q.local != l,
            _ => p.local != l,
        },
        _ => true,
    }
}

/// `vec_local(m, b, l, e)` (only implied).
fn x_vec_local(m: &MirCrate, b: &Body, l: usize, e: Ty) -> (r: bool)
    ensures r ==> vec_local(*m, *b, l as nat, e),
{
    if l <= b.arg_count { return false; }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> vec_only(*m, *b, #[trigger] b.blocks@[x].statements@[k], l as nat, e),
            forall|x: int| 0 <= x < bb ==> (#[trigger] b.blocks@[x].terminator.kind matches TerminatorKind::Call { destination, .. } ==> destination.local != l),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), forall|q: int| 0 <= q < k ==> vec_only(*m, *b, #[trigger] ss@[q], l as nat, e),
            decreases ss.len() - k,
        {
            if !x_vec_only(m, b, &ss[k], l, e) { return false; }
            k += 1;
        }
        if let TerminatorKind::Call { destination, .. } = &b.blocks[bb].terminator.kind {
            if destination.local == l { return false; }
        }
        bb += 1;
    }
    true
}

/// `view_ok` (only implied).
fn x_view_ok(m: &MirCrate, tp: &TPol, off: &Vec<usize>, t: &Vec<bool>, i: usize, b: &Body, o: &Operand, ty: Ty) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r ==> view_ok(*m, *tp, tview(t@, off@), i as nat, *b, *o, ty),
{
    if !op_tx(t, off, i, o) || x_pl_free(m, tp, ty, 8) { return true; }
    let e = match x_ptee(m, tp, ty, 8) { Some(e) => e, None => return false };
    if let Some(s) = x_op_ty(m, b, o) {
        if let Some(d) = x_ptee(m, tp, s, 8) {
            if x_peel(m, d, 8) == x_peel(m, e, 8) { return true; }
        }
    }
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_in_vec(m, b, p, e) || (p.projection.len() == 0 && x_vec_local(m, b, p.local, e)),
        _ => false,
    }
}

/// `pun_ok` (only implied).
fn x_pun_ok(m: &MirCrate, tp: &TPol, off: &Vec<usize>, t: &Vec<bool>, i: usize, b: &Body, p: &Place, rv: &Rvalue) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r ==> pun_ok(*m, *tp, tview(t@, off@), i as nat, *b, *p, *rv),
{
    match rv {
        Rvalue::Cast(_, o, ty) => x_view_ok(m, tp, off, t, i, b, o, *ty),
        Rvalue::Aggregate(AggregateKind::RawPtr(_, _), os) => {
            if os.len() == 0 { return true; }
            match x_tplace_ty(m, b, p) {
                Some(ty) => x_view_ok(m, tp, off, t, i, b, &os[0], ty),
                None => !op_tx(t, off, i, &os[0]),
            }
        },
        _ => true,
    }
}

/// `len_write_ok` of `p = rv` in analysed fn `i` (only implied).
#[verifier::spinoff_prover]
pub fn len_write_x(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    i: usize, b: &Body, p: &Place, rv: &Rvalue) -> (r: bool)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(),
    ensures r ==> len_write_ok(*m, *tp, tview(t@, off@), i as nat, *b, *p, *rv),
{
    proof { lemma_off_mono(off@, tabs@.len(), t@.len(), i as int, i as int); }
    if x_len_dest(m, tp, b, p) {
        let fl = carried_x(m, tp, b, rv);
        if any_x(t, off, i, &fl) { return false; }
    }
    if let Rvalue::Aggregate(_, os) = rv {
        if let Some(u) = x_tplace_ty(m, b, p) {
            if let Some(a) = x_adt_row(m, u) {
                if matches!(a.kind, AdtKind::Struct) {
                    let mut f: usize = 0;
                    while f < os.len()
                        invariant f <= os@.len(), i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
                            adt_row(*m, u) == Some(*a),
                            forall|q: int| 0 <= q < f && #[trigger] len_entry(*tp, a.name@, q as nat)
                                ==> !any_t(tview(t@, off@), i as nat, op_locals(os@[q])),
                        decreases os.len() - f,
                    {
                        if x_len_entry(tp, a.name.as_slice(), f) && op_tx(t, off, i, &os[f]) { return false; }
                        f += 1;
                    }
                }
            }
        }
    }
    if let Rvalue::Cast(_, o, ty) = rv {
        if !x_len_free(m, tp, *ty, 8) && op_tx(t, off, i, o) { return false; }
    }
    if x_len_borrow(m, tp, b, rv) && get(t, off, i, p.local) { return false; }
    x_pun_ok(m, tp, off, t, i, b, p, rv)
}

} // verus!
