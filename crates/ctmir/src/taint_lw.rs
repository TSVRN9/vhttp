//! The secret-reach check's length writes (verified against `taint::len_write_ok`): an assignment of an analysed fn
//! writes nothing tainted into a `length` entry's field, so the read rule's premise (spec D7: a buffer's length is
//! public) is checked where the field is written rather than reviewed.
use crate::look::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::policy::Policy;
#[allow(unused_imports)]
use crate::taint::*;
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
    true
}

} // verus!
