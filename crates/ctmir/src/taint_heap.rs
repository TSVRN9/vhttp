//! The secret-reach check's calls into the heap model (`sem_heap`, CT-PROVE5). A fn with no body that the model has a
//! row for (`taint::hmod`) and that no `exclude` names is allowed when reached (`taint::allowed`), because the model says
//! what it does: its work, the memory it touches and the address it returns depend only on the heap's shape and the
//! arguments `sem_heap::hshape` names (`lemma_heap_shape`). So at every call of one, in every analysed fn
//! (`hsites_ok`, a conjunct of `taint::verdict`): the call has the row's arity, no argument the work depends on has an
//! own byte that may be secret (`kown`: a layout's sizes and alignment, a pointer's address, `write_bytes`' count), and
//! a `write_bytes` that may write a tainted byte writes it into memory of a type that holds no `length` struct
//! (`len_free`, the `length` rule's write check, `taint::len_write_ok`, for the model's one byte writer: `realloc`'s copy
//! keeps the bytes it copies, as a typed copy does, and `alloc_zeroed` writes zeros).
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::*;
use crate::sem_heap::HeapFn;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
#[allow(unused_imports)]
use crate::taint_kx::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

/// `write_bytes`' destination points to a type that holds no `length` struct.
pub open spec fn wb_len_free(m: MirCrate, tp: TPol, b: Body, d: Operand) -> bool {
    crate::taint::op_ty(m, b, d) matches Some(pt) && rigid(m, pt) matches Some(RigidTy::RawPtr(e, _)) && len_free(m, tp, e, lfuel())
}

/// A call of fn `i` (body `b`) into a modeled fn that no `exclude` names keeps to the model's terms.
pub open spec fn hcall_ok(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, func: Operand, args: Seq<Operand>) -> bool {
    match call_target(m, func, args.len()) {
        Some(j) => match hmod(m, j) {
            Some(f) => !(has(tp.excludes@, fn_path(m, j))) ==> hterms(m, tp, b, t, kt, i, f, args),
            None => true,
        },
        None => true,
    }
}

/// **Every call of analysed fn `i` into the heap model keeps to its terms.**
pub open spec fn hsites_ok(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, i: nat, b: Body) -> bool {
    forall|bb: int| 0 <= bb < b.blocks@.len() ==> match (#[trigger] b.blocks@[bb]).terminator.kind {
        TerminatorKind::Call { func, args, .. } => hcall_ok(m, tp, b, t, kt, i, func, args@),
        _ => true,
    }
}

fn x_wb_len_free(m: &MirCrate, tp: &TPol, b: &Body, d: &Operand) -> (r: bool)
    ensures r ==> wb_len_free(*m, *tp, *b, *d),
{
    match crate::taint_flow::x_op_ty(m, b, d) {
        Some(pt) => match crate::look::x_rigid(m, pt) {
            Some(RigidTy::RawPtr(e, _)) => crate::taint_len::x_len_free(m, tp, *e, 8),
            _ => false,
        },
        None => false,
    }
}

/// The model's terms for one call of `f` from fn `i` (body `b`).
pub open spec fn hterms(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, f: HeapFn, args: Seq<Operand>) -> bool {
    &&& args.len() == harity(f)
    &&& forall|k: int| 0 <= k < args.len() && hshape(f, k as nat) ==> !kown(m, tp, b, t, kt, i, #[trigger] args[k])
    &&& (f is WriteBytes && any_t(t, i, op_locals(args[1])) ==> wb_len_free(m, tp, b, args[0]))
}

fn hterms_x(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, f: HeapFn, args: &Vec<Operand>,
    tm: &mut TyM) -> (r: bool)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r ==> hterms(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, f, args@),
{
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    if args.len() != crate::sem_heap::x_harity(f) { return false; }
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), rpre(t@, off@, *kx, i), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@),
            forall|q: int| 0 <= q < k && hshape(f, q as nat) ==> !kown(*m, *tp, *b, tv, kv, i as nat, #[trigger] args@[q]),
        decreases args.len() - k,
    {
        if crate::sem_heap::x_hshape(f, k) {
            let x = x_kop(m, tp, b, t, kx, off, i, &args[k], tm);
            if x.0 || x.1 { return false; }
        }
        k += 1;
    }
    if let HeapFn::WriteBytes = f {
        if x_op_t(t, off, i, &args[1]) && !x_wb_len_free(m, tp, b, &args[0]) { return false; }
    }
    true
}

/// Fn `i`'s first block whose call breaks `hcall_ok` (`None`: `hsites_ok` holds); and, for the `exclude` hygiene, each
/// modeled fn called against the model's terms, excluded or not, set in `bad`.
pub fn hsites_x(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, kx: &KX,
    i: usize, b: &Body, tm: &mut TyM, bad: &mut Vec<bool>) -> (r: Option<usize>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), inst_body(*m, i as nat) == Some(*b),
        kx_ok(t@, off@, *kx), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), final(bad)@.len() == old(bad)@.len(),
        r is None ==> hsites_ok(*m, *tp, tview(t@, off@), kview(*kx, off@), i as nat, *b),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); assert(off@.len() == tabs@.len() + 1); }
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    let mut first: Option<usize> = None;
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            inst_body(*m, i as nat) == Some(*b), kx_ok(t@, off@, *kx), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@),
            off@.len() == tabs@.len() + 1, bad@.len() == old(bad)@.len(),
            first is None ==> forall|x: int| 0 <= x < bb ==> match (#[trigger] b.blocks@[x]).terminator.kind {
                TerminatorKind::Call { func, args, .. } => hcall_ok(*m, *tp, *b, tv, kv, i as nat, func, args@),
                _ => true,
            },
        decreases b.blocks.len() - bb,
    {
        proof { assert(tgt_ok(*m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
        if let TerminatorKind::Call { func: _, args, .. } = &b.blocks[bb].terminator.kind {
            let tgt = match &tab.tg[bb] { Tgt::Call { cal: _, tgt } => *tgt, _ => { proof { assert(false); } None } };
            if let Some(j) = tgt {
                proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
                if let Some(f) = tabs[j].hm {
                    if !hterms_x(m, tp, b, t, kx, off, i, f, args, tm) {
                        if j < bad.len() { bad.set(j, true); }
                        if tabs[j].hx && first.is_none() { first = Some(bb); }
                    }
                }
            }
        }
        bb += 1;
    }
    first
}

} // verus!
