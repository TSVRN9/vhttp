//! Translation validation (docs/x86/design.md §8): an untrusted producer proposes, per function, points where the MIR and
//! the machine code meet and what relates them there (`tv_cut::Cut`); the checker accepts only if every path between two points
//! keeps the relation (`tv_fun::check_fn`), and one proof turns accepted certificates into `refine::fn_refines`. Row `k`'s judgement may use
//! the other rows' claims at less MIR fuel, for the calls it makes, and the soundness proof is one induction on MIR fuel over the whole
//! table. Today's checker refuses a machine CALL and an `eff` row, so no judgement uses another row yet.
use crate::abi::World;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::eff::{eff_refines, eff_sat};
#[cfg(verus_keep_ghost)]
use crate::mem::mem_ok;
use crate::mem::{check_mem, MemTab};
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::refine::Row;
pub use crate::tv_fun::Cert;
use crate::tv_fun::check_fn;
#[cfg(verus_keep_ghost)]
use crate::tv_fun::{call_ok, leak_o};
use crate::tv_leak::Prog;
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::eval_tab::tabs;
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::ct_mir;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::in_subset;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::step::Env;
use vstd::prelude::*;

verus! {

/// What the check of a row gives: the trees of its segments, and whether they are a leakage function (`tv_leak::pt_pub`).
pub type Got = (bool, Prog);

/// The leakage function of row `k`, `None` where the check accepts its behaviour only. At each cut it holds the whole trace up to there, so
/// that `leak_mono` loses no order.
pub open spec fn leak_of(ps: Seq<Got>, k: int) -> Option<LeakFn> { leak_o(ps[k].1, ps[k].0) }

/// `fn_refines`' claim for the calls that MIR completes with less than `n` fuel.
pub open spec fn refines_to(w: World, r: Row, f: Option<LeakFn>, n: nat) -> bool {
    forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        entry(w, r, e, lay, a, sl, s) && fuel < n ==> #[trigger] call_ok(w, r, f, e, lay, a, sl, s, fuel)
}

pub open spec fn all_to(w: World, tab: Seq<Row>, ps: Seq<Got>, n: nat) -> bool {
    forall|j: int| 0 <= j < tab.len() ==> refines_to(w, #[trigger] tab[j], leak_of(ps, j), n)
}

/// The per-function judgement on row `k`: what does not depend on other rows, and its claim at fuel `n` from every row's below `n`.
pub open spec fn cert_ok(w: World, tab: Seq<Row>, k: nat, ps: Seq<Got>) -> bool {
    let (r, f) = (tab[k as int], leak_of(ps, k as int));
    &&& !r.eff && in_subset(w.m, w.cp, r.inst as nat) && entry_sat(w, r)
    &&& f matches Some(g) ==> leak_mono(g)
    &&& forall|n: nat| #[trigger] all_to(w, tab, ps, n) ==> refines_to(w, r, f, n + 1)
}

/// A row that needs no other.
proof fn lemma_alone(w: World, tab: Seq<Row>, k: nat, ps: Seq<Got>)
    requires k < tab.len(), !tab[k as int].eff, entry_sat(w, tab[k as int]), fn_refines(w, tab[k as int], leak_of(ps, k as int)),
    ensures cert_ok(w, tab, k, ps),
{
    let (r, f) = (tab[k as int], leak_of(ps, k as int));
    assert forall|n: nat| #[trigger] all_to(w, tab, ps, n) implies refines_to(w, r, f, n + 1) by {
        assert forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
            entry(w, r, e, lay, a, sl, s) && fuel < n + 1 implies #[trigger] call_ok(w, r, f, e, lay, a, sl, s, fuel) by {
            let o = mir_out(w, r, a, sl, fuel);
        }
    }
}

/// `Some` if row `k`'s certificate is accepted, with what it gives.
pub fn check_cert(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row, cert: Cert) -> (o: Option<(bool, Ghost<Prog>)>)
    requires tabs_ok(*m, *tb),
    ensures
        o matches Some((pb, p)) ==> forall|w: World, tab: Seq<Row>, k: nat, ps: Seq<Got>|
            w.img == *img && w.m == *m && w.cp == cpol(*pol) && k < tab.len() && tab[k as int] == *r && ps[k as int] == (pb, p@) ==> #[trigger] cert_ok(w, tab, k, ps),
{
    if r.eff { return None; }
    let (pb, p) = match check_fn(img, m, tb, pol, r, cert) { Some(x) => x, None => return None };
    proof {
        assert forall|w: World, tab: Seq<Row>, k: nat, ps: Seq<Got>|
            w.img == *img && w.m == *m && w.cp == cpol(*pol) && k < tab.len() && tab[k as int] == *r && ps[k as int] == (pb, p@) implies #[trigger] cert_ok(w, tab, k, ps) by {
            assert(fn_refines(w, *r, leak_o(p@, pb)));
            lemma_alone(w, tab, k, ps);
        }
    }
    Some((pb, p))
}

/// The claim of row `r`'s kind, and that it is not vacuous.
pub open spec fn row_ok(w: World, r: Row, f: Option<LeakFn>) -> bool {
    if r.eff { eff_refines(w, r) && eff_sat(w, r) } else { fn_refines(w, r, f) && entry_sat(w, r) }
}

proof fn lemma_all_to(w: World, tab: Seq<Row>, ps: Seq<Got>, n: nat)
    requires forall|j: int| 0 <= j < tab.len() ==> #[trigger] cert_ok(w, tab, j as nat, ps),
    ensures all_to(w, tab, ps, n),
    decreases n,
{
    if n == 0 {
        assert forall|j: int| 0 <= j < tab.len() implies refines_to(w, #[trigger] tab[j], leak_of(ps, j), n) by {}
    } else {
        lemma_all_to(w, tab, ps, (n - 1) as nat);
        assert forall|j: int| 0 <= j < tab.len() implies refines_to(w, #[trigger] tab[j], leak_of(ps, j), n) by {
            assert(cert_ok(w, tab, j as nat, ps));
            assert((n - 1) as nat + 1 == n);
        }
    }
}

/// A table whose every row is accepted refines, if the byte routines keep their contracts, and each row's hypotheses can be met.
pub proof fn lemma_table_sound(w: World, tab: Seq<Row>, ps: Seq<Got>, k: int)
    requires
        mem_ok(w.img, w.mem),
        tab.len() == ps.len(),
        forall|j: int| 0 <= j < tab.len() ==> #[trigger] cert_ok(w, tab, j as nat, ps),
        0 <= k < tab.len(),
    ensures
        row_ok(w, tab[k], leak_of(ps, k)),
{
    let (r, f) = (tab[k], leak_of(ps, k));
    assert(cert_ok(w, tab, k as nat, ps));
    assert forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a, sl, s), mir_out(w, r, a, sl, fuel)]
        entry(w, r, e, lay, a, sl, s) implies call_ok(w, r, f, e, lay, a, sl, s, fuel) by {
        lemma_all_to(w, tab, ps, fuel + 1);
        assert(refines_to(w, tab[k], leak_of(ps, k), fuel + 1));
    }
}

/// Row `r` as the report states it: `row_ok`, and with a `LeakFn` MIR constant time under `lab` carried over.
pub open spec fn row_sound(w: World, r: Row, f: Option<LeakFn>, lab: Seq<bool>) -> bool {
    row_ok(w, r, f) && (!r.eff && f is Some && ct_mir(w.m, w.cp, r.inst as nat, lab) ==> ct_x86(w, r, f->Some_0, lab))
}

fn check_rows(img: &Image, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>, Ghost(w): Ghost<World>) -> (r: Option<(Vec<bool>, Ghost<Seq<Got>>)>)
    requires tab@.len() == cs@.len(), w.img == *img, w.m == *m, w.cp == cpol(*pol),
    ensures
        r matches Some((ct, ps)) ==> ct@.len() == ps@.len() == tab@.len()
            && forall|j: int| 0 <= j < tab@.len() ==> #[trigger] accepted(w, tab@[j], ps@[j]) && ct@[j] == ps@[j].0,
{
    let tb = match tabs(m) { Some(tb) => tb, None => return None };
    let mut cs = cs;
    let mut rev: Vec<Cert> = Vec::new();
    while cs.len() > 0
        invariant cs@.len() + rev@.len() == tab@.len(),
        decreases cs@.len(),
    {
        match cs.pop() { Some(c) => rev.push(c), None => return None }
    }
    let mut ct: Vec<bool> = Vec::new();
    let ghost mut ps: Seq<Got> = seq![];
    let mut k: usize = 0;
    while k < tab.len()
        invariant
            k <= tab@.len(), tabs_ok(*m, tb), ct@.len() == ps.len() == k, w.img == *img, w.m == *m, w.cp == cpol(*pol),
            forall|j: int| 0 <= j < k ==> #[trigger] accepted(w, tab@[j], ps[j]) && ct@[j] == ps[j].0,
        decreases tab@.len() - k,
    {
        let c = match rev.pop() { Some(c) => c, None => return None };
        let (pb, p) = match check_cert(img, m, &tb, pol, &tab[k], c) { Some(x) => x, None => return None };
        ct.push(pb);
        proof {
            let g = (pb, p@);
            assert(accepted(w, tab@[k as int], g));
            ps = ps.push(g);
        }
        k += 1;
    }
    Some((ct, Ghost(ps)))
}

/// Checks a whole table: `Some(ct)` if every row is accepted, `ct[k]` saying that row `k` has a leakage function. The labels are ghost:
/// `ct_mir` for them is `ctmir::pipeline`'s result on the same dump.
pub fn check_table(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>, Ghost(labs): Ghost<Seq<Seq<bool>>>)
    -> (r: Option<(Vec<bool>, Ghost<Seq<Got>>)>)
    ensures
        r matches Some((ct, ps)) ==> tab@.len() == cs@.len() == ct@.len() && forall|k: int| 0 <= k < tab@.len() ==>
            #[trigger] row_sound(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@[k], leak_of(ps@, k), labs[k]) && (ct@[k] <==> leak_of(ps@, k) is Some),
{
    let ghost w = World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) };
    if tab.len() != cs.len() || !check_mem(img, mt) {
        return None;
    }
    let (ct, got) = match check_rows(img, m, pol, tab, cs, Ghost(w)) { Some(x) => x, None => return None };
    let ghost ps = got@;
    proof {
        assert forall|j: int| 0 <= j < tab@.len() implies #[trigger] cert_ok(w, tab@, j as nat, ps) by { assert(accepted(w, tab@[j], ps[j])); }
        assert forall|k: int| 0 <= k < tab@.len() implies #[trigger] row_sound(w, tab@[k], leak_of(ps, k), labs[k]) && (ct@[k] <==> leak_of(ps, k) is Some) by {
            let i = tab@[k].inst as nat;
            let f = leak_of(ps, k);
            lemma_table_sound(w, tab@, ps, k);
            assert(ct@[k] == ps[k].0) by { assert(accepted(w, tab@[k], ps[k])); }
            if !tab@[k].eff && f is Some && ct_mir(w.m, w.cp, i, labs[k]) {
                theorem_carry_ct(w, tab@[k], f->Some_0, labs[k]);
            }
        }
    }
    Some((ct, Ghost(ps)))
}

/// `check_cert` accepted `r` with `g`, wherever `r` is in a table.
pub open spec fn accepted(w: World, r: Row, g: Got) -> bool {
    forall|tab: Seq<Row>, k: nat, ps: Seq<Got>| k < tab.len() && tab[k as int] == r && ps[k as int] == g ==> #[trigger] cert_ok(w, tab, k, ps)
}

} // verus!
