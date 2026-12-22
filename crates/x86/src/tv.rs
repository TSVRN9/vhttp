//! Translation validation (docs/x86/design.md §8): an untrusted producer proposes, per function, points where the MIR and
//! the machine code meet and what relates them there (`tv_cut::Cut`); the checker accepts only if every path between two points
//! keeps the relation (`tv_fun::check_fn`), and one proof turns accepted certificates into `refine::fn_refines`. Row `k`'s check uses
//! the other rows' claims at less MIR fuel, for the calls it makes, and the soundness proof is one induction on MIR fuel over the whole
//! table. An `eff` row is refused.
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
use crate::tv_fun::{check_fn, head};
#[cfg(verus_keep_ghost)]
use crate::tv_fun::{begun, below, leak_o, lemma_refines, row_step, sig_ok};
use crate::tv_leak::Prog;
use crate::tv_run::Sig;
#[cfg(verus_keep_ghost)]
use crate::tv_run::{claim, sig_in};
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
use vstd::prelude::*;

verus! {

/// The claim of an `eff` row. Opaque, since no row here is one: every proof that names `row_ok` would load the interpreter it is about.
#[verifier::opaque]
pub open spec fn eff_ok(w: World, r: Row) -> bool { eff_refines(w, r) && eff_sat(w, r) }

/// The claim of row `r`'s kind, and that it is not vacuous.
pub open spec fn row_ok(w: World, r: Row, f: Option<LeakFn>) -> bool {
    if r.eff { eff_ok(w, r) } else { fn_refines(w, r, f) && entry_sat(w, r) }
}

/// Every row's claim at every fuel, by induction on it: row `k`'s follows from all rows' at less.
proof fn lemma_all(img: Image, m: MirCrate, pol: Policy, sigs: Seq<Sig>, ps: Seq<Prog>, pbs: Seq<bool>, n: nat)
    requires forall|k: int| 0 <= k < sigs.len() ==> #[trigger] stepped(img, m, pol, sigs, ps, pbs, k), ps.len() == pbs.len() == sigs.len(),
    ensures below(img, m, pol, sigs, ps, pbs, n),
    decreases n,
{
    if n > 0 {
        let n1 = (n - 1) as nat;
        lemma_all(img, m, pol, sigs, ps, pbs, n1);
        assert forall|j: int, i: nat| 0 <= j < sigs.len() && i < n implies #[trigger] claim(img, m, pol, ps, sigs[j], j as nat, pbs[j], i) by {
            if i == n1 {
                assert(stepped(img, m, pol, sigs, ps, pbs, j));
                reveal(stepped);
                assert(begun(ps.take(j), pbs.take(j), ps[j], pbs[j], j as nat, ps, pbs));
            }
        }
    }
}

/// Row `k`'s check, made with the rows before it. Opaque, as `eff_ok`, for the proofs over tables; `hide` would cost each of them more than
/// its goal (docs/x86/design.md §8).
#[verifier::opaque]
pub open spec fn stepped(img: Image, m: MirCrate, pol: Policy, sigs: Seq<Sig>, ps: Seq<Prog>, pbs: Seq<bool>, k: int) -> bool {
    row_step(img, m, pol, sigs, ps.take(k), pbs.take(k), k as nat, ps[k], pbs[k]) && ps[k].gs == sigs[k].gs@
}

/// **A table whose every row is accepted refines**, if the byte routines keep their contracts, and each row's hypotheses can be met.
pub proof fn lemma_table_sound(w: World, pol: Policy, tab: Seq<Row>, sigs: Seq<Sig>, ps: Seq<Prog>, pbs: Seq<bool>, k: int)
    requires
        mem_ok(w.img, w.mem), w.cp == cpol(pol), tab.len() == sigs.len() == ps.len() == pbs.len(), 0 <= k < tab.len(),
        forall|j: int| 0 <= j < tab.len() ==> #[trigger] stepped(w.img, w.m, pol, sigs, ps, pbs, j),
        forall|j: int| 0 <= j < tab.len() ==> sig_ok(w.img, w.m, pol, #[trigger] tab[j], sigs[j]),
    ensures row_ok(w, tab[k], leak_o(ps, k as nat, pbs[k])),
{
    assert(sig_ok(w.img, w.m, pol, tab[k], sigs[k]));
    assert(ps[k].gs == sigs[k].gs@) by { reveal(stepped); assert(stepped(w.img, w.m, pol, sigs, ps, pbs, k)); }
    assert forall|n: nat| #[trigger] claim(w.img, w.m, pol, ps, sigs[k], k as nat, pbs[k], n) by { lemma_all(w.img, w.m, pol, sigs, ps, pbs, n + 1); }
    lemma_refines(w, pol, tab[k], sigs[k], ps, k as nat, pbs[k]);
}

/// Row `r` as the report states it: `row_ok`, and with a `LeakFn` MIR constant time under `lab` carried over.
#[verifier::opaque]
pub open spec fn row_sound(w: World, r: Row, f: Option<LeakFn>, lab: Seq<bool>) -> bool {
    row_ok(w, r, f) && (!r.eff && f is Some && ct_mir(w.m, w.cp, r.inst as nat, lab) ==> ct_x86(w, r, f->Some_0, lab))
}

/// The heads of all rows, which every row's check may use, and the lengths of their code.
fn heads(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>) -> (r: Option<(Vec<Sig>, Vec<u64>)>)
    requires tabs_ok(*m, *tb),
    ensures
        r matches Some((sigs, lens)) ==> sigs@.len() == lens@.len() == tab@.len() == cs@.len()
            && forall|j: int| 0 <= j < tab@.len() ==> sig_ok(*img, *m, *pol, #[trigger] tab@[j], sigs@[j]),
{
    if cs.len() != tab.len() { return None; }
    let mut cs = cs;
    let mut rev: Vec<Cert> = Vec::new();
    while cs.len() > 0
        invariant cs@.len() + rev@.len() == tab@.len(),
        decreases cs@.len(),
    {
        match cs.pop() { Some(c) => rev.push(c), None => return None }
    }
    let (mut sigs, mut lens): (Vec<Sig>, Vec<u64>) = (Vec::new(), Vec::new());
    let mut k: usize = 0;
    while k < tab.len()
        invariant k <= tab@.len(), sigs@.len() == lens@.len() == k, tabs_ok(*m, *tb), forall|j: int| 0 <= j < k ==> sig_ok(*img, *m, *pol, #[trigger] tab@[j], sigs@[j]),
        decreases tab@.len() - k,
    {
        let c = match rev.pop() { Some(c) => c, None => return None };
        let (g, n) = match head(img, m, tb, pol, &tab[k], c) { Some(x) => x, None => return None };
        sigs.push(g);
        lens.push(n);
        k += 1;
    }
    Some((sigs, lens))
}

/// The rows in their order, each with those before it.
fn check_rows(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, sigs: &Vec<Sig>, lens: &Vec<u64>) -> (r: Option<(Vec<bool>, Ghost<Seq<Prog>>)>)
    requires tabs_ok(*m, *tb), sigs@.len() == lens@.len(), forall|j: int| 0 <= j < sigs@.len() ==> sig_in(#[trigger] sigs@[j]),
    ensures
        r matches Some((ct, ps)) ==> ct@.len() == ps@.len() == sigs@.len() && forall|j: int| 0 <= j < sigs@.len() ==> #[trigger] stepped(*img, *m, *pol, sigs@, ps@, ct@, j),
{
    let mut ct: Vec<bool> = Vec::new();
    let ghost mut ps: Seq<Prog> = seq![];
    let mut k: usize = 0;
    while k < sigs.len()
        invariant
            k <= sigs@.len(), sigs@.len() == lens@.len(), tabs_ok(*m, *tb), ct@.len() == ps.len() == k, forall|j: int| 0 <= j < sigs@.len() ==> sig_in(#[trigger] sigs@[j]),
            forall|j: int| 0 <= j < k ==> #[trigger] stepped(*img, *m, *pol, sigs@, ps, ct@, j),
        decreases sigs@.len() - k,
    {
        let (pb, p) = match check_fn(img, m, tb, pol, sigs, k, lens[k], &ct, Ghost(ps)) { Some(x) => x, None => return None };
        let ghost (ps0, ct0) = (ps, ct@);
        ct.push(pb);
        proof {
            ps = ps.push(p@);
            assert forall|j: int| 0 <= j < k + 1 implies #[trigger] stepped(*img, *m, *pol, sigs@, ps, ct@, j) by {
                reveal(stepped);
                if j < k { assert(stepped(*img, *m, *pol, sigs@, ps0, ct0, j)); }
                assert(ps.take(j) =~= ps0.take(j));
                assert(ct@.take(j) =~= ct0.take(j));
                if j == k { assert(ps0.take(j) =~= ps0); assert(ct0.take(j) =~= ct0); }
            }
        }
        k += 1;
    }
    Some((ct, Ghost(ps)))
}

/// Row `k` of `tab` alone, for producers and tests: `Some(pb)` if its check passes when the rows before have leakage functions as `before` says.
/// It claims nothing: the row holds only in a table whose every row passes (`check_table`).
pub fn check_cert(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>, before: &Vec<bool>) -> (r: Option<bool>)
    requires tabs_ok(*m, *tb),
{
    let (sigs, lens) = match heads(img, m, tb, pol, tab, cs) { Some(x) => x, None => return None };
    proof { assert forall|j: int| 0 <= j < sigs@.len() implies sig_in(#[trigger] sigs@[j]) by { assert(sig_ok(*img, *m, *pol, tab@[j], sigs@[j])); } }
    let k = before.len();
    if k >= sigs.len() { return None; }
    match check_fn(img, m, tb, pol, &sigs, k, lens[k], before, Ghost(Seq::new(k as nat, |i: int| arbitrary()))) { Some((pb, _)) => Some(pb), None => None }
}

/// An accepted row's constant time, where its leakage function and the MIR labels give it.
#[verifier::spinoff_prover]
proof fn lemma_carry(w: World, r: Row, f: Option<LeakFn>, lab: Seq<bool>)
    requires row_ok(w, r, f),
    ensures row_sound(w, r, f, lab),
{
    reveal(row_sound);
    if !r.eff && f is Some && ct_mir(w.m, w.cp, r.inst as nat, lab) { theorem_carry_ct(w, r, f->Some_0, lab); }
}

/// Every row of a table whose rows are all accepted.
#[verifier::spinoff_prover]
proof fn lemma_sound(w: World, pol: Policy, tab: Seq<Row>, sigs: Seq<Sig>, ps: Seq<Prog>, pbs: Seq<bool>, labs: Seq<Seq<bool>>)
    requires
        w.cp == cpol(pol), mem_ok(w.img, w.mem), sigs.len() == tab.len() == ps.len() == pbs.len(),
        forall|j: int| 0 <= j < tab.len() ==> sig_ok(w.img, w.m, pol, #[trigger] tab[j], sigs[j]), forall|j: int| 0 <= j < sigs.len() ==> #[trigger] stepped(w.img, w.m, pol, sigs, ps, pbs, j),
    ensures forall|k: int| 0 <= k < tab.len() ==> #[trigger] row_sound(w, tab[k], leak_o(ps, k as nat, pbs[k]), labs[k]),
{
    assert forall|k: int| 0 <= k < tab.len() implies #[trigger] row_sound(w, tab[k], leak_o(ps, k as nat, pbs[k]), labs[k]) by {
        lemma_table_sound(w, pol, tab, sigs, ps, pbs, k);
        lemma_carry(w, tab[k], leak_o(ps, k as nat, pbs[k]), labs[k]);
    }
}

/// Checks a whole table: `Some(ct)` if every row is accepted, `ct[k]` saying that row `k` has a leakage function, `leak_o` of the trees `ps`. The
/// labels are ghost: `ct_mir` for them is `ctmir::pipeline`'s result on the same dump.
pub fn check_table(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>, Ghost(labs): Ghost<Seq<Seq<bool>>>)
    -> (r: Option<(Vec<bool>, Ghost<Seq<Prog>>)>)
    ensures
        r matches Some((ct, ps)) ==> tab@.len() == cs@.len() == ct@.len() && forall|k: int| 0 <= k < tab@.len() ==>
            #[trigger] row_sound(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@[k], leak_o(ps@, k as nat, ct@[k]), labs[k]),
{
    if !check_mem(img, mt) { return None; }
    let tb = match tabs(m) { Some(tb) => tb, None => return None };
    let (sigs, lens) = match heads(img, m, &tb, pol, tab, cs) { Some(x) => x, None => return None };
    proof { assert forall|j: int| 0 <= j < sigs@.len() implies sig_in(#[trigger] sigs@[j]) by { assert(sig_ok(*img, *m, *pol, tab@[j], sigs@[j])); } }
    let (ct, got) = match check_rows(img, m, &tb, pol, &sigs, &lens) { Some(x) => x, None => return None };
    let ghost ps = got@;
    let ghost w = World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) };
    proof { lemma_sound(w, *pol, tab@, sigs@, ps, ct@, labs); }
    Some((ct, Ghost(ps)))
}

} // verus!
