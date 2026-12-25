//! The constants of the image in the eff rows. The code of a function may read words of the image that are no object of MIR's: jump tables, the slots of the GOT. They are regions of its list
//! `Gl::gs` (`tv_rom`), none of them exclusive. What the checks here say of the log of writes needs no region: a value and the log mean the same without the list (`bare`).
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::le_bytes;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[allow(unused_imports)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::all_rom;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{n_ok, pin};
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// No region is exclusive: nothing may be written there.
#[verifier::opaque]
pub open spec fn no_x(gs: Seq<Rg>) -> bool { forall|k: int| 0 <= k < gs.len() ==> !(#[trigger] gs[k]).x }

pub open spec fn bare(q: Rho) -> Rho { Rho { gs: seq![], ..q } }

pub proof fn lemma_no_x(gs: Seq<Rg>, s: MState)
    requires no_x(gs),
    ensures forall|a: u64| !#[trigger] xset(gs, s, a),
{
    reveal(no_x);
}

pub proof fn lemma_bare(q: Rho, lay: Layout, s0: MState)
    requires pin(q, lay, s0), no_x(q.gs),
    ensures pin(bare(q), lay, s0),
{
    lemma_no_x(q.gs, s0);
}

pub proof fn lemma_bare_val(ns: Seq<Node>, q: Rho, i: usize)
    ensures val(ns, bare(q), i) == val(ns, q, i),
    decreases i,
{
    if i < ns.len() {
        match ns[i as int] {
            Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => { if x < i && y < i { lemma_bare_val(ns, q, x); lemma_bare_val(ns, q, y); } },
            Node::Low(_, x) | Node::Load(_, x) => { if x < i { lemma_bare_val(ns, q, x); } },
            _ => {},
        }
    }
}

pub proof fn lemma_bare_log(ns: Seq<Node>, q: Rho, log: Seq<Wr>)
    ensures lmem(ns, bare(q), log) == lmem(ns, q, log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_bare_log(ns, q, log.drop_last());
        lemma_bare_val(ns, q, log.last().at);
        lemma_bare_val(ns, q, log.last().t);
    }
}

/// `tv_log::log_read` whatever words of the image the code has.
pub fn log_bare(a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, log@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(old(a).ns@, q, at)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(old(a).ns@, q, fs@)
                ==> le_bytes(lmem(old(a).ns@, q, log@), val(old(a).ns@, q, at), n as nat) == val(final(a).ns@, q, t),
{
    hide(pin);
    hide(le_bytes);
    hide(lmem);
    let ghost a0 = *a;
    if let Some(l2) = crate::ef_apart::far_log(a, fs, log, at, n) {
        let r = log_all(a, fs, &l2, at, n);
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)] pin(q, lay, s0) && no_x(q.gs) && facts_ok(a0.ns@, q, fs@) && r is Some
                implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == val(a.ns@, q, r->0) by { crate::ef_apart::lemma_like_far(a0.ns@, fs@, log@, l2@, at, n, q); }
        }
        return r;
    }
    log_all(a, fs, log, at, n)
}

fn log_all(a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, log@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(old(a).ns@, q, at)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(old(a).ns@, q, fs@)
                ==> le_bytes(lmem(old(a).ns@, q, log@), val(old(a).ns@, q, at), n as nat) == val(final(a).ns@, q, t),
{
    hide(pin);
    hide(le_bytes);
    hide(lmem);
    let ghost a0 = *a;
    let gs: Vec<Rg> = Vec::new();
    let r = crate::tv_log::log_read(a, &gs, fs, log, at, n);
    proof {
        if let Some(t) = r {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)] pin(q, lay, s0) && no_x(q.gs) && facts_ok(a0.ns@, q, fs@)
                implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
                lemma_bare(q, lay, s0);
                assert(bare(q).gs =~= gs@);
                assert(facts_ok(a0.ns@, bare(q), fs@)) by { assert forall|k: int| 0 <= k < fs@.len() implies val(a0.ns@, bare(q), (#[trigger] fs@[k]).t) == fs@[k].v by { lemma_bare_val(a0.ns@, q, fs@[k].t); } }
                lemma_bare_val(a0.ns@, q, at);
                lemma_bare_log(a0.ns@, q, log@);
                lemma_bare_val(a.ns@, q, t);
            }
        }
    }
    r
}

/// The empty list and whole lists, by code.
pub fn no_x_x(gs: &Vec<Rg>) -> (r: bool)
    ensures r ==> no_x(gs@),
{
    let mut i: usize = 0;
    while i < gs.len()
        invariant i <= gs@.len(), forall|k: int| 0 <= k < i ==> !(#[trigger] gs@[k]).x,
        decreases gs@.len() - i,
    {
        if gs[i].x { return false; }
        i += 1;
    }
    proof { reveal(no_x); }
    true
}

// ---- the words of the image ----

pub proof fn lemma_words(img: Image, gs: Seq<Rg>, lay: Layout, s: MState)
    requires all_rom(img, gs, 0), loaded(img, lay.base, s),
    ensures rgs_ok(gs, lay, s), no_x(gs),
{
    hide(crate::tv_rom::rom_at);
    hide(loaded);
    reveal(no_x);
    assert(gs.take(0) =~= seq![]);
    crate::tv_rom::lemma_roms(img, seq![], gs, lay, s);
}

/// The list is words of the image, as it says.
pub fn words_x(img: &Image, gs: &Vec<Rg>) -> (r: bool)
    requires crate::tv_rom::segs_apart(*img),
    ensures r ==> all_rom(*img, gs@, 0),
{
    hide(crate::tv_rom::rom_at);
    hide(crate::tv_rom::segs_apart);
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), crate::tv_rom::segs_apart(*img), all_rom(*img, gs@.take(k as int), 0),
        decreases gs@.len() - k,
    {
        let g = &gs[k];
        let at = match g.len { RLen::Rom { at, .. } => at, _ => return false };
        let h = match crate::tv_rom::rom_x(img, at, g.w) { Some(h) => h, None => return false };
        let same = match (g.len, h.len) { (RLen::Rom { at, v, rel, al }, RLen::Rom { at: a2, v: v2, rel: r2, al: l2 }) => at == a2 && v == v2 && rel == r2 && al == l2, _ => false };
        if !same || g.arg != h.arg || g.p != h.p || g.w != h.w || g.x != h.x { return false; }
        proof {
            let t = gs@.take(k as int);
            assert(*g == h);
            assert forall|j: int| 0 <= j < k + 1 implies exists|at: u64, w: u8, v: u64, rel: bool| #[trigger] gs@.take(k + 1)[j] == #[trigger] crate::tv_rom::rom_rg(*img, at, w, v, rel) && crate::tv_rom::rom_at(*img, at, w, v, rel) by {
                if j < k { assert(gs@.take(k + 1)[j] == t[j]); }
            }
        }
        k += 1;
    }
    proof { assert(gs@.take(k as int) =~= gs@); }
    true
}

} // verus!
