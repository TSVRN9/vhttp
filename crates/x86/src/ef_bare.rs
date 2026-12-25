//! The constants of the image in the eff rows. The code of a function may read words of the image that are no object of MIR's: jump tables, the slots of the GOT. They are regions of its list
//! `Gl::gs` (`tv_rom`), none of them exclusive. What the checks here say of the log of writes needs no region: a value and the log mean the same without the list (`bare`).
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[allow(unused_imports)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::all_rom;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{n_ok, own, pin};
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

/// How many argument words the regions speak of: those up to the last one named.
pub open spec fn argc(gs: Seq<Rg>) -> nat
    decreases gs.len(),
{
    if gs.len() == 0 { 0 } else {
        let n = argc(gs.drop_last());
        match gs.last().len { RLen::Arg(k) => if k + 1 > n { k as nat + 1 } else { n }, _ => n }
    }
}

pub proof fn lemma_argc(gs: Seq<Rg>)
    ensures forall|j: int| 0 <= j < gs.len() ==> ((#[trigger] gs[j]).len matches RLen::Arg(k) ==> k < argc(gs)),
    decreases gs.len(),
{
    if gs.len() > 0 {
        lemma_argc(gs.drop_last());
        assert forall|j: int| 0 <= j < gs.len() implies ((#[trigger] gs[j]).len matches RLen::Arg(k) ==> k < argc(gs)) by { if j < gs.len() - 1 { assert(gs.drop_last()[j] == gs[j]); } }
    }
}

pub fn argc_x(gs: &Vec<Rg>) -> (n: usize)
    ensures n < usize::MAX ==> n == argc(gs@),
{
    let (mut n, mut k): (usize, usize) = (0, 0);
    while k < gs.len()
        invariant k <= gs@.len(), n < usize::MAX, n == argc(gs@.take(k as int)),
        decreases gs@.len() - k,
    {
        proof { assert(gs@.take(k + 1).drop_last() =~= gs@.take(k as int)); }
        if let RLen::Arg(i) = gs[k].len {
            if i >= usize::MAX - 1 { return usize::MAX; }
            if i + 1 > n { n = i + 1; }
        }
        k += 1;
    }
    proof { assert(gs@.take(k as int) =~= gs@); }
    n
}

/// An argument word as the lists have it.
pub open spec fn arg_rg(g: Rg) -> bool { g.len is Arg && g.p == 16 && !g.x && g.w == 8 }

/// Each region is a word of the image or an argument word.
pub open spec fn all_fixed(img: Image, gs: Seq<Rg>) -> bool { forall|k: int| 0 <= k < gs.len() ==> arg_rg(#[trigger] gs[k]) || all_rom(img, seq![gs[k]], 0) }

/// The argument words are where the caller put them.
pub open spec fn args_in(lay: Layout, s: MState) -> bool { forall|k: int| 0 <= k < lay.args.len() ==> #[trigger] arg_ok(k, lay, s) }

/// They are of the memory alone.
pub proof fn lemma_args_mem(lay: Layout, s: MState, s2: MState)
    requires args_in(lay, s), s2.mem == s.mem,
    ensures args_in(lay, s2),
{
    assert forall|k: int| 0 <= k < lay.args.len() implies #[trigger] arg_ok(k, lay, s2) by { assert(arg_ok(k, lay, s)); }
}

/// A piece leaves them there: it writes to its own frame below them and to what `may` lets it.
pub proof fn lemma_args_kept(q: Rho, lay: Layout, s0: MState, s: MState)
    requires args_in(lay, s0), no_x(q.gs), same_off(q.gs, q.may, lay, s0, s.mem), may_ok(q.may, lay, s0), s.mem.dom() == s0.mem.dom(),
    ensures args_in(lay, s),
{
    lemma_no_x(q.gs, s0);
    assert forall|k: int| 0 <= k < lay.args.len() implies #[trigger] arg_ok(k, lay, s) by {
        assert(arg_ok(k, lay, s0));
        let ad = (lay.rsp + 8 + 8 * k) as u64;
        assert forall|i: int| 0 <= i < 8 implies s.mem[#[trigger] wrap(ad + i)] == s0.mem[wrap(ad + i)] by {
            let a = (ad + i) as u64;
            assert(wrap(ad + i) == a);
            assert(s0.mem.dom().contains(a));
            assert(!own(lay, a) && !xset(q.gs, s0, a));
            if q.may.contains((a, true)) { assert(!(lay.rsp <= a < crate::abi::high(lay))); }
        }
        crate::mem_run::lemma_le_same(s.mem, s0.mem, ad, 8);
    }
}

pub proof fn lemma_words(img: Image, gs: Seq<Rg>, lay: Layout, s: MState)
    requires all_fixed(img, gs), loaded(img, lay.base, s), args_in(lay, s), lay.args.len() == argc(gs),
    ensures rgs_ok(gs, lay, s), no_x(gs),
{
    hide(crate::tv_rom::rom_at);
    hide(loaded);
    reveal(no_x);
    lemma_argc(gs);
    assert forall|k: int| 0 <= k < gs.len() implies rg_ok(#[trigger] gs[k], lay, s) && !gs[k].x by {
        if arg_rg(gs[k]) { assert(arg_ok(gs[k].len->Arg_0 as int, lay, s)); } else {
            let one = seq![gs[k]];
            assert(one.take(0) =~= seq![]);
            crate::tv_rom::lemma_roms(img, seq![], one, lay, s);
            assert(one[0] == gs[k]);
            assert(rg_ok(one[0], lay, s));
        }
    }
}

/// The list is words of the image, as it says.
pub fn words_x(img: &Image, gs: &Vec<Rg>) -> (r: bool)
    requires crate::tv_rom::segs_apart(*img),
    ensures r ==> all_fixed(*img, gs@),
{
    hide(crate::tv_rom::rom_at);
    hide(crate::tv_rom::segs_apart);
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), crate::tv_rom::segs_apart(*img), forall|j: int| 0 <= j < k ==> arg_rg(#[trigger] gs@[j]) || all_rom(*img, seq![gs@[j]], 0),
        decreases gs@.len() - k,
    {
        let g = &gs[k];
        if let RLen::Arg(_) = g.len {
            if g.p != 16 || g.x || g.w != 8 { return false; }
            k += 1;
            continue;
        }
        let at = match g.len { RLen::Rom { at, .. } => at, _ => return false };
        let h = match crate::tv_rom::rom_x(img, at, g.w) { Some(h) => h, None => return false };
        let same = match (g.len, h.len) { (RLen::Rom { at, v, rel, al }, RLen::Rom { at: a2, v: v2, rel: r2, al: l2 }) => at == a2 && v == v2 && rel == r2 && al == l2, _ => false };
        if !same || g.arg != h.arg || g.p != h.p || g.w != h.w || g.x != h.x { return false; }
        proof {
            assert(*g == h);
            let one = seq![gs@[k as int]];
            assert(one[0] == crate::tv_rom::rom_rg(*img, at, h.w, h.len->v, h.len->rel));
            assert(all_rom(*img, one, 0));
        }
        k += 1;
    }
    true
}

} // verus!
