//! **A constant that one side reads and the other has as a number** (docs/x86/calls.md §2.4a). LLVM writes the bytes of a short string into the code as numbers, or loads them from a constant that MIR
//! does not have; MIR copies them out of a constant of its own. The file fixes what both read. So at a node the loads that MIR's writes hold, of a word that no run changes, get their value as a fact.
use crate::ef_act::Fun;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_tabled::as_file;
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
use crate::ef_led::Wk;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap, MState};
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{lemma_rom, rom_at, rom_rg, segs_apart};
use crate::tv_rom::rom_x;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_go::goal;
use vstd::prelude::*;

verus! {

/// Where the image is in place `gs` holds if `fs` does.
pub open spec fn rom_more(img: Image, ns: Seq<Node>, fs: Seq<Fact>, gs: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && #[trigger] as_file(img, q) ==> facts_ok(ns, q, gs)
}

/// The number that the file has where the term `t` reads.
fn word_at(img: &Image, a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), segs_apart(*img),
    ensures r matches Some(v) ==> forall|q: Rho| #![trigger val(a.ns@, q, t), as_file(*img, q)] as_file(*img, q) ==> val(a.ns@, q, t) == v,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (n, p) = match a.ns[t] { Node::Load(n, p) => (n, p), _ => return None };
    let c = match as_const(a, p) { Some(c) => c, None => return None };
    proof { lemma_node_const(*a, p, c); }
    word_of(img, a, t, n, p, c)
}

/// The number that the file has at `c`, where the load `t` reads if its address `p` is that.
pub fn word_of(img: &Image, a: &Arena, t: usize, n: u8, p: usize, c: u64) -> (r: Option<u64>)
    requires a.wf(), a.has(t), a.has(p), segs_apart(*img), a.ns@[t as int] == Node::Load(n, p),
    ensures r matches Some(v) ==> forall|q: Rho| #![trigger val(a.ns@, q, t), as_file(*img, q)] as_file(*img, q) && val(a.ns@, q, p) == c ==> val(a.ns@, q, t) == v,
{
    let g = match rom_x(img, c, n) { Some(g) => g, None => return None };
    let v = match g.len { RLen::Rom { v, .. } => v, _ => return None };
    if n < 8 && v >> (8 * n as u64) != 0 { return None; }
    proof {
        assert(node_ok(a.ns@[t as int], t as int));
        let (v0, rel) = choose|v0: u64, rel: bool| g == #[trigger] rom_rg(*img, c, n, v0, rel) && rom_at(*img, c, n, v0, rel);
        assert(v0 == v);
        assert forall|q: Rho| #![trigger val(a.ns@, q, t), as_file(*img, q)] as_file(*img, q) && val(a.ns@, q, p) == c implies val(a.ns@, q, t) == v by {
            let s = choose|s: MState| #[trigger] loaded(*img, 0, s) && s.mem == q.mem;
            let lay = crate::abi::Layout { base: 0, ..arbitrary() };
            lemma_rom(*img, c, n, v, rel, lay, s);
            assert(rom_ok(c, v, rel, n, lay, s));
            assert(wrap(0 + c) == c && wrap(0 + v) == v) by { crate::tv_step_rg::lemma_wrap_id(c); crate::tv_step_rg::lemma_wrap_id(v); }
            if n == 1 { assert(v >> 8u64 == 0 ==> v < 0x100) by (bit_vector); } else if n == 2 { assert(v >> 16u64 == 0 ==> v < 0x1_0000) by (bit_vector); } else if n == 4 { assert(v >> 32u64 == 0 ==> v < 0x1_0000_0000) by (bit_vector); }
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n));
            assert(val(a.ns@, q, t) == le_bytes(q.mem, c, n as nat));
        }
    }
    Some(v)
}

/// The facts at a block of MIR's that reads an array at the index `t`, of which a comparison has left one value `v`: that it is `v`, and what the loads that are then at a fixed place of the file have there.
/// The machine read before it compared, at an index; MIR reads after, at a number.
pub fn at_index(img: &Image, a: &mut Arena, fs: Vec<Fact>, t: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), old(a).has(t), segs_apart(*img), facts_in(old(a).ns@, fs@),
    ensures final(a).ns@ == old(a).ns@, final(a).wf(), facts_in(old(a).ns@, r@), rom_more(*img, old(a).ns@, fs@, r@),
{
    let ghost a0 = *a;
    let ghost f0 = fs@;
    let mut r = fs;
    if as_const(a, t).is_some() { return r; }
    if known(a, &r, t).is_none() {
        let (lo, hi) = range(a, &r, t);
        if lo != hi { return r; }
        r.push(Fact { t, v: lo });
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, f0) && #[trigger] as_file(*img, q) implies facts_ok(a0.ns@, q, r@) by {
                assert(val(a0.ns@, q, t) == lo);
                crate::ef_apart::lemma_push(a0.ns@, q, f0, Fact { t, v: lo });
            }
        }
    }
    let n0 = a.ns.len();
    let mut j: usize = 0;
    let mut left: usize = 8;
    while j < n0 && left > 0
        invariant a0 == *old(a), a0.wf(), a.wf(), a.ns@ == a0.ns@, n0 == a0.ns@.len(), segs_apart(*img), facts_in(a0.ns@, r@), rom_more(*img, a0.ns@, f0, r@),
        decreases n0 - j,
    {
        proof { assert(node_ok(a.ns@[j as int], j as int)); }
        if let Node::Load(n, p) = a.ns[j] {
            if known(a, &r, j).is_none() {
                let u = crate::tv_mx::simp(a, &r, p, 16);
                let k = as_const(a, u);
                let c = match k { Some(c) => Some(c), None => crate::tv_step_ro::off_base(a, u) };
                let ghost a2 = *a;
                proof {
                    if let Some(c) = c {
                        if k is Some { lemma_node_const(a2, u, c); }
                        assert forall|q: Rho| facts_ok(a0.ns@, q, r@) && as_file(*img, q) implies #[trigger] val(a0.ns@, q, p) == c by {
                            assert(val(a2.ns@, q, u) == val(a0.ns@, q, p));
                            crate::tv_step_rg::lemma_wrap_id(c);
                        }
                    }
                }
                crate::tv_case::back_to(a, n0, Ghost(a0));
                if let Some(c) = c {
                    if let Some(v) = word_of(img, a, j, n, p, c) {
                        let ghost r0 = r@;
                        r.push(Fact { t: j, v });
                        left -= 1;
                        proof {
                            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, f0) && #[trigger] as_file(*img, q) implies facts_ok(a0.ns@, q, r@) by {
                                assert(facts_ok(a0.ns@, q, r0));
                                assert(val(a0.ns@, q, p) == c);
                                assert(val(a0.ns@, q, j) == v);
                                crate::ef_apart::lemma_push(a0.ns@, q, r0, Fact { t: j, v });
                            }
                        }
                    }
                }
            }
        }
        j += 1;
    }
    r
}

pub proof fn lemma_rom_refl(img: Image, ns: Seq<Node>, f0: Seq<Fact>)
    ensures rom_more(img, ns, f0, f0),
{
}

pub proof fn lemma_rom_trans(img: Image, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>)
    requires rom_more(img, ns, f0, f1), rom_more(img, ns, f1, f2),
    ensures rom_more(img, ns, f0, f2),
{
    assert forall|q: Rho| #[trigger] facts_ok(ns, q, f0) && #[trigger] as_file(img, q) implies facts_ok(ns, q, f2) by { assert(facts_ok(ns, q, f1)); }
}

/// The facts with that of the constant `t`, if it is one that has none.
fn tell(img: &Image, a: &Arena, fs: Vec<Fact>, t: usize) -> (r: Vec<Fact>)
    requires a.wf(), segs_apart(*img), facts_in(a.ns@, fs@), a.has(t),
    ensures facts_in(a.ns@, r@), rom_more(*img, a.ns@, fs@, r@),
{
    let ghost f0 = fs@;
    let mut r = fs;
    if !matches!(a.ns[t], Node::Load(..)) { return r; }
    if let Some(v) = word_at(img, a, t) {
        if known(a, &r, t).is_some() { return r; }
        r.push(Fact { t, v });
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) && #[trigger] as_file(*img, q) implies facts_ok(a.ns@, q, r@) by {
                assert(val(a.ns@, q, t) == v);
                crate::ef_apart::lemma_push(a.ns@, q, f0, Fact { t, v });
            }
        }
    }
    r
}

/// The facts with those of the constants that the writes `log` hold, and of those that a comparison has: MIR compares with a string of its own, where the machine has the byte in its code.
pub fn rom_told(img: &Image, a: &Arena, fs: Vec<Fact>, log: &Vec<Wr>) -> (r: Vec<Fact>)
    requires a.wf(), segs_apart(*img), facts_in(a.ns@, fs@), log_in(a.ns@, log@),
    ensures facts_in(a.ns@, r@), rom_more(*img, a.ns@, fs@, r@),
{
    let ghost f0 = fs@;
    let mut r = fs;
    let n = r.len();
    let mut k: usize = 0;
    while k < log.len()
        invariant k <= log@.len(), a.wf(), segs_apart(*img), log_in(a.ns@, log@), facts_in(a.ns@, r@), rom_more(*img, a.ns@, f0, r@),
        decreases log@.len() - k,
    {
        proof { assert(wr_in(a.ns@, log@[k as int])); }
        let ghost r0 = r@;
        r = tell(img, a, r, log[k].t);
        proof { lemma_rom_trans(*img, a.ns@, f0, r0, r@); }
        k += 1;
    }
    let mut k: usize = 0;
    while k < n && k < r.len()
        invariant a.wf(), segs_apart(*img), facts_in(a.ns@, r@), rom_more(*img, a.ns@, f0, r@),
        decreases n - k,
    {
        let t = r[k].t;
        proof { assert(r@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[t as int], t as int)); }
        if let Node::Bin(Op::Eq, x, y) = a.ns[t] {
            let ghost r0 = r@;
            r = tell(img, a, r, x);
            let ghost r1 = r@;
            r = tell(img, a, r, y);
            proof { lemma_rom_trans(*img, a.ns@, r0, r1, r@); lemma_rom_trans(*img, a.ns@, f0, r0, r@); }
        }
        k += 1;
    }
    r
}

/// **A node may be walked with them.**
pub proof fn lemma_led_rom(z: Wk, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires led(z, f, ns, f1, m, st, h), rom_more(*z.img, ns, f0, f1),
    ensures led(z, f, ns, f0, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, ns, f1, m, st, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(footing(tab(z.t), we, f, b)) by { reveal(begun); }
            assert(pin(b.q, b.lay, b.s0)) by { reveal(pinned); }
            assert(loaded(*z.img, 0, b.s0) && b.s0.mem == b.q.mem);
            assert(as_file(*z.img, b.q));
            assert(facts_ok(ns, b.q, f1));
        }
    }
}

} // verus!
