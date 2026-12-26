//! **A constant that one side reads and the other has as a number** (docs/x86/calls.md §2.4a). LLVM writes the bytes of a short string into the code as numbers, or loads them from a constant that MIR
//! does not have; MIR copies them out of a constant of its own. The file fixes what both read. So at a node the loads that MIR's writes hold, of a word that no run changes, get their value as a fact.
use crate::ef_act::Fun;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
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
    forall|q: Rho, s: MState| #[trigger] facts_ok(ns, q, fs) && #[trigger] loaded(img, 0, s) && s.mem == q.mem ==> facts_ok(ns, q, gs)
}

/// The number that the file has where the term `t` reads.
fn word_at(img: &Image, a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), segs_apart(*img),
    ensures r matches Some(v) ==> forall|q: Rho, s: MState| #![trigger val(a.ns@, q, t), loaded(*img, 0, s)] loaded(*img, 0, s) && s.mem == q.mem ==> val(a.ns@, q, t) == v,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (n, p) = match a.ns[t] { Node::Load(n, p) => (n, p), _ => return None };
    let c = match as_const(a, p) { Some(c) => c, None => return None };
    let g = match rom_x(img, c, n) { Some(g) => g, None => return None };
    let v = match g.len { RLen::Rom { v, .. } => v, _ => return None };
    if n < 8 && v >> (8 * n as u64) != 0 { return None; }
    proof {
        let (v0, rel) = choose|v0: u64, rel: bool| g == #[trigger] rom_rg(*img, c, n, v0, rel) && rom_at(*img, c, n, v0, rel);
        assert(v0 == v);
        lemma_node_const(*a, p, c);
        assert forall|q: Rho, s: MState| #![trigger val(a.ns@, q, t), loaded(*img, 0, s)] loaded(*img, 0, s) && s.mem == q.mem implies val(a.ns@, q, t) == v by {
            let lay = crate::abi::Layout { base: 0, ..arbitrary() };
            lemma_rom(*img, c, n, v, rel, lay, s);
            assert(rom_ok(c, v, rel, n, lay, s));
            assert(val(a.ns@, q, p) == c);
            assert(wrap(0 + c) == c && wrap(0 + v) == v) by { crate::tv_step_rg::lemma_wrap_id(c); crate::tv_step_rg::lemma_wrap_id(v); }
            if n == 1 { assert(v >> 8u64 == 0 ==> v < 0x100) by (bit_vector); } else if n == 2 { assert(v >> 16u64 == 0 ==> v < 0x1_0000) by (bit_vector); } else if n == 4 { assert(v >> 32u64 == 0 ==> v < 0x1_0000_0000) by (bit_vector); }
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n));
            assert(val(a.ns@, q, t) == le_bytes(q.mem, c, n as nat));
        }
    }
    Some(v)
}

/// The facts with those of the constants that the writes `log` hold.
pub fn rom_told(img: &Image, a: &Arena, fs: Vec<Fact>, log: &Vec<Wr>) -> (r: Vec<Fact>)
    requires a.wf(), segs_apart(*img), facts_in(a.ns@, fs@), log_in(a.ns@, log@),
    ensures facts_in(a.ns@, r@), rom_more(*img, a.ns@, fs@, r@),
{
    let ghost f0 = fs@;
    let mut r = fs;
    let mut k: usize = 0;
    while k < log.len()
        invariant k <= log@.len(), a.wf(), segs_apart(*img), log_in(a.ns@, log@), facts_in(a.ns@, r@), rom_more(*img, a.ns@, f0, r@),
        decreases log@.len() - k,
    {
        let t = log[k].t;
        proof { assert(wr_in(a.ns@, log@[k as int])); }
        if matches!(a.ns[t], Node::Load(..)) && known(a, &r, t).is_none() {
            if let Some(v) = word_at(img, a, t) {
                let ghost r0 = r@;
                r.push(Fact { t, v });
                proof {
                    assert forall|q: Rho, s: MState| #[trigger] facts_ok(a.ns@, q, f0) && #[trigger] loaded(*img, 0, s) && s.mem == q.mem implies facts_ok(a.ns@, q, r@) by {
                        assert(facts_ok(a.ns@, q, r0));
                        assert(val(a.ns@, q, t) == v);
                        crate::ef_apart::lemma_push(a.ns@, q, r0, Fact { t, v });
                    }
                }
            }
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
            assert(loaded(*z.img, 0, b.s0) && b.s0.mem == b.q.mem);
            assert(facts_ok(ns, b.q, f1));
        }
    }
}

} // verus!
