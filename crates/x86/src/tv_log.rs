//! Reads of the bytes that a cut's writes have reached (docs/x86/design.md §8.1): the writes to other exclusive regions drop out, and of
//! those left the last that covers the bytes gives their value, or none meets them and they are the memory of the last cut.
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::lemma_rd_mem;
use crate::tv_ret::*;
use crate::tv_step_rg::{can_at, in_rg, Per};
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{can_is, inside, lemma_wrap_id};
use crate::tv_step_wr::in_xrgs;
#[cfg(verus_keep_ghost)]
use crate::tv_step_wr::{lemma_put_miss, lemma_put_same};
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Over region `k`, the writes `l2` do what `log` does.
pub open spec fn log_rg(ns: Seq<Node>, gs: Seq<Rg>, fs: Seq<Fact>, k: int, log: Seq<Wr>, l2: Seq<Wr>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, b: u64| #![trigger pin(q, lay, s0), rg_has(gs[k], s0, b)]
        pin(q, lay, s0) && q.gs == gs && facts_ok(ns, q, fs) && rg_has(gs[k], s0, b) ==> lmem(ns, q, log)[b] == lmem(ns, q, l2)[b]
}

/// A write to region `j` leaves the bytes of region `k`.
proof fn lemma_miss(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, log: Seq<Wr>, w: Wr, j: int, k: int, b: u64)
    requires
        pin(q, lay, s0), 0 <= j < q.gs.len(), 0 <= k < q.gs.len(), j != k, q.gs[j].x, inside(q, q.gs[j], s0, val(ns, q, w.at), w.n), rg_has(q.gs[k], s0, b),
    ensures lmem(ns, q, log.push(w))[b] == lmem(ns, q, log)[b],
{
    let at = val(ns, q, w.at);
    assert(rg_ok(q.gs[j], lay, s0));
    assert(apart(q.gs, s0));
    assert(!(at <= b < at + w.n)) by { if at <= b < at + w.n { assert(rg_has(q.gs[j], s0, b)); } }
    assert(log.push(w).drop_last() =~= log);
    lemma_put_miss(lmem(ns, q, log), at, w.n as nat, val(ns, q, w.t) as nat, b);
}

/// The writes that may meet region `k`.
#[verifier::spinoff_prover]
pub fn log_of(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, k: usize, log: &Vec<Wr>) -> (r: Vec<Wr>)
    requires a.wf(), facts_in(a.ns@, fs@), k < gs@.len(), log_in(a.ns@, log@),
    ensures log_in(a.ns@, r@), log_rg(a.ns@, gs@, fs@, k as int, log@, r@),
{
    hide(lmem);
    hide(pin);
    hide(rg_has);
    hide(facts_ok);
    hide(inside);
    let mut r: Vec<Wr> = Vec::new();
    let mut i: usize = 0;
    assert(log@.take(0) =~= r@);
    while i < log.len()
        invariant
            i <= log@.len(), a.wf(), facts_in(a.ns@, fs@), k < gs@.len(), log_in(a.ns@, log@), log_in(a.ns@, r@),
            log_rg(a.ns@, gs@, fs@, k as int, log@.take(i as int), r@),
        decreases log@.len() - i,
    {
        let w = log[i];
        let ghost (l0, r0) = (log@.take(i as int), r@);
        proof {
            assert(wr_in(a.ns@, log@[i as int]));
            assert(log@.take(i + 1) =~= l0.push(w));
        }
        let off = match in_xrgs(a, gs, fs, w.at, w.n) { Some(j) => if j != k { Some(j) } else { None }, None => None };
        if let Some(j) = off {
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, b: u64| #![trigger pin(q, lay, s0), rg_has(gs@[k as int], s0, b)]
                    pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && rg_has(gs@[k as int], s0, b) implies lmem(a.ns@, q, log@.take(i + 1))[b] == lmem(a.ns@, q, r@)[b] by {
                    assert(inside(q, gs@[j as int], s0, val(a.ns@, q, w.at), w.n));
                    lemma_miss(a.ns@, q, lay, s0, l0, w, j as int, k as int, b);
                }
            }
        } else {
            r.push(w);
            proof {
                assert forall|h: int| 0 <= h < r@.len() implies wr_in(a.ns@, #[trigger] r@[h]) by { if h < r0.len() { assert(r@[h] == r0[h]); } }
                assert forall|q: Rho, lay: Layout, s0: MState, b: u64| #![trigger pin(q, lay, s0), rg_has(gs@[k as int], s0, b)]
                    pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && rg_has(gs@[k as int], s0, b) implies lmem(a.ns@, q, log@.take(i + 1))[b] == lmem(a.ns@, q, r@)[b] by {
                    reveal(lmem);
                    assert(l0.push(w).drop_last() =~= l0 && r0.push(w).drop_last() =~= r0);
                    lemma_put_same(lmem(a.ns@, q, l0), lmem(a.ns@, q, r0), val(a.ns@, q, w.at), w.n as nat, val(a.ns@, q, w.t) as nat, b);
                }
            }
        }
        i += 1;
    }
    assert(log@.take(log@.len() as int) =~= log@);
    r
}

/// The first region that holds the access.
fn rg_at(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, at: usize, n: u8) -> (r: Option<usize>)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r matches Some(k) ==> k < gs@.len() && crate::tv_mem::para(gs@[k as int]) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && rg_ok(gs@[k as int], lay, s0) && facts_ok(a.ns@, q, fs@) ==> inside(q, gs@[k as int], s0, val(a.ns@, q, at), n),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k <= gs@.len(),
        decreases gs@.len() - k,
    {
        if !matches!(gs[k].len, RLen::Rom { .. } | RLen::Arg(_)) && in_rg(a, fs, gs[k], at, n) { return Some(k); }
        k += 1;
    }
    None
}

/// The bytes at `at`, `c` past the start of region `k`, as `x_log` reads them.
proof fn lemma_rg_src(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, log: Vec<Wr>, k: int, p: usize, at: u64, c: u64, n: u8)
    requires
        pin(q, lay, s0), 0 <= k < q.gs.len(), crate::tv_mem::para(q.gs[k]), val(ns, q, p) == q.vars[V_GPR + q.gs[k].p], inside(q, q.gs[k], s0, at, n), n_ok(n),
        at == wrap(val(ns, q, p) + c), c + n <= u64::MAX,
    ensures ({
        let rd = mem_rd(lmem(ns, q, log@), val(ns, q, p) as int);
        &&& sr_is(ns, q, Sr::Mem { p, z: (c + n) as u64, log }, rd)
        &&& rd_le(rd, c as int, n as nat) == le_bytes(lmem(ns, q, log@), at, n as nat)
    }),
{
    let g = q.gs[k];
    let b = val(ns, q, p);
    assert(rg_ok(g, lay, s0));
    assert(b == s0.gpr[g.p as int]);
    assert(at == b + c) by {
        if b + c < 0x1_0000_0000_0000_0000 { lemma_wrap_id((b + c) as u64); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(b + c, 0x1_0000_0000_0000_0000, 1, b + c - 0x1_0000_0000_0000_0000); }
    }
    let rd = mem_rd(lmem(ns, q, log@), b as int);
    assert forall|a: u64| b <= a < b + (c + n) implies #[trigger] q.mem.dom().contains(a) by { assert(rg_has(g, s0, a)); }
    assert forall|j: int| 0 <= j < c + n implies #[trigger] rd(j) == lmem(ns, q, log@)[(b + j) as u64] by { lemma_wrap_id((b + j) as u64); }
    lemma_rd_mem(lmem(ns, q, log@), b as int, c as int, n as nat);
}

/// The bytes at `at` under the permission `d`, as `x_log` reads them.
proof fn lemma_can_src(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, log: Vec<Wr>, at: usize, n: u8, d: Per)
    requires pin(q, lay, s0), can_is(ns, q, at, n, false, d), n_ok(n),
    ensures ({
        let rd = mem_rd(lmem(ns, q, log@), val(ns, q, d.p) as int);
        sr_is(ns, q, Sr::Mem { p: d.p, z: d.z, log }, rd) && rd_le(rd, d.c as int, n as nat) == le_bytes(lmem(ns, q, log@), val(ns, q, at), n as nat)
    }),
{
    hide(lmem);
    hide(rgs_ok);
    hide(same_off);
    hide(pinv);
    hide(le_bytes);
    hide(rd_le);
    let b = val(ns, q, d.p);
    let rd = mem_rd(lmem(ns, q, log@), b as int);
    assert(may_ok(q.may, lay, s0));
    assert(b + d.z <= 0x1_0000_0000_0000_0000);
    assert forall|a: u64| b <= a < b + d.z implies #[trigger] q.mem.dom().contains(a) by { assert(q.may.contains((a, false))); }
    assert forall|j: int| 0 <= j < d.z implies #[trigger] rd(j) == lmem(ns, q, log@)[(b + j) as u64] by { lemma_wrap_id((b + j) as u64); }
    lemma_rd_mem(lmem(ns, q, log@), b as int, d.c as int, n as nat);
}

/// The `n` bytes at `at` after the writes, if they lie in a region or a permission of the path covers them.
#[verifier::spinoff_prover]
fn near_read(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, log@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(old(a).ns@, q, at)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@)
                ==> le_bytes(lmem(old(a).ns@, q, log@), val(old(a).ns@, q, at), n as nat) == val(final(a).ns@, q, t),
{
    hide(rg_ok);
    hide(inside);
    hide(le_bytes);
    hide(lmem);
    hide(rd_le);
    hide(sr_is);
    hide(same_off);
    let ghost a0 = *a;
    if log.len() == 0 {
        assert(forall|q: Rho| #[trigger] lmem(a.ns@, q, log@) == q.mem) by { reveal_with_fuel(lmem, 1); }
        return Some(load(a, n, at));
    }
    let k = match rg_at(a, gs, fs, at, n) { Some(k) => k, None => {
        // all writes that a permission's bytes do not surely miss
        let d = can_at(a, fs, at, n, false)?;
        if d.c > 0xffff_ffff { return None; }
        let t = crate::tv_slots::from_log(a, d.p, d.z, log, d.c as usize, n)?;
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                    implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
                lemma_can_src(a0.ns@, q, lay, s0, *log, at, n, d);
            }
        }
        return Some(t);
    } };
    if gs[k].p >= 16 { return None; }
    let l2 = log_of(a, gs, fs, k, log);
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == le_bytes(lmem(a0.ns@, q, l2@), val(a0.ns@, q, at), n as nat) by {
            let v = val(a0.ns@, q, at);
            assert(rg_ok(gs@[k as int], lay, s0));
            assert(inside(q, gs@[k as int], s0, v, n));
            assert forall|j: int| 0 <= j < n implies lmem(a0.ns@, q, log@)[#[trigger] wrap(v + j)] == lmem(a0.ns@, q, l2@)[wrap(v + j)] by {
                reveal(rg_ok);
                reveal(inside);
                lemma_wrap_id((v + j) as u64);
                assert(rg_has(gs@[k as int], s0, (v + j) as u64));
            }
            crate::mem_run::lemma_le_same(lmem(a0.ns@, q, log@), lmem(a0.ns@, q, l2@), v, n as nat);
        }
    }
    if l2.len() == 0 {
        assert(forall|q: Rho| #[trigger] lmem(a.ns@, q, l2@) == q.mem) by { reveal_with_fuel(lmem, 1); }
        return Some(load(a, n, at));
    }
    let p = intern(a, Node::Var(V_GPR + gs[k].p));
    let ghost a1 = *a;
    let c = x_off(a, at, p)?;
    if c > 0xffff_ffff { return None; }
    proof { lemma_ext(a0, a1); lemma_lmem_ext(a0, a1, rho0(), l2@); }
    let t = crate::tv_slots::from_log(a, p, c + n as u64, &l2, c as usize, n)?;
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a0.ns@, q, at)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                implies le_bytes(lmem(a0.ns@, q, log@), val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
            let v = val(a0.ns@, q, at);
            assert(val(a1.ns@, q, at) == v);
            assert(rg_ok(gs@[k as int], lay, s0));
            assert(inside(q, gs@[k as int], s0, v, n));
            assert(val(a1.ns@, q, p) == q.vars[V_GPR + gs@[k as int].p]);
            lemma_lmem_ext(a0, a1, q, l2@);
            lemma_rg_src(a1.ns@, q, lay, s0, l2, k as int, p, v, c, n);
            assert(sr_is(a1.ns@, q, Sr::Mem { p, z: (c + n) as u64, log: l2 }, mem_rd(lmem(a1.ns@, q, l2@), val(a1.ns@, q, p) as int)));
        }
    }
    Some(t)
}

/// The same without the writes that the path knows to be to other places (`ef_apart::far_log`).
pub fn log_read(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(at), facts_in(old(a).ns@, fs@), n_ok(n), log_in(old(a).ns@, log@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(old(a).ns@, q, at)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@)
                ==> le_bytes(lmem(old(a).ns@, q, log@), val(old(a).ns@, q, at), n as nat) == val(final(a).ns@, q, t),
{
    hide(facts_ok);
    hide(lmem);
    if log.len() == 0 { return near_read(a, gs, fs, log, at, n); }
    if let Some(l2) = crate::ef_apart::far_log(a, fs, log, at, n) {
        let ghost ns = a.ns@;
        let r = near_read(a, gs, fs, &l2, at, n);
        proof {
            if let Some(t) = r {
                assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(ns, q, at)] pin(q, lay, s0) && q.gs == gs@ && facts_ok(ns, q, fs@)
                    implies le_bytes(lmem(ns, q, log@), val(ns, q, at), n as nat) == val(a.ns@, q, t) by {
                    crate::ef_apart::lemma_like_far(ns, fs@, log@, l2@, at, n, q);
                }
            }
        }
        return r;
    }
    near_read(a, gs, fs, log, at, n)
}

} // verus!
