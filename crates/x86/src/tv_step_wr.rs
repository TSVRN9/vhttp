//! `tv_step`'s stores outside the call's stack: MOV of a register or an immediate into an exclusive region of `gs` (the result
//! area, or a `&mut`), at an address `tv_step_rg::in_rg` shows inside it. The store is logged (`MS::log`); nothing is said of
//! what it overwrites.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, transfers};
use crate::tv_step::Go;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_cc::lemma_on;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Bytes stored over two memories that agree at `b` agree there afterwards.
pub proof fn lemma_put_same(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat, v: nat, b: u64)
    requires m1[b] == m2[b],
    ensures put_bytes(m1, a, n, v)[b] == put_bytes(m2, a, n, v)[b],
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        let x = (v % 0x100) as u8;
        lemma_put_same(m1.insert(a, x), m2.insert(a, x), wrap(a + 1), (n - 1) as nat, v / 0x100, b);
    }
}

/// A store changes no other byte, and maps none (`mem_run::lemma_put_frame`, up to the last address).
pub proof fn lemma_put_off(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires a + n <= 0x1_0000_0000_0000_0000, forall|k: int| a <= k < a + n ==> m.dom().contains(#[trigger] (k as u64)),
    ensures
        put_bytes(m, a, n, v).dom() == m.dom(),
        forall|x: u64| !(a <= x < a + n) ==> #[trigger] put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        reveal_with_fuel(put_bytes, 2);
        assert(m.dom().contains(((a as int) as u64)));
        let m1 = m.insert(a, (v % 0x100) as u8);
        assert(m1.dom() =~= m.dom());
        if n > 1 {
            assert(wrap(a + 1) == a + 1);
            lemma_put_off(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
        }
    }
}

/// Byte `j` of a store.
pub proof fn lemma_put_byte(m: Map<u64, u8>, a: u64, n: nat, v: u64, j: nat)
    requires a + n <= 0x1_0000_0000_0000_0000, j < n, forall|k: int| a <= k < a + n ==> m.dom().contains(#[trigger] (k as u64)),
    ensures put_bytes(m, a, n, v as nat)[(a + j) as u64] == byte_of(v, j as int),
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    reveal_with_fuel(put_bytes, 2);
    reveal_with_fuel(byte_of, 2);
    let m1 = m.insert(a, (v as nat % 0x100) as u8);
    if n > 1 {
        assert(m1.dom().contains(((a as int) as u64)));
        assert(wrap(a + 1) == a + 1);
        assert forall|k: int| a + 1 <= k < a + n implies m1.dom().contains(#[trigger] (k as u64)) by { assert(m.dom().contains(k as u64)); }
        lemma_put_off(m1, wrap(a + 1), (n - 1) as nat, v as nat / 0x100);
        if j > 0 {
            assert((v as nat / 0x100) as u64 == v / 256);
            lemma_put_byte(m1, wrap(a + 1), (n - 1) as nat, v / 256, (j - 1) as nat);
        }
    }
}

/// The access lies in an exclusive region of `gs`.
pub open spec fn in_x(q: Rho, gs: Seq<Rg>, s0: MState, at: u64, n: u8) -> bool {
    exists|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && inside(q, gs[k], s0, at, n)
}

/// Some exclusive region of `gs` holds the access; its number.
#[verifier::spinoff_prover]
pub fn in_xrgs(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, at: usize, n: u8) -> (r: Option<usize>)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r matches Some(k) ==> k < gs@.len() && gs@[k as int].x && forall|q: Rho, lay: Layout, s0: MState|
        #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) ==> inside(q, gs@[k as int], s0, val(a.ns@, q, at), n),
{
    hide(rg_ok);
    hide(inside);
    let mut k: usize = 0;
    while k < gs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k <= gs@.len(),
        decreases gs.len() - k,
    {
        let g = gs[k];
        if g.x && in_rg(a, fs, g, at, n) {
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                    pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) implies inside(q, gs@[k as int], s0, val(a.ns@, q, at), n) by {
                    assert(rg_ok(gs@[k as int], lay, s0));
                }
            }
            return Some(k);
        }
        k = k + 1;
    }
    None
}

/// The relation after a store of the low `n` bytes of `t` at `at`, inside an exclusive region.
#[verifier::spinoff_prover]
proof fn lemma_wr_rel(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, m1: MS, stk: u64, s: MState, w: Wr)
    requires
        rel(ns, q, lay, s0, m, stk, s), ms_in(ns, stk, m), wr_in(ns, w), in_x(q, q.gs, s0, val(ns, q, w.at), w.n),
        m1.g == m.g, m1.fl == m.fl, m1.stk == m.stk, m1.x == m.x, m1.log@ == m.log@.push(w),
    ensures
        writable(s, val(ns, q, w.at), w.n as nat),
        rel(ns, q, lay, s0, m1, stk, MState { mem: put_bytes(s.mem, val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat), ..s }),
{
    hide(le_bytes);
    hide(state_ok);
    let (at, n, v) = (val(ns, q, w.at), w.n, val(ns, q, w.t) as nat);
    let k = choose|k: int| 0 <= k < q.gs.len() && (#[trigger] q.gs[k]).x && inside(q, q.gs[k], s0, at, n);
    let g = q.gs[k];
    assert(rg_ok(g, lay, s0));
    lemma_rg_bytes(lay, s0, s, g, at, n);
    let mem2 = put_bytes(s.mem, at, n as nat, v);
    let s2 = MState { mem: mem2, ..s };
    assert forall|k: int| at <= k < at + n implies s.mem.dom().contains(#[trigger] (k as u64)) by {
        lemma_wrap_id(k as u64);
        assert(s.mem.dom().contains(wrap(at + (k - at))));
    }
    lemma_put_off(s.mem, at, n as nat, v);
    assert forall|j: int| 0 <= j < n implies s.wr.contains(#[trigger] wrap(at + j)) by {
        lemma_wrap_id((at + j) as u64);
        assert(rg_has(g, s0, (at + j) as u64));
    }
    assert forall|b: u64| at <= b < at + n implies xset(q.gs, s0, b) && !own(lay, b) by { assert(rg_has(g, s0, b)); }
    assert(s2.mem.dom() =~= s.mem.dom());
    assert(mem_rel(lay, s0, s2));
    assert(m1.log@.drop_last() =~= m.log@);
    assert(m1.log@.last() == w);
    assert forall|b: u64| !own(lay, b) implies #[trigger] s2.mem[b] == lmem(ns, q, m1.log@)[b] by {
        assert(s.mem[b] == lmem(ns, q, m.log@)[b]);
        lemma_put_same(s.mem, lmem(ns, q, m.log@), at, n as nat, v, b);
    }
    assert forall|b: u64| !own(lay, b) && !xset(q.gs, s0, b) implies #[trigger] s2.mem[b] == s0.mem[b] by {
        assert(s.mem[b] == s0.mem[b]);
    }
    assert(mem_now(ns, q, lay, s0, m1.log@, s2));
    assert(state_ok(s2)) by { reveal(state_ok); }
    assert(xms_ok(ns, q, m1.x@, s2));
    assert forall|j: int| 0 <= j < m1.stk@.len() implies
        le_bytes(s2.mem, (lay.rsp - (#[trigger] m1.stk@[j]).off) as u64, m1.stk@[j].n as nat) == val(ns, q, m1.stk@[j].t) by {
        let h = m.stk@[j];
        assert(slot_in(ns, stk, h));
        let b = (lay.rsp - h.off) as u64;
        assert forall|i: int| 0 <= i < h.n implies s2.mem[#[trigger] wrap(b + i)] == s.mem[wrap(b + i)] by {
            lemma_wrap_id((b + i) as u64);
            assert(own(lay, (b + i) as u64));
        }
        crate::mem_run::lemma_le_same(s2.mem, s.mem, b, h.n as nat);
    }
}

/// Bytes a store does not reach.
proof fn lemma_put_miss(m: Map<u64, u8>, a: u64, n: nat, v: nat, x: u64)
    requires a + n <= 0x1_0000_0000_0000_0000, !(a <= x < a + n),
    ensures put_bytes(m, a, n, v)[x] == m[x],
    decreases n,
{
    broadcast use vstd::map::group_map_lemmas;
    if n > 0 {
        reveal_with_fuel(put_bytes, 2);
        let m1 = m.insert(a, (v % 0x100) as u8);
        if n > 1 {
            assert(wrap(a + 1) == a + 1);
            lemma_put_miss(m1, wrap(a + 1), (n - 1) as nat, v / 0x100, x);
        }
    }
}

/// Write `w` lies in an exclusive region other than `k`.
pub open spec fn wr_off(ns: Seq<Node>, q: Rho, s0: MState, w: Wr, k: int) -> bool {
    exists|j: int| 0 <= j < q.gs.len() && j != k && (#[trigger] q.gs[j]).x && inside(q, q.gs[j], s0, val(ns, q, w.at), w.n)
}

/// Writes to other regions leave the bytes of region `k`.
proof fn lemma_log_off(ns: Seq<Node>, q: Rho, s0: MState, log: Seq<Wr>, k: int, b: u64)
    requires
        apart(q.gs, s0), 0 <= k < q.gs.len(), rg_has(q.gs[k], s0, b),
        forall|j: int| 0 <= j < q.gs.len() && (#[trigger] q.gs[j]).x ==> s0.gpr[q.gs[j].p as int] + rg_len(q.gs[j], s0) * q.gs[j].w <= 0x1_0000_0000_0000_0000,
        forall|i: int| 0 <= i < log.len() ==> wr_off(ns, q, s0, #[trigger] log[i], k),
    ensures lmem(ns, q, log)[b] == q.mem[b],
    decreases log.len(),
{
    if log.len() > 0 {
        let w = log.last();
        assert(wr_off(ns, q, s0, log[log.len() - 1], k));
        assert forall|i: int| 0 <= i < log.drop_last().len() implies wr_off(ns, q, s0, #[trigger] log.drop_last()[i], k) by { assert(wr_off(ns, q, s0, log[i], k)); }
        lemma_log_off(ns, q, s0, log.drop_last(), k, b);
        let j = choose|j: int| 0 <= j < q.gs.len() && j != k && (#[trigger] q.gs[j]).x && inside(q, q.gs[j], s0, val(ns, q, w.at), w.n);
        let at = val(ns, q, w.at);
        assert(!(at <= b < at + w.n)) by { if at <= b < at + w.n { assert(rg_has(q.gs[j], s0, b)); } }
        lemma_put_miss(lmem(ns, q, log.drop_last()), at, w.n as nat, val(ns, q, w.t) as nat, b);
    }
}

/// The access lies in an exclusive region of `gs` other than `k`.
fn in_xrg_not(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, at: usize, n: u8, k: usize) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k < gs@.len(),
    ensures r ==> exists|j: int| 0 <= j < gs@.len() && j != k && (#[trigger] gs@[j]).x && forall|q: Rho, lay: Layout, s0: MState|
        #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) ==> inside(q, gs@[j], s0, val(a.ns@, q, at), n),
{
    match in_xrgs(a, gs, fs, at, n) { Some(j) => { assert(j != k ==> gs@[j as int].x); j != k }, None => false }
}

/// The access lies in a region that no logged write meets: it reads the memory of the last cut.
#[verifier::spinoff_prover]
pub fn log_off(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, log: &Vec<Wr>, at: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), log_in(a.ns@, log@),
    ensures r ==> forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@)
            ==> le_bytes(lmem(a.ns@, q, log@), val(a.ns@, q, at), n as nat) == le_bytes(q.mem, val(a.ns@, q, at), n as nat),
{
    hide(rg_ok);
    hide(inside);
    hide(le_bytes);
    hide(lmem);
    if log.len() == 0 {
        assert(forall|q: Rho| #[trigger] lmem(a.ns@, q, log@) == q.mem) by { reveal_with_fuel(lmem, 1); }
        return true;
    }
    let mut k: usize = 0;
    while k < gs.len() && !in_rg(a, fs, gs[k], at, n)
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k <= gs@.len(),
        ensures
            k <= gs@.len(),
            k < gs@.len() ==> forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                pin(q, lay, s0) && rg_ok(gs@[k as int], lay, s0) && facts_ok(a.ns@, q, fs@) ==> inside(q, gs@[k as int], s0, val(a.ns@, q, at), n),
        decreases gs.len() - k,
    {
        k = k + 1;
    }
    if k >= gs.len() || matches!(gs[k].len, RLen::Rom { .. }) { return false; }
    let mut i: usize = 0;
    while i < log.len()
        invariant
            a.wf(), facts_in(a.ns@, fs@), log_in(a.ns@, log@), i <= log@.len(), k < gs@.len(), !(gs@[k as int].len is Rom),
            forall|q: Rho, lay: Layout, s0: MState, h: int| #![trigger pin(q, lay, s0), wr_off(a.ns@, q, s0, log@[h], k as int)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && 0 <= h < i ==> wr_off(a.ns@, q, s0, log@[h], k as int),
        decreases log.len() - i,
    {
        let w = log[i];
        assert(wr_in(a.ns@, log@[i as int]));
        if !in_xrg_not(a, gs, fs, w.at, w.n, k) { return false; }
        proof {
            let j = choose|j: int| 0 <= j < gs@.len() && j != k && (#[trigger] gs@[j]).x && forall|q: Rho, lay: Layout, s0: MState|
                #![trigger pin(q, lay, s0), val(a.ns@, q, w.at)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) ==> inside(q, gs@[j], s0, val(a.ns@, q, w.at), w.n);
            assert forall|q: Rho, lay: Layout, s0: MState, h: int| #![trigger pin(q, lay, s0), wr_off(a.ns@, q, s0, log@[h], k as int)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && 0 <= h < i + 1 implies wr_off(a.ns@, q, s0, log@[h], k as int) by {
                if h == i { assert(inside(q, gs@[j], s0, val(a.ns@, q, w.at), w.n)); assert(q.gs[j].x); }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@)
                implies le_bytes(lmem(a.ns@, q, log@), val(a.ns@, q, at), n as nat) == le_bytes(q.mem, val(a.ns@, q, at), n as nat) by {
            let v = val(a.ns@, q, at);
            assert(rg_ok(gs@[k as int], lay, s0));
            assert(inside(q, gs@[k as int], s0, v, n));
            assert(v + n <= 0x1_0000_0000_0000_0000) by { reveal(rg_ok); reveal(inside); }
            assert forall|j: int| 0 <= j < q.gs.len() && (#[trigger] q.gs[j]).x implies s0.gpr[q.gs[j].p as int] + rg_len(q.gs[j], s0) * q.gs[j].w <= 0x1_0000_0000_0000_0000 by {
                assert(rg_ok(q.gs[j], lay, s0));
                reveal(rg_ok);
            }
            assert forall|j: int| 0 <= j < n implies lmem(a.ns@, q, log@)[#[trigger] wrap(v + j)] == q.mem[wrap(v + j)] by {
                reveal(inside);
                lemma_wrap_id((v + j) as u64);
                assert(rg_has(gs@[k as int], s0, (v + j) as u64));
                assert forall|h: int| 0 <= h < log@.len() implies wr_off(a.ns@, q, s0, #[trigger] log@[h], k as int) by {}
                lemma_log_off(a.ns@, q, s0, log@, k as int, (v + j) as u64);
            }
            crate::mem_run::lemma_le_same(lmem(a.ns@, q, log@), q.mem, v, n as nat);
        }
    }
    true
}

/// Store the `n` low bytes of `v` at the operand, in an exclusive region: the address's term.
#[verifier::spinoff_prover]
pub fn sym_rg_write(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, mm: Mem, w: Width, v: usize) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(v), !mm.rip, !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ad) ==> final(a).has(ad) && ms_in(final(a).ns@, stk, *final(m)) && final(m).pc == old(m).pc
            && forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                #![trigger rel(old(a).ns@, q, lay, s0, *old(m), stk, s), write_opnd(s, Opnd::Mem(mm), w, val(old(a).ns@, q, v), next)]
                rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) ==> {
                    let o = write_opnd(s, Opnd::Mem(mm), w, val(old(a).ns@, q, v), next);
                    &&& o is Some && o->Some_0.1 == seq![Leak::Wr(val(final(a).ns@, q, ad), width_bytes(w))] && o->Some_0.0.rip == s.rip
                    &&& rel(final(a).ns@, q, lay, s0, *final(m), stk, o->Some_0.0)
                },
{
    hide(op_val);
    hide(put_bytes);
    hide(in_x);
    hide(inside);
    let ghost a0 = *a;
    let ghost m0 = *m;
    let ad = sym_ea(a, stk, m, mm);
    let n = wn_x(w);
    proof { lemma_rel_ext(a0, *a, stk, m0); crate::tv_cut::lemma_facts_ext(a0, *a, fs@); lemma_ext(a0, *a); }
    let k = match in_xrgs(a, gs, fs, ad, n) { Some(k) => k, None => return None };
    let wr = Wr { at: ad, n, t: v };
    m.log.push(wr);
    proof {
        assert(wr_in(a.ns@, wr));
        assert(ms_in(a.ns@, stk, *m)) by {
            assert forall|j: int| 0 <= j < m.log@.len() implies wr_in(a.ns@, #[trigger] m.log@[j]) by { if j < m0.log@.len() { assert(m.log@[j] == m0.log@[j]); } }
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(a0.ns@, q, lay, s0, m0, stk, s), write_opnd(s, Opnd::Mem(mm), w, val(a0.ns@, q, v), next)]
            rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) implies ({
                let o = write_opnd(s, Opnd::Mem(mm), w, val(a0.ns@, q, v), next);
                &&& o is Some && o->Some_0.1 == seq![Leak::Wr(val(a.ns@, q, ad), width_bytes(w))] && o->Some_0.0.rip == s.rip
                &&& rel(a.ns@, q, lay, s0, *m, stk, o->Some_0.0)
            }) by {
            assert(rel(a.ns@, q, lay, s0, m0, stk, s));
            assert(pin(q, lay, s0));
            assert(val(a.ns@, q, ad) == ea(s, mm, next));
            assert(val(a.ns@, q, v) == val(a0.ns@, q, v));
            assert(facts_ok(a.ns@, q, fs@));
            assert(inside(q, gs@[k as int], s0, val(a.ns@, q, ad), n));
            assert(in_x(q, q.gs, s0, val(a.ns@, q, ad), n)) by { reveal(in_x); }
            lemma_wr_rel(a.ns@, q, lay, s0, m0, *m, stk, s, wr);
        }
    }
    Some(ad)
}

proof fn lemma_exec_store(fs: u64, i: Instr, w: Width, mm: Mem, src: Opnd, s: MState, x: u64, s2: MState, wl: Seq<Leak>)
    requires
        i == (Instr::Mov { w, dst: Opnd::Mem(mm), src }), src is Reg || src is RegH || src is Imm, read_opnd(s, src, w, s.rip) == Some((x, Seq::<Leak>::empty())),
        write_opnd(s, Opnd::Mem(mm), w, x, s.rip) == Some((s2, wl)),
    ensures exec_instr(fs, i, s) == Some((s2, wl)), doit(i),
{
    hide(read_opnd);
    hide(write_opnd);
    assert(Seq::<Leak>::empty() + wl =~= wl);
}

/// MOV into an exclusive region; `None` for any other form and for an access not shown inside one.
#[verifier::spinoff_prover]
pub fn sym_wr(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go is On
            &&& transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, ls@)
        },
{
    hide(op_val);
    hide(exec_instr);
    hide(doit);
    hide(eff_at);
    hide(transfers);
    hide(sls_in);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(sl_vals);
    hide(rd_ev);
    let (w, mm, src) = match *i { Instr::Mov { w, dst: Opnd::Mem(mm), src } => (w, mm, src), _ => return None };
    if mm.rip || matches!(w, Width::W16) || !matches!(src, Opnd::Reg(_) | Opnd::RegH(_) | Opnd::Imm(_)) { return None; }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let pc = m.pc;
    let (t, rd) = match sym_read(a, stk, m, src, w) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let ad = match sym_rg_write(a, stk, gs, fs, m, mm, w, t) { Some(x) => x, None => return None };
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let n = wn_x(w);
    proof { lemma_ext_trans(a0, a1, *a); }
    let mut ls: Vec<SL> = Vec::new();
    ls.push(SL::Pc(pc));
    ls.push(SL::Wr(ad, n));
    let ghost ev = seq![SL::Wr(ad, n)];
    proof {
        assert(ls@ =~= seq![SL::Pc(pc)] + ev);
        assert(sls_in(a.ns@, ls@)) by { reveal(sls_in); }
        assert(ms_in(a.ns@, stk, *m)) by { assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len()); }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, *i, l as nat, Go::On, None, ev, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let x = val(a1.ns@, q, t);
            assert(read_opnd(s1, src, w, s1.rip) == Some((x, rd_ev(a1.ns@, q, rd, n))));
            assert(rd is None);
            assert(rd_ev(a1.ns@, q, rd, n) =~= Seq::<Leak>::empty()) by { reveal(rd_ev); }
            assert(facts_ok(a1.ns@, q, fs@));
            let out = write_opnd(s1, Opnd::Mem(mm), w, x, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0));
            let (s2, wl) = out->Some_0;
            assert(sl_vals(a.ns@, q, ev) =~= wl) by { reveal(sl_vals); assert(n as nat == width_bytes(w)); }
            assert(rebased(lay.base, *i) == *i);
            lemma_exec_store(lay.fs, *i, w, mm, src, s1, x, s2, wl);
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, *i, None, ev, q, lay, s0, s, s2);
        }
        lemma_transfers_rg(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, *i, l as nat, ev, ls@);
    }
    Some((Go::On, ls))
}

} // verus!
