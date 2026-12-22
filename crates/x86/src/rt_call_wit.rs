//! `rt_call`'s contracts are not empty: whatever fits a row can be passed in some state, and the wrapper can come back from it. So
//! `sys6_may` is not true for want of a state, and `sys6_did`, which `crates/rt` takes for true after a call, is never false.
#[cfg(verus_keep_ghost)]
use crate::alloc_heap::lemma_put_get;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_call::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use vstd::prelude::*;

verus! {

/// Room for one slice, 2^56 bytes: slice `k` lies at `k` times that, the stack above them all.
pub open spec fn slot() -> int { 0x100_0000_0000_0000 }

pub open spec fn sp() -> u64 { 0x1000_0000_0000_0000 }

spec fn at(a: Seq<Val>, k: int) -> u64 { if a[k] is Num { num(a[k]) } else { (k * slot()) as u64 } }

spec fn byte(a: Seq<Val>, x: u64) -> u8 {
    let (k, i) = (x as int / slot(), x as int % slot());
    if 1 <= k < 7 && i < data(a[k]).len() { data(a[k])[i] } else { 0 }
}

spec fn mem0(a: Seq<Val>) -> Map<u64, u8> { Map::new(Set::range(0u64, u64::MAX), |x: u64| byte(a, x)) }

spec fn call(a: Seq<Val>) -> MState {
    let g = Seq::new(16, |i: int| if i == 7 { at(a, 0) } else if i == 6 { at(a, 1) } else if i == 2 { at(a, 2) } else if i == 1 { at(a, 3) }
        else if i == 8 { at(a, 4) } else if i == 9 { at(a, 5) } else if i == 4 { sp() } else { 0 });
    MState { rip: 0, gpr: g, xmm: Seq::new(16, |i: int| 0u128), flags: arbitrary(), mem: put_bytes(mem0(a), (sp() + 8) as u64, 8, at(a, 6) as nat),
        wr: Set::range(0u64, u64::MAX), df: false, doitm: Doitm::Nop }
}

#[verifier::spinoff_prover]
proof fn lemma_entered(a: Seq<Val>)
    requires a.len() == 7, a[0] is Num, forall|k: int| 0 <= k < 7 ==> room(#[trigger] a[k]) <= slot(),
    ensures entered(call(a), a),
{
    let s = call(a);
    let p = (sp() + 8) as u64;
    assert forall|x: u64| x < u64::MAX implies #[trigger] mem0(a).dom().contains(x) by {}
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    lemma_put_get(mem0(a), p, 8, at(a, 6) as nat);
    lemma_put_frame(mem0(a), p, 8, at(a, 6) as nat);
    assert(wrap(sp() + 8) == p);
    assert(c_arg(s, 6) == at(a, 6));
    assert forall|k: int| 0 <= k < 7 implies c_arg(s, k) == #[trigger] at(a, k) by {}
    assert forall|k: int| 0 <= k < 7 implies held(s, c_arg(s, k), #[trigger] a[k]) by {
        let q = at(a, k);
        assert(c_arg(s, k) == q);
        if !(a[k] is Num) {
            let d = data(a[k]);
            assert(1 <= k && q == k * slot() && q + d.len() <= 7 * slot() + slot());
            assert forall|i: int| 0 <= i < d.len() implies s.mem[#[trigger] wrap(q + i)] == d[i] && s.mem.dom().contains(wrap(q + i)) && s.wr.contains(wrap(q + i)) by {
                let x = wrap(q + i);
                assert(x == k * slot() + i);
                assert(x as int / slot() == k && x as int % slot() == i) by {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int, slot(), k, i);
                }
                assert(mem0(a)[x] == byte(a, x));
            }
            assert(bytes(s, q, d.len()) =~= d);
        }
    }
    assert forall|j: int, k: int| 0 <= j < 7 && 0 <= k < 7 && j != k && #[trigger] a[j] is Out implies
        clear_of(c_arg(s, j) as int, room(a[j]) as int, c_arg(s, k) as int, room(#[trigger] a[k]) as int) by {
        assert(c_arg(s, j) == at(a, j) && c_arg(s, k) == at(a, k));
        if !(a[k] is Num) { assert(room(a[j]) <= slot() && room(a[k]) <= slot()); }
    }
    assert forall|j: int| 0 <= j < 7 && #[trigger] a[j] is Out implies clear_of(c_arg(s, j) as int, room(a[j]) as int, s.gpr[4] as int, 16) by {
        assert(c_arg(s, j) == at(a, j));
    }
    assert(state_ok(s) && mapped(s, s.gpr[4], 16));
}

/// Whatever fits a row can be answered from `k0`, so `sys6_did` is not false of a first call.
pub open spec fn answers(k0: KernV) -> bool {
    forall|a: Seq<Val>| #[trigger] fits(a) && (forall|k: int| 0 <= k < 7 ==> room(#[trigger] a[k]) <= slot())
        ==> exists|o: Seq<Seq<u8>>, r: u64, k1: KernV| #[trigger] sys6_did(a, o, r, k0, k1)
}

pub proof fn lemma_answers(k0: KernV)
    requires k0.own == Set::<u64>::empty(),
    ensures answers(k0),
{
    hide(fits);
    hide(sys6_did);
    assert forall|a: Seq<Val>| #[trigger] fits(a) && (forall|k: int| 0 <= k < 7 ==> room(#[trigger] a[k]) <= slot()) implies
        exists|o: Seq<Seq<u8>>, r: u64, k1: KernV| #[trigger] sys6_did(a, o, r, k0, k1) by { lemma_sat(a, k0); }
}

/// **What fits can be passed, and an answer can come back**, for slices of up to 2^56 bytes and a token that knows nothing.
#[verifier::spinoff_prover]
proof fn lemma_sat(a: Seq<Val>, k0: KernV)
    requires fits(a), forall|k: int| 0 <= k < 7 ==> room(#[trigger] a[k]) <= slot(), k0.own == Set::<u64>::empty(),
    ensures exists|o: Seq<Seq<u8>>, r: u64, k1: KernV| #[trigger] sys6_did(a, o, r, k0, k1),
{
    hide(fits);
    hide(entered);
    hide(le_bytes);
    hide(sys_pre);
    hide(sys_post);
    hide(in_outputs);
    hide(io_abs);
    let s = call(a);
    assert(a.len() == 7 && a[0] is Num) by { reveal(fits); }
    lemma_entered(a);
    lemma_may(a);
    assert(sys6_may(a));
    let c = sys6_call(s);
    assert(sys6_pre(s)) by { assert(entered(s, a) ==> (sys6_contract().pre)(s)); }
    lemma_sys_sat(c);
    let d = failed(c);
    let t = after_ret(d);
    let cs = seq![(c, d)];
    let o = Seq::new(7, |k: int| bytes(t, c_arg(s, k), room(a[k])));
    let k1 = KernV { own: k0.own, log: match io_abs(c, d) { Some(e) => k0.log.push(e), None => k0.log } };
    assert(state_ok(s) && !s.df) by { reveal(entered); }
    lemma_le_max(s.mem, s.gpr[4]);
    assert(crate::abi::sysv_ret(s, t));
    assert(sys6_post(s, t, cs));
    assert(kern_step(k0, k1, s, c, d));
    assert(returned(a, o, t.gpr[0], k0, k1, s, t, cs));
    assert(sys6_did(a, o, t.gpr[0], k0, k1));
}

} // verus!
