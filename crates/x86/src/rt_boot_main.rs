//! From the kernel to the verified `rt::start::main`: `_start`'s theorem (`rt_boot`) and `rt_start`'s row (`rt_glue_end`), one after the other.
//!
//! `rt_boot::handed` speaks of the 8 bytes `_start` writes below `rsp`. `rt_start` needs two things more, which stand here as hypotheses of the
//! theorem (`main_stack`): `rsp` is a multiple of 16 when the process starts (psABI §3.4.1), and 16 more bytes are stack.
use crate::abi::Layout;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::*;
use crate::rt_boot_x::check_boot;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_at::*;
use crate::rt_glue_end::check_start;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::*;
use crate::state::*;
use crate::step::Env;
use vstd::prelude::*;

verus! {

/// The stack at the start: `rsp` is a multiple of 16, and the 24 bytes below it are stack and not the allocator's records.
pub open spec fn main_stack(t: Boot, base: u64, s: MState) -> bool {
    &&& s.gpr[4] % 16 == 0 && s.gpr[4] >= 24
    &&& forall|a: u64| s.gpr[4] - 24 <= a < s.gpr[4] ==> #[trigger] s.mem.dom().contains(a) && s.wr.contains(a) && !(base + t.recs <= a < base + t.recs + RECS())
}

/// `u` is the entry of `main(records, mode)`: what `rt::start::main` requires of the records, by the machine's memory, and the ABI's entry.
pub open spec fn at_main(img: Image, t: Boot, main: u64, base: u64, s: MState, u: MState) -> bool {
    &&& loaded(img, base, u) && u.rip == wrap(base + main) && abi_in(u) && u.gpr[4] == s.gpr[4] - 24
    &&& u.gpr[7] == base + t.recs && u.gpr[7] % 8 == 0 && recs_zero(u, base + t.recs) && u.gpr[6] <= 1
    &&& u.mem.dom() == s.mem.dom() && u.wr == s.wr && forall|a: u64| !(s.gpr[4] - 24 <= a < s.gpr[4]) ==> #[trigger] u.mem[a] == s.mem[a]
}

pub open spec fn main_run(img: Image, t: Boot, main: u64, base: u64, fs: u64, e: Env, s: MState) -> bool {
    exists|u: MState, tr: Seq<Leak>, n: nat| #[trigger] goes(boot_fix(img, t, base, fs, e, s), s, u, tr, n) && at_main(img, t, main, base, s, u)
}

/// **From every state the kernel hands over the run comes to the entry of `main`**, without a system call.
pub open spec fn main_ok(img: Image, t: Boot, main: u64) -> bool {
    forall|base: u64, fs: u64, e: Env, s: MState| #[trigger] handed(img, base, s) && s.rip == base + t.start && main_stack(t, base, s) ==>
        #[trigger] main_run(img, t, main, base, fs, e, s)
}

#[verifier::spinoff_prover]
proof fn lemma_main(img: Image, t: Boot, main: u64, base: u64, fs: u64, e: Env, s: MState)
    requires boot_run(img, t, base, fs, e, s), starts(img, t.main, main), state_ok(s), main_stack(t, base, s),
    ensures main_run(img, t, main, base, fs, e, s),
{
    hide(loaded);
    let z = boot_fix(img, t, base, fs, e, s);
    let (s2, t1, n1) = choose|s2: MState, tr: Seq<Leak>, m: nat| #[trigger] goes(z, s, s2, tr, m) && booted(img, t, base, s, s2);
    let r = s2.gpr[4];
    let lay = Layout { base, fs, ret: boot_ret(t, base), rsp: r, stk: 0, ptrs: seq![], args: seq![] };
    assert(le_bytes(s2.mem, r, 8) == lay.ret) by { lemma_push(s, r, lay.ret); }
    lemma_push(s, r, lay.ret);
    assert(room(s2, r as int, DOWN)) by { assert forall|a: u64| r - DOWN <= a < r implies #[trigger] s2.mem.dom().contains(a) && s2.wr.contains(a) by { assert(s.mem.dom().contains(a)); } }
    assert forall|a: u64| r <= a < r + 8 implies #[trigger] s2.mem.dom().contains(a) by { assert(s.mem.dom().contains(a)); }
    assert(abi_in(s2));
    assert(wrap(base + t.main) == s2.rip);
    assert(enters(img, t.main, lay, s2));
    assert(main_from(img, main, e, lay, s2));
    let y = Fix { ctx: crate::abi::ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: 0, at: 0, bs: seq![] };
    let (u, t2, n2) = choose|u: MState, tr: Seq<Leak>, n: nat| #[trigger] goes(y, s2, u, tr, n) && in_main(img, main, lay, s2, u);
    lemma_goes_as(y, z, s2, u, t2, n2);
    lemma_goes_trans(z, s, s2, u, t1, n1, t2, n2);
    assert(recs_zero(u, base + t.recs)) by {
        assert forall|a: u64| base + t.recs <= a < base + t.recs + RECS() implies #[trigger] zero_at(u, a) by {
            assert(zero_at(s2, a));
            if s.gpr[4] - 24 <= a < s.gpr[4] { assert(s.mem.dom().contains(a)); }
        }
    }
    assert(at_main(img, t, main, base, s, u));
}

/// The push changes 8 mapped bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_push(s: MState, r: u64, v: u64)
    requires r + 8 <= u64::MAX, forall|a: u64| r <= a < r + 8 ==> #[trigger] s.mem.dom().contains(a),
    ensures ({
        let m = put_bytes(s.mem, r, 8, v as nat);
        m.dom() == s.mem.dom() && le_bytes(m, r, 8) == v && forall|a: u64| !(r <= a < r + 8) ==> #[trigger] m[a] == s.mem[a]
    }),
{
    assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(r + k)) by { let x = wrap(r + k); assert(x == r + k); }
    vstd::arithmetic::power2::lemma2_to64();
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000);
    lemma_put_frame(s.mem, r, 8, v as nat);
    crate::alloc_heap::lemma_put_get(s.mem, r, 8, v as nat);
}

/// `_start`, `rt_start` (`t`) and `rt::start::main` at `main`.
pub fn check_main(img: &Image, t: &Boot, main: u64) -> (r: bool)
    ensures r ==> boot_ok(*img, *t) && main_ok(*img, *t, main),
{
    hide(starts);
    if !check_boot(img, t) || !check_start(img, main, t.main) { return false; }
    proof {
        assert forall|base: u64, fs: u64, e: Env, s: MState| #[trigger] handed(*img, base, s) && s.rip == base + t.start && main_stack(*t, base, s)
            implies #[trigger] main_run(*img, *t, main, base, fs, e, s) by { assert(boot_run(*img, *t, base, fs, e, s)); lemma_main(*img, *t, main, base, fs, e, s); }
    }
    true
}

} // verus!
