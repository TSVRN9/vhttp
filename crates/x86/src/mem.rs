//! The byte routines (docs/x86/design.md §6): `memcpy`, `memmove`, `memset` and `bcmp`, which LLVM calls from code whose
//! MIR has no such call. They are our own instructions in the image, with no MIR body, so each is proved against
//! `step::run` itself: `check_mem` compares the bytes at its symbol with `mem_code`, and the proof runs those bytes.
//! Each leaks its addresses and its length and nothing of the data: `bcmp` reads both buffers to the end, and the
//! value `memset` stores is not in its trace.
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
use crate::asm::Contract;
#[cfg(verus_keep_ghost)]
use crate::asm::asm_row;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, Layout};
#[cfg(verus_keep_ghost)]
use crate::asm::{asm_entry, asm_returns};
#[cfg(verus_keep_ghost)]
use crate::mem_cmp::{cmp_leak, lemma_cmp};
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_cpy::{cpy_leak, lemma_cpy};
use crate::mem_img::{cmp_code_x, cpy_code_x, holds_x, img_ok_x, set_code_x};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds, lemma_returned, lemma_state0, state0};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_set::{lemma_set, set_leak};
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::*;
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum MemFn { Memcpy, Memmove, Memset, Bcmp }

/// The symbol values of the four.
#[derive(Clone, Copy)]
pub struct MemTab { pub memcpy: u64, pub memmove: u64, pub memset: u64, pub bcmp: u64 }

pub open spec fn mem_sym(t: MemTab, f: MemFn) -> u64 {
    match f { MemFn::Memcpy => t.memcpy, MemFn::Memmove => t.memmove, MemFn::Memset => t.memset, MemFn::Bcmp => t.bcmp }
}

/// The machine code of `f`: position-independent, no call, no stack use but its RET, no STD.
pub open spec fn mem_code(f: MemFn) -> Seq<u8> {
    match f { MemFn::Memcpy | MemFn::Memmove => cpy_code(), MemFn::Memset => set_code(), MemFn::Bcmp => cmp_code() }
}

/// `f`'s trace, from its load address `at`, `rsp` and its arguments: the two pointers and the length (`q` is 0 for
/// `memset`, whose second argument is data).
pub open spec fn mem_leak(f: MemFn, at: u64, rsp: u64, d: u64, q: u64, n: u64) -> Seq<Leak> {
    match f {
        MemFn::Memcpy | MemFn::Memmove => cpy_leak(at, rsp, d, q, n),
        MemFn::Memset => set_leak(at, rsp, d, n),
        MemFn::Bcmp => cmp_leak(at, rsp, d, q, n),
    }
}

pub open spec fn within(a: int, d: u64, n: u64) -> bool { d <= a < d + n }

/// The caller's side, on the C arguments `d` = rdi, `q` = rsi, `n` = rdx (psABI §3.2.3): the ranges are mapped, do not
/// wrap, and what is written leaves the return address alone. `memcpy` admits overlap: it is `memmove`.
pub open spec fn mem_pre(f: MemFn, s: MState) -> bool {
    let (d, q, n, sp) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[4]);
    &&& state_ok(s)
    &&& !s.df
    &&& mapped(s, sp, 8)
    &&& d + n <= if f is Bcmp { u64::MAX as int } else { 0x1_0000_0000_0000_0000 }
    &&& if f is Bcmp { mapped(s, d, n as nat) } else {
        writable(s, d, n as nat) && mapped(s, d, n as nat) && forall|k: int| 0 <= k < 8 ==> !within(#[trigger] wrap(sp + k) as int, d, n)
    }
    &&& f is Memset || (q + n <= (if f is Bcmp { u64::MAX as int } else { 0x1_0000_0000_0000_0000 }) && mapped(s, q, n as nat))
}

/// The byte at `a` afterwards.
pub open spec fn mem_byte(f: MemFn, s: MState, a: u64) -> u8 {
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    if f is Bcmp || !within(a as int, d, n) { s.mem[a] }
    else if f is Memset { (q % 0x100) as u8 }
    else { s.mem[(q + (a - d)) as u64] }
}

/// The result (ISO C 7.26.2, 7.26.6; POSIX `bcmp`): the written range holds the source as it was at entry, or the fill
/// byte, and no other byte changes; rax is `d`. For `bcmp`, eax is 0 exactly when the ranges are equal.
pub open spec fn mem_post(f: MemFn, s: MState, s2: MState) -> bool {
    let (d, q, n) = (s.gpr[7], s.gpr[6], s.gpr[2]);
    &&& sysv_ret(s, s2)
    &&& s2.wr == s.wr
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|a: u64| #[trigger] s2.mem[a] == mem_byte(f, s, a)
    &&& if f is Bcmp {
        s2.gpr[0] % 0x1_0000_0000 == 0 <==> forall|k: int| 0 <= k < n ==> #[trigger] s.mem[(d + k) as u64] == s.mem[(q + k) as u64]
    } else { s2.gpr[0] == d }
}

/// `f`'s row: it makes no system call.
pub open spec fn mem_contract(f: MemFn) -> Contract {
    Contract {
        pre: |s: MState| mem_pre(f, s),
        post: |s: MState, s2: MState, calls: Seq<(MState, MState)>| mem_post(f, s, s2) && calls.len() == 0,
        pubs: |s: MState| seq![s.gpr[7], if f is Memset { 0 } else { s.gpr[6] }, s.gpr[2]],
        leak: |at: u64, rsp: u64, v: Seq<u64>| mem_leak(f, at, rsp, v[0], v[1], v[2]),
    }
}

pub open spec fn mem_ok(img: Image, t: MemTab) -> bool {
    forall|f: MemFn| asm_row(img, #[trigger] mem_sym(t, f), mem_contract(f))
}

/// The image has each routine's bytes at its symbol.
#[verifier::opaque]
pub open spec fn mem_in(img: Image, t: MemTab) -> bool { forall|f: MemFn| holds(img, #[trigger] mem_sym(t, f), mem_code(f)) }

/// The run half of `asm_row`: where the image holds `mem_code(f)` at `sym`, `f` meets its contract from every entry.
#[verifier::spinoff_prover]
pub proof fn lemma_mem_returns(img: Image, sym: u64, f: MemFn, e: Env, lay: Layout, s: MState)
    requires
        holds(img, sym, mem_code(f)), asm_entry(img, sym, mem_contract(f), e, lay, s),
    ensures exists|n: nat| #[trigger] asm_returns(img, mem_contract(f), e, lay, s, n),
{
    hide(cpy_code);
    hide(set_code);
    hide(cmp_code);
    hide(cpy_leak);
    hide(set_leak);
    hide(cmp_leak);
    hide(run);
    hide(holds);
    hide(code_in);
    let z = Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: s.rip, bs: mem_code(f) };
    lemma_holds(img, sym, z, lay.base, s);
    let (m, r) = match f {
        MemFn::Memcpy | MemFn::Memmove => lemma_cpy(z, s, f),
        MemFn::Memset => lemma_set(z, s),
        MemFn::Bcmp => lemma_cmp(z, s),
    };
    let tr = mem_leak(f, s.rip, s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2]);
    lemma_goesa_goes(z, s, r, tr, m);
    lemma_returned(z, s, r, tr, m);
    assert(asm_returns(img, mem_contract(f), e, lay, s, m));
}

/// The other half: `f` has an entry in an image that can be loaded, of length 0 at `mem_img::state0`.
#[verifier::spinoff_prover]
proof fn lemma_mem_entry(img: Image, sym: u64, f: MemFn)
    requires img_ok(img),
    ensures exists|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, mem_contract(f), e, lay, s),
{
    hide(crate::elf::loaded);
    hide(env_ok);
    hide(le_bytes);
    lemma_state0(img, sym);
    crate::sys::lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    let s = state0(img, sym);
    let lay = Layout { base: 0, fs: 0, ret: le_bytes(s.mem, s.gpr[4], 8) as u64, rsp: s.gpr[4], stk: 0, ptrs: seq![], args: seq![] };
    crate::xops::lemma_le_bound(s.mem, s.gpr[4], 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(mem_pre(f, s));
    assert(asm_entry(img, sym, mem_contract(f), e, lay, s));
}

proof fn lemma_mem_row(img: Image, sym: u64, f: MemFn)
    requires img_ok(img), holds(img, sym, mem_code(f)),
    ensures asm_row(img, sym, mem_contract(f)),
{
    let c = mem_contract(f);
    lemma_mem_entry(img, sym, f);
    assert forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s) implies
        exists|n: nat| #[trigger] asm_returns(img, c, e, lay, s, n) by {
        lemma_mem_returns(img, sym, f, e, lay, s);
    }
}

/// The image can be loaded and holds `mem_code(f)` at each of the four symbols.
pub fn check_mem(img: &Image, t: &MemTab) -> (r: bool)
    ensures r ==> mem_ok(*img, *t) && mem_in(*img, *t),
{
    let (cpy, set, cmp) = (cpy_code_x(), set_code_x(), cmp_code_x());
    let ok = img_ok_x(img) && holds_x(img, t.memcpy, &cpy) && holds_x(img, t.memmove, &cpy)
        && holds_x(img, t.memset, &set) && holds_x(img, t.bcmp, &cmp);
    proof {
        if ok {
            assert(mem_in(*img, *t)) by { reveal(mem_in); }
            assert forall|f: MemFn| asm_row(*img, #[trigger] mem_sym(*t, f), mem_contract(f)) by {
                lemma_mem_row(*img, mem_sym(*t, f), f);
            }
        }
    }
    ok
}

} // verus!
