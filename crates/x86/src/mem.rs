//! The byte routines (docs/x86/design.md §6): `memcpy`, `memmove`, `memset` and `bcmp`, which LLVM calls from code whose
//! MIR has no such call. They are our own instructions in the image, with no MIR body, so each is proved against
//! `step::run` itself: `check_mem` compares the bytes at its symbol with `mem_code`, and the proof runs those bytes.
//! Each leaks its addresses and its length and nothing of the data: `bcmp` reads both buffers to the end, and the
//! value `memset` stores is not in its trace.
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret};
use crate::abi::Layout;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env};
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

/// The machine code of `f`: position-independent, no call, no stack use but its RET.
// SC-STUB: cl-x86-mem
pub open spec fn mem_code(f: MemFn) -> Seq<u8> {
    seq![]
}

/// `f`'s trace, from its load address `at`, `rsp` and its arguments: the two pointers and the length (`q` is 0 for
/// `memset`, whose second argument is data).
// SC-STUB: cl-x86-mem
pub open spec fn mem_leak(f: MemFn, at: u64, rsp: u64, d: u64, q: u64, n: u64) -> Seq<Leak> {
    seq![]
}

pub open spec fn within(a: int, d: u64, n: u64) -> bool { d <= a < d + n }

/// The caller's side, on the C arguments `d` = rdi, `q` = rsi, `n` = rdx (psABI §3.2.3): the ranges are mapped, do not
/// wrap, and what is written leaves the return address alone. `memcpy` admits overlap: it is `memmove`.
pub open spec fn mem_pre(f: MemFn, s: MState) -> bool {
    let (d, q, n, sp) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[4]);
    &&& state_ok(s)
    &&& mapped(s, sp, 8)
    &&& d + n <= u64::MAX
    &&& if f is Bcmp { mapped(s, d, n as nat) } else {
        writable(s, d, n as nat) && mapped(s, d, n as nat) && forall|k: int| 0 <= k < 8 ==> !within(#[trigger] wrap(sp + k) as int, d, n)
    }
    &&& f is Memset || (q + n <= u64::MAX && mapped(s, q, n as nat))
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
    &&& forall|a: u64| s.mem.dom().contains(a) ==> #[trigger] s2.mem[a] == mem_byte(f, s, a)
    &&& if f is Bcmp {
        s2.gpr[0] % 0x1_0000_0000 == 0 <==> forall|k: int| 0 <= k < n ==> #[trigger] s.mem[(d + k) as u64] == s.mem[(q + k) as u64]
    } else { s2.gpr[0] == d }
}

/// `s` enters `f` in the image loaded as `lay` says.
pub open spec fn mem_entry(img: Image, t: MemTab, f: MemFn, e: Env, lay: Layout, s: MState) -> bool {
    &&& env_ok(e)
    &&& loaded(img, lay.base, s)
    &&& s.rip == wrap(lay.base + mem_sym(t, f))
    &&& lay.rsp == s.gpr[4]
    &&& lay.ret == le_bytes(s.mem, s.gpr[4], 8)
    &&& mem_pre(f, s)
}

pub open spec fn mem_returns(img: Image, f: MemFn, e: Env, lay: Layout, s: MState, n: nat) -> bool {
    let o = run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n);
    &&& o.trace == mem_leak(f, s.rip, lay.rsp, s.gpr[7], if f is Memset { 0 } else { s.gpr[6] }, s.gpr[2])
    &&& o.end matches End::Returned(s2) && mem_post(f, s, s2)
}

/// The code at `f`'s symbol does what `f` promises from every entry, and some entry exists.
pub open spec fn mem_row(img: Image, t: MemTab, f: MemFn) -> bool {
    &&& forall|e: Env, lay: Layout, s: MState| #[trigger] mem_entry(img, t, f, e, lay, s) ==>
        exists|n: nat| #[trigger] mem_returns(img, f, e, lay, s, n)
    &&& exists|e: Env, lay: Layout, s: MState| #[trigger] mem_entry(img, t, f, e, lay, s)
}

pub open spec fn mem_ok(img: Image, t: MemTab) -> bool { forall|f: MemFn| #[trigger] mem_row(img, t, f) }

// SC-STUB: cl-x86-mem
pub fn check_mem(img: &Image, t: &MemTab) -> (r: bool)
    ensures r ==> mem_ok(*img, *t),
{
    false
}

} // verus!
