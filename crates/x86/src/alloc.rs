//! The allocator's entry points (docs/x86/runtime.md §2): fixed instruction sequences in the image, with contracts in
//! `asm`'s form, as `mem` has them. A caller gives the address of the records in rdi and Rust's layout after it.
//! **The address returned, and whether a call fails, is `heap::model::answer`**: a function of the areas reserved at
//! start-up and of the requests and frees so far, with their sizes, alignments and addresses. No byte of a block enters it,
//! nor the trace.
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
use crate::asm::Contract;
#[cfg(verus_keep_ghost)]
use crate::asm::asm_row;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use heap::model::*;
use vstd::prelude::*;

verus! {

/// The symbol values of the two: `rt_alloc(hp, size, align) -> address or 0` and `rt_free(hp, ptr, size, align)`.
#[derive(Clone, Copy)]
pub struct AllocTab { pub alloc: u64, pub free: u64 }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum AllocFn { Alloc, Free }

pub open spec fn alloc_sym(t: AllocTab, f: AllocFn) -> u64 { match f { AllocFn::Alloc => t.alloc, AllocFn::Free => t.free } }

/// The request a call makes, from the C arguments: rdi the records, then rsi, rdx, rcx (psABI §3.2.3).
pub open spec fn req_of(f: AllocFn, s: MState) -> Req {
    match f {
        AllocFn::Alloc => Req::Alloc { size: s.gpr[6], align: s.gpr[2] },
        AllocFn::Free => Req::Free { ptr: s.gpr[6], size: s.gpr[2], align: s.gpr[1] },
    }
}

/// The request is one Rust's allocation API makes: `size` and `align` at least 1; a freed block is live, of the same class.
pub open spec fn req_ok(h: HeapV, r: Req) -> bool {
    match r {
        Req::Alloc { size, align } => size >= 1 && align >= 1,
        Req::Free { ptr, size, align } => size >= 1 && align >= 1 && live(h, cls_of(size, align), ptr),
    }
}

pub open spec fn alloc_pre(f: AllocFn, s: MState) -> bool {
    let (hp, sp) = (s.gpr[7], s.gpr[4]);
    &&& state_ok(s)
    &&& !s.df
    &&& heap_ok(s, hp)
    &&& req_ok(view(s, hp), req_of(f, s))
    &&& mapped(s, sp, 8)
    &&& forall|k: int| 0 <= k < 8 ==> !own(s, hp, #[trigger] wrap(sp + k) as int)
}

/// The heap takes `heap::model::step`, whose address is in rax after an allocation. Only the allocator's own bytes
/// change: every block keeps its contents. The last clause is the same for a whole history: the address is
/// `answer(h0, rs, request)`.
pub open spec fn alloc_post(f: AllocFn, s: MState, s2: MState) -> bool {
    let hp = s.gpr[7];
    let r = req_of(f, s);
    &&& sysv_ret(s, s2)
    &&& s2.wr == s.wr
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|a: u64| s.mem.dom().contains(a) && !own(s, hp, a as int) ==> #[trigger] s2.mem[a] == s.mem[a]
    &&& heap_ok(s2, hp)
    &&& forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a)
    &&& view(s2, hp) == step(view(s, hp), r).0
    &&& f is Alloc ==> s2.gpr[0] == step(view(s, hp), r).1
    &&& forall|h0: HeapV, rs: Seq<Req>| #[trigger] replay(h0, rs) == view(s, hp) ==>
        view(s2, hp) == replay(h0, rs.push(r)) && (f is Alloc ==> s2.gpr[0] == answer(h0, rs, r))
}

/// The words the trace depends on besides the address of the code and `rsp`: the arguments, and the class's record.
pub open spec fn alloc_pubs(f: AllocFn, s: MState) -> Seq<u64> {
    let hp = s.gpr[7];
    match f {
        AllocFn::Alloc => {
            let b = cls_of(s.gpr[6], s.gpr[2]);
            seq![hp, s.gpr[6], s.gpr[2], rec_w(s, hp, b, 0), rec_w(s, hp, b, 1), rec_w(s, hp, b, 2), rec_w(s, hp, b, 3)]
        },
        AllocFn::Free => seq![hp, s.gpr[2], s.gpr[1], rec_w(s, hp, cls_of(s.gpr[2], s.gpr[1]), 0)],
    }
}

// SC-STUB: cl-x86-rt
pub open spec fn alloc_leak(f: AllocFn, at: u64, rsp: u64, v: Seq<u64>) -> Seq<Leak> { seq![] }

/// `f`'s row: it makes no system call.
pub open spec fn alloc_contract(f: AllocFn) -> Contract {
    Contract {
        pre: |s: MState| alloc_pre(f, s),
        post: |s: MState, s2: MState, calls: Seq<(MState, MState)>| alloc_post(f, s, s2) && calls.len() == 0,
        pubs: |s: MState| alloc_pubs(f, s),
        leak: |at: u64, rsp: u64, v: Seq<u64>| alloc_leak(f, at, rsp, v),
    }
}

pub open spec fn alloc_ok(img: Image, t: AllocTab) -> bool {
    forall|f: AllocFn| asm_row(img, #[trigger] alloc_sym(t, f), alloc_contract(f))
}

/// The image can be loaded and holds the two routines at their symbols.
// SC-STUB: cl-x86-rt
pub fn check_alloc(img: &Image, t: &AllocTab) -> (r: bool)
    ensures r ==> alloc_ok(*img, *t),
{
    false
}

} // verus!
