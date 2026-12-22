//! The allocator's entry points (docs/x86/runtime.md §2): fixed instruction sequences in the image, with contracts in
//! `asm`'s form, as `mem` has them. A caller gives the address of the records in rdi and Rust's layout after it.
//! **The address returned, and whether a call fails, is `heap::model::answer`**: a function of the areas reserved at
//! start-up and of the requests and frees so far, with their sizes, alignments and addresses. No byte of a block enters it,
//! nor the trace.
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret, Layout};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_run::{leak_alloc, leak_free, lemma_alloc, lemma_free};
use crate::alloc_wit::low_x;
#[cfg(verus_keep_ghost)]
use crate::alloc_wit::{lemma_wit, low, wit};
use crate::asm::Contract;
#[cfg(verus_keep_ghost)]
use crate::asm::{asm_entry, asm_returns, asm_row};
use crate::elf::Image;
use crate::mem_img::{holds_x, img_ok_x};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds, lemma_returned};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_code::{alloc_code_x, free_code_x};
#[cfg(verus_keep_ghost)]
use crate::rt_code::{alloc_code, free_code};
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run, Env};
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
/// change: every block keeps its contents. `served` spells the step out for the caller: the block is live, long enough,
/// aligned, and meets no other live block. The last clause is the same for a whole history: the address is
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
    &&& served(view(s, hp), r, view(s2, hp), s2.gpr[0])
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

/// The trace, from the load address, `rsp` and `alloc_pubs`.
pub open spec fn alloc_leak(f: AllocFn, at: u64, rsp: u64, v: Seq<u64>) -> Seq<Leak> {
    match f {
        AllocFn::Alloc => leak_alloc(at, rsp, v[0], v[1], v[2], v[3], v[4], v[5], v[6]),
        AllocFn::Free => leak_free(at, rsp, v[0], v[1], v[2], v[3]),
    }
}

/// `f`'s row: it makes no system call.
pub open spec fn alloc_contract(f: AllocFn) -> Contract {
    Contract {
        pre: |s: MState| alloc_pre(f, s),
        post: |s: MState, s2: MState, calls: Seq<(MState, MState)>| alloc_post(f, s, s2) && calls.len() == 0,
        pubs: |s: MState| alloc_pubs(f, s),
        leak: |at: u64, rsp: u64, v: Seq<u64>| alloc_leak(f, at, rsp, v),
    }
}

/// Every entry returns within 25 steps, whatever the heap holds: O(1) per call, not amortized.
pub open spec fn prompt(img: Image, sym: u64, c: Contract) -> bool {
    forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s) ==>
        exists|n: nat| n <= 25 && #[trigger] asm_returns(img, c, e, lay, s, n)
}

pub open spec fn alloc_ok(img: Image, t: AllocTab) -> bool {
    forall|f: AllocFn| asm_row(img, #[trigger] alloc_sym(t, f), alloc_contract(f)) && prompt(img, alloc_sym(t, f), alloc_contract(f))
}

pub open spec fn alloc_code_of(f: AllocFn) -> Seq<u8> { match f { AllocFn::Alloc => alloc_code(), AllocFn::Free => free_code() } }

/// The run half of the row.
#[verifier::spinoff_prover]
proof fn lemma_alloc_returns(img: Image, sym: u64, f: AllocFn, e: Env, lay: Layout, s: MState)
    requires holds(img, sym, alloc_code_of(f)), asm_entry(img, sym, alloc_contract(f), e, lay, s),
    ensures exists|n: nat| n <= 25 && #[trigger] asm_returns(img, alloc_contract(f), e, lay, s, n),
{
    hide(alloc_code);
    hide(free_code);
    hide(run);
    hide(holds);
    hide(code_in);
    hide(leak_alloc);
    hide(leak_free);
    hide(heap_ok);
    let z = Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: s.rip, bs: alloc_code_of(f) };
    lemma_holds(img, sym, z, lay.base, s);
    let (m, r) = match f { AllocFn::Alloc => lemma_alloc(z, s), AllocFn::Free => lemma_free(z, s) };
    let tr = alloc_leak(f, s.rip, s.gpr[4], alloc_pubs(f, s));
    assert(goes(z, s, r, tr, m));
    lemma_returned(z, s, r, tr, m);
    assert(asm_returns(img, alloc_contract(f), e, lay, s, m));
}

/// The other half: an entry state exists.
#[verifier::spinoff_prover]
proof fn lemma_alloc_entry(img: Image, sym: u64, f: AllocFn)
    requires img_ok(img), low(img),
    ensures exists|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, alloc_contract(f), e, lay, s),
{
    hide(crate::elf::loaded);
    hide(env_ok);
    hide(le_bytes);
    hide(alloc_pre);
    hide(wit);
    lemma_wit(img, sym, f);
    crate::sys::lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    let s = wit(img, sym, f);
    let lay = Layout { base: 0, fs: 0, ret: le_bytes(s.mem, s.gpr[4], 8) as u64, rsp: s.gpr[4], stk: 0, ptrs: seq![] };
    lemma_le_max(s.mem, s.gpr[4]);
    assert(asm_entry(img, sym, alloc_contract(f), e, lay, s));
}

proof fn lemma_alloc_row(img: Image, sym: u64, f: AllocFn)
    requires img_ok(img), low(img), holds(img, sym, alloc_code_of(f)),
    ensures asm_row(img, sym, alloc_contract(f)), prompt(img, sym, alloc_contract(f)),
{
    hide(holds);
    hide(asm_entry);
    hide(asm_returns);
    hide(alloc_code_of);
    hide(alloc_contract);
    let c = alloc_contract(f);
    lemma_alloc_entry(img, sym, f);
    assert forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s) implies
        exists|n: nat| n <= 25 && #[trigger] asm_returns(img, c, e, lay, s, n) by {
        lemma_alloc_returns(img, sym, f, e, lay, s);
    }
}

/// The image can be loaded, ends below 2^46, and holds the two routines at their symbols.
pub fn check_alloc(img: &Image, t: &AllocTab) -> (r: bool)
    ensures r ==> alloc_ok(*img, *t),
{
    hide(asm_row);
    hide(prompt);
    hide(alloc_contract);
    hide(img_ok);
    hide(low);
    hide(holds);
    hide(alloc_code);
    hide(free_code);
    let (a, f) = (alloc_code_x(), free_code_x());
    let ok = img_ok_x(img) && low_x(img) && holds_x(img, t.alloc, &a) && holds_x(img, t.free, &f);
    proof {
        if ok {
            assert forall|f: AllocFn| asm_row(*img, #[trigger] alloc_sym(*t, f), alloc_contract(f)) && prompt(*img, alloc_sym(*t, f), alloc_contract(f)) by {
                lemma_alloc_row(*img, alloc_sym(*t, f), f);
            }
        }
    }
    ok
}

} // verus!
