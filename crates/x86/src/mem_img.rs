//! The byte routines in the image (`mem`): the exec comparison of an image's bytes with `mem_code`'s, what it gives for
//! every state the image is `loaded` in, and `run`'s answer for a routine that `mem_cpy` and its siblings prove.
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
use crate::elf::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::*;
use vstd::prelude::*;

verus! {

/// The file bytes `[sym, sym + bs.len())` of an executable segment are `bs`, no relocation touches them, and the segment
/// goes on after them, so that they do not end at the top of the address space.
pub open spec fn holds(img: Image, sym: u64, bs: Seq<u8>) -> bool {
    &&& exists|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_holds(img.segs@[k], sym, bs)
    &&& forall|j: int| 0 <= j < img.rels@.len() ==> {
        let r = #[trigger] img.rels@[j];
        r.off + 8 <= sym || sym + bs.len() <= r.off
    }
}

pub open spec fn seg_holds(g: Seg, sym: u64, bs: Seq<u8>) -> bool {
    &&& g.x
    &&& g.vaddr <= sym
    &&& sym - g.vaddr + bs.len() <= g.data@.len()
    &&& sym - g.vaddr + bs.len() < g.memsz
    &&& forall|i: int| 0 <= i < bs.len() ==> g.data@[sym - g.vaddr + i] == #[trigger] bs[i]
}

fn seg_holds_x(g: &Seg, sym: u64, bs: &[u8]) -> (r: bool)
    ensures r == seg_holds(*g, sym, bs@),
{
    if !g.x || g.vaddr > sym {
        return false;
    }
    let o = sym - g.vaddr;
    let (n, len) = (bs.len(), g.data.len());
    if o > len as u64 || n > len - o as usize || o >= g.memsz || n as u64 >= g.memsz - o {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == bs@.len(), len == g.data@.len(), o == sym - g.vaddr, o + n <= len, i <= n,
            forall|j: int| 0 <= j < i ==> g.data@[sym - g.vaddr + j] == #[trigger] bs@[j],
        decreases n - i,
    {
        if g.data[o as usize + i] != bs[i] {
            assert(g.data@[sym - g.vaddr + i] != bs@[i as int]);
            return false;
        }
        i += 1;
    }
    true
}

pub fn holds_x(img: &Image, sym: u64, bs: &[u8]) -> (r: bool)
    ensures r == holds(*img, sym, bs@),
{
    let mut found = false;
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant
            k <= img.segs@.len(),
            found == exists|j: int| 0 <= j < k && #[trigger] seg_holds(img.segs@[j], sym, bs@),
        decreases img.segs@.len() - k,
    {
        let h = seg_holds_x(&img.segs[k], sym, bs);
        if h {
            assert(seg_holds(img.segs@[k as int], sym, bs@));
            found = true;
        }
        k += 1;
    }
    if !found {
        return false;
    }
    let n = bs.len() as u64;
    let mut j: usize = 0;
    while j < img.rels.len()
        invariant
            j <= img.rels@.len(), n == bs@.len(),
            forall|i: int| 0 <= i < j ==> {
                let r = #[trigger] img.rels@[i];
                r.off + 8 <= sym || sym + bs@.len() <= r.off
            },
        decreases img.rels@.len() - j,
    {
        let off = img.rels[j].off;
        let below = off <= sym && sym - off >= 8;
        let above = off >= sym && off - sym >= n;
        if !below && !above {
            assert(!(img.rels@[j as int].off + 8 <= sym || sym + bs@.len() <= img.rels@[j as int].off));
            return false;
        }
        j += 1;
    }
    true
}

pub proof fn lemma_rel_none(rels: Seq<Rel>, base: u64, a: int, d: u8, n: nat)
    requires n <= rels.len(), forall|j: int| 0 <= j < n ==> !(base + (#[trigger] rels[j]).off <= a < base + rels[j].off + 8),
    ensures rel_byte(rels, base, a, d, n) == d,
    decreases n,
{
    if n > 0 {
        assert(!(base + rels[n - 1].off <= a < base + rels[n - 1].off + 8));
        lemma_rel_none(rels, base, a, d, (n - 1) as nat);
    }
}

/// Bytes the image holds are in place in every state it is loaded in: at `base + sym`, executable, not writable.
pub proof fn lemma_holds(img: Image, sym: u64, z: Fix, base: u64, s: MState)
    requires holds(img, sym, z.bs), loaded(img, base, s), z.at == wrap(base + sym), z.ctx.code == code_of(img, base),
    ensures code_in(z, s.mem, s.wr), z.at == base + sym,
{
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_holds(img.segs@[k], sym, z.bs);
    let g = img.segs@[k];
    assert(seg_loadable(g, base));
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let a = #[trigger] pc(z, o);
        s.mem.dom().contains(a) && z.ctx.code.contains(a) && !s.wr.contains(a) && s.mem[a] == z.bs[o]
    } by {
        let a = pc(z, o);
        assert(a == base + sym + o);
        assert(seg_hit(g, base, a as int));
        assert(in_code(img, base, a));
        lemma_code_of(img, base, a);
        assert(!stays_w(img, base, g, a as int));
        assert forall|j: int| 0 <= j < img.rels@.len() implies !(base + (#[trigger] img.rels@[j]).off <= a < base + img.rels@[j].off + 8) by {}
        lemma_rel_none(img.rels@, base, a as int, file_byte(g, base, a as int), img.rels@.len());
        assert(g.data@[sym - g.vaddr + o] == z.bs[o]);
    }
}

// ---- an image that can be loaded ----

/// `img` can be loaded at 0: every relocation is RELATIVE, each segment is `seg_loadable` and no two overlap.
pub open spec fn img_ok(img: Image) -> bool {
    &&& forall|k: int| 0 <= k < img.rels@.len() ==> (#[trigger] img.rels@[k]).kind is Relative
    &&& forall|k: int| 0 <= k < img.segs@.len() ==> seg_loadable(#[trigger] img.segs@[k], 0)
    &&& forall|j: int, k: int| 0 <= j < k < img.segs@.len() ==> apart(#[trigger] img.segs@[j], #[trigger] img.segs@[k])
}

pub open spec fn apart(g: Seg, h: Seg) -> bool { g.vaddr + g.memsz <= h.vaddr || h.vaddr + h.memsz <= g.vaddr }

pub fn img_ok_x(img: &Image) -> (r: bool)
    ensures r ==> img_ok(*img),
{
    let mut k: usize = 0;
    while k < img.rels.len()
        invariant k <= img.rels@.len(), forall|i: int| 0 <= i < k ==> (#[trigger] img.rels@[i]).kind is Relative,
        decreases img.rels@.len() - k,
    {
        if !matches!(img.rels[k].kind, RelKind::Relative) {
            return false;
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant
            k <= img.segs@.len(),
            forall|i: int| 0 <= i < k ==> seg_loadable(#[trigger] img.segs@[i], 0),
            forall|i: int, j: int| 0 <= i < j < k ==> apart(#[trigger] img.segs@[i], #[trigger] img.segs@[j]),
        decreases img.segs@.len() - k,
    {
        let h = &img.segs[k];
        // a segment that ends exactly at 2^64 is refused too
        if h.memsz > u64::MAX - h.vaddr || !h.r || (h.w && h.x) {
            return false;
        }
        let mut j: usize = 0;
        while j < k
            invariant
                j <= k < img.segs@.len(), *h == img.segs@[k as int], h.vaddr + h.memsz <= u64::MAX,
                forall|i: int| 0 <= i < k ==> seg_loadable(#[trigger] img.segs@[i], 0),
                forall|i: int| 0 <= i < j ==> apart(#[trigger] img.segs@[i], *h),
            decreases k - j,
        {
            let g = &img.segs[j];
            assert(seg_loadable(img.segs@[j as int], 0));
            let below = g.vaddr <= h.vaddr && h.vaddr - g.vaddr >= g.memsz;
            if !below && h.vaddr + h.memsz > g.vaddr {
                return false;
            }
            j += 1;
        }
        k += 1;
    }
    true
}

pub open spec fn hit(img: Image, a: u64) -> bool { exists|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) }

pub open spec fn hit_at(img: Image, a: u64) -> int { choose|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) }

/// `img` loaded at 0 with every address mapped, those outside its segments writable, `rip` at `sym`, the registers 0.
pub open spec fn state0(img: Image, sym: u64) -> MState {
    let all = Set::<u64>::from_finite_type(|a: u64| true);
    MState {
        rip: sym, gpr: Seq::new(16, |i: int| 0u64), xmm: Seq::new(16, |i: int| 0u128),
        flags: Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None },
        mem: Map::<u64, u8>::new(all, |a: u64| if hit(img, a) {
            rel_byte(img.rels@, 0, a as int, file_byte(img.segs@[hit_at(img, a)], 0, a as int), img.rels@.len())
        } else { 0u8 }),
        wr: Set::<u64>::from_finite_type(|a: u64| hit(img, a) ==> stays_w(img, 0, img.segs@[hit_at(img, a)], a as int)),
        df: false, doitm: Doitm::Nop,
    }
}

pub proof fn lemma_state0(img: Image, sym: u64)
    requires img_ok(img),
    ensures
        loaded(img, 0, state0(img, sym)), state_ok(state0(img, sym)),
        forall|a: u64| #[trigger] state0(img, sym).mem.dom().contains(a),
{
    hide(rel_byte);
    hide(file_byte);
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    let s = state0(img, sym);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) implies {
        let g = img.segs@[k];
        &&& s.mem.dom().contains(a)
        &&& s.wr.contains(a) <==> stays_w(img, 0, g, a as int)
        &&& !stays_w(img, 0, g, a as int) ==>
            s.mem[a] == rel_byte(img.rels@, 0, a as int, file_byte(g, 0, a as int), img.rels@.len())
    } by {
        assert(hit(img, a));
        let h = hit_at(img, a);
        if h < k { assert(apart(img.segs@[h], img.segs@[k])); }
        if k < h { assert(apart(img.segs@[k], img.segs@[h])); }
        assert(h == k);
    }
    assert forall|j: int, k: int| 0 <= j < k < img.segs@.len() implies {
        let (g, h) = (#[trigger] img.segs@[j], #[trigger] img.segs@[k]);
        g.vaddr + g.memsz <= h.vaddr || h.vaddr + h.memsz <= g.vaddr
    } by {
        assert(apart(img.segs@[j], img.segs@[k]));
    }
}

/// What a routine's proof (`goes` from entry to the return state) says of `run`.
pub proof fn lemma_returned(z: Fix, s: MState, r: MState, tr: Seq<Leak>, m: nat)
    requires goes(z, s, r, tr, m), r.rip == z.ret, r.gpr[4] == wrap(z.rsp0 + 8),
    ensures run(z.ctx, z.e, s, z.ret, z.rsp0, 0, m) == (RunOut { trace: tr, calls: seq![], end: End::Returned(r) }),
{
    reveal(goes);
    let q = run(z.ctx, z.e, r, z.ret, z.rsp0, 0, 0);
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, 0 + m) == RunOut { trace: tr + q.trace, calls: q.calls, end: q.end });
    assert(tr + q.trace =~= tr);
}

/// `run` can say `Returned` for every `rsp` at entry, 2^64 - 8 included: the RET of `cpy_code`, all addresses mapped.
#[verifier::spinoff_prover]
proof fn witness_returned(e: Env, sp: u64)
    ensures exists|ctx: Ctx, s: MState, ret: u64| s.gpr[4] == sp && (#[trigger] run(ctx, e, s, ret, sp, 0, 1)).end is Returned,
{
    hide(cpy_code);
    hide(dec0);
    hide(step_instr);
    hide(run);
    hide(le_bytes);
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    let all = Set::<u64>::from_finite_type(|a: u64| true);
    let bs = cpy_code();
    let mem = Map::<u64, u8>::new(all, |a: u64| if 0x1000 <= a < 0x1000 + bs.len() { bs[a - 0x1000] } else { 0u8 });
    let s = MState { rip: 0x1040, gpr: Seq::new(16, |i: int| sp), xmm: Seq::new(16, |i: int| 0u128),
        flags: Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None }, mem, wr: Set::empty(), df: false, doitm: Doitm::Nop };
    let z = Fix { ctx: Ctx { fs: 0, code: all }, e, ret: le_bytes(mem, sp, 8) as u64, rsp0: sp, sp, at: 0x1000, bs };
    cpy_dec(0x40);
    assert(bs.len() == 136) by { reveal(cpy_code); }
    assert(code_in(z, mem, s.wr));
    f_ret(0, s, 1);
    let ev = pc1(s) + seq![Leak::Vt(seq![]), Leak::Rd(sp, 8)];
    lemma_one(z, s, 0x40, Instr::Ret, 1, after_ret(s), ev);
    lemma_returned(z, s, after_ret(s), ev, 1);
    assert(run(z.ctx, e, s, z.ret, sp, 0, 1).end is Returned);
}

/// At the top of the address space, where `rsp` returns as 0.
proof fn witness_returned_top(e: Env)
    ensures
        wrap(0xffff_ffff_ffff_fff8u64 + 8) == 0,
        exists|ctx: Ctx, s: MState, ret: u64| s.gpr[4] == 0xffff_ffff_ffff_fff8u64
            && (#[trigger] run(ctx, e, s, ret, 0xffff_ffff_ffff_fff8, 0, 1)).end is Returned,
{
    witness_returned(e, 0xffff_ffff_ffff_fff8);
}

pub fn cpy_code_x() -> (r: [u8; 136])
    ensures r@ == cpy_code(),
{
    let r: [u8; 136] = [
        0x48, 0x89, 0xf8, 0x48, 0x89, 0xf9, 0x48, 0x29, 0xf1, 0x48, 0x39, 0xd1, 0x72, 0x33, 0x48, 0x83,
        0xfa, 0x10, 0x72, 0x14, 0x0f, 0x10, 0x06, 0x0f, 0x11, 0x07, 0x48, 0x83, 0xc6, 0x10, 0x48, 0x83,
        0xc7, 0x10, 0x48, 0x83, 0xea, 0x10, 0xeb, 0xe6, 0x48, 0x85, 0xd2, 0x74, 0x13, 0x0f, 0xb6, 0x0e,
        0x88, 0x0f, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe8,
        0xc3, 0x48, 0x01, 0xd6, 0x48, 0x01, 0xd7, 0x48, 0x83, 0xfa, 0x10, 0x72, 0x14, 0x48, 0x83, 0xee,
        0x10, 0x48, 0x83, 0xef, 0x10, 0x0f, 0x10, 0x06, 0x0f, 0x11, 0x07, 0x48, 0x83, 0xea, 0x10, 0xeb,
        0xe6, 0x48, 0x85, 0xd2, 0x74, 0xda, 0x48, 0x83, 0xee, 0x01, 0x48, 0x83, 0xef, 0x01, 0x0f, 0xb6,
        0x0e, 0x88, 0x0f, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe8, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= cpy_code());
    r
}

pub fn set_code_x() -> (r: [u8; 74])
    ensures r@ == set_code(),
{
    let r: [u8; 74] = [
        0x48, 0x89, 0xf8, 0x40, 0x0f, 0xb6, 0xf6, 0x48, 0xb9, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
        0x01, 0x48, 0x0f, 0xaf, 0xf1, 0x48, 0x83, 0xfa, 0x08, 0x72, 0x0d, 0x48, 0x89, 0x37, 0x48, 0x83,
        0xc7, 0x08, 0x48, 0x83, 0xea, 0x08, 0xeb, 0xed, 0x48, 0x85, 0xd2, 0x74, 0x0d, 0x40, 0x88, 0x37,
        0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xee, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= set_code());
    r
}

pub fn cmp_code_x() -> (r: [u8; 88])
    ensures r@ == cmp_code(),
{
    let r: [u8; 88] = [
        0x31, 0xc0, 0x48, 0x83, 0xfa, 0x08, 0x72, 0x17, 0x48, 0x8b, 0x0e, 0x48, 0x33, 0x0f, 0x48, 0x09,
        0xc8, 0x48, 0x83, 0xc6, 0x08, 0x48, 0x83, 0xc7, 0x08, 0x48, 0x83, 0xea, 0x08, 0xeb, 0xe3, 0x48,
        0x85, 0xd2, 0x74, 0x1b, 0x0f, 0xb6, 0x0e, 0x44, 0x0f, 0xb6, 0x07, 0x4c, 0x31, 0xc1, 0x48, 0x09,
        0xc8, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe0, 0x48,
        0x85, 0xc0, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
    ];
    assert(r@ =~= cmp_code());
    r
}

} // verus!
