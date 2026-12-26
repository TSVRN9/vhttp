//! The check of an image's start-up code (`rt_boot`): its bytes and the file's headers, compared with what the theorem
//! needs; and a state the kernel can hand over, so that the theorem is not empty.
use crate::alloc_wit::*;
use crate::decode::*;
use crate::elf::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_img::*;
#[cfg(verus_keep_ghost)]
use crate::prim::*;
use crate::prim_ops::*;
use crate::rt_boot::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::mrip;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use crate::xops::*;
use vstd::prelude::*;

verus! {

// ---- equality of instructions ----

fn same_gpr(a: Gpr, b: Gpr) -> (r: bool)
    ensures r ==> a == b,
{
    Ops::gpr_index_x(a) == Ops::gpr_index_x(b)
}

fn same_w(a: Width, b: Width) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) { (Width::W4, Width::W4) => true, (Width::W8, Width::W8) => true, _ => false }
}

fn same_alu(a: Alu, b: Alu) -> (r: bool)
    ensures r ==> a == b,
{
    matches!((a, b), (Alu::Xor, Alu::Xor))
}

fn same_mem(a: Mem, b: Mem) -> (r: bool)
    ensures r ==> a == b,
{
    a.base.is_none() && b.base.is_none() && a.index.is_none() && b.index.is_none() && a.scale == b.scale && a.disp == b.disp && a.rip == b.rip
}

fn same_opnd(a: Opnd, b: Opnd) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) { (Opnd::Reg(x), Opnd::Reg(y)) => same_gpr(x, y), (Opnd::Imm(x), Opnd::Imm(y)) => x == y, _ => false }
}

/// For the forms of `_start`; false on the others.
fn same_instr(a: Instr, b: Instr) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (Instr::Lea { w, dst, m }, Instr::Lea { w: w2, dst: d2, m: m2 }) => same_w(w, w2) && same_gpr(dst, d2) && same_mem(m, m2),
        (Instr::Mov { w, dst, src }, Instr::Mov { w: w2, dst: d2, src: s2 }) => same_w(w, w2) && same_opnd(dst, d2) && same_opnd(src, s2),
        (Instr::Alu { op, w, dst, src }, Instr::Alu { op: o2, w: w2, dst: d2, src: s2 }) =>
            same_alu(op, o2) && same_w(w, w2) && same_opnd(dst, d2) && same_opnd(src, s2),
        (Instr::Call { t: Target::Direct(x) }, Instr::Call { t: Target::Direct(y) }) => x == y,
        (Instr::Rddoitm { dst }, Instr::Rddoitm { dst: d2 }) => same_gpr(dst, d2),
        (Instr::Setdoitm, Instr::Setdoitm) => true,
        (Instr::Ud2, Instr::Ud2) => true,
        _ => false,
    }
}

// ---- the bytes ----

proof fn lemma_at(x: u64, y: u64, l: u64)
    requires l < 16, (l + x) % 0x1_0000_0000_0000_0000 == (l + y) % 0x1_0000_0000_0000_0000,
    ensures x == y,
{
}

#[verifier::spinoff_prover]
proof fn lemma_inj(i: Instr, j: Instr, l: u64)
    requires l < 16, abs_target(i, l) == abs_target(j, l),
    ensures i == j,
{
    match (i, j) {
        (Instr::Call { t: Target::Direct(x) }, Instr::Call { t: Target::Direct(y) }) => lemma_at(x, y, l),
        (Instr::Jmp { t: Target::Direct(x) }, Instr::Jmp { t: Target::Direct(y) }) => lemma_at(x, y, l),
        (Instr::Jcc { c, t: x }, Instr::Jcc { c: d, t: y }) => lemma_at(x, y, l),
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_undo(bs: Seq<u8>, i0: Instr, l: nat)
    requires dec(bs, 0) == Some((abs_target(i0, l as u64), l)),
    ensures dec0(bs) == Some((i0, l)),
{
    hide(prefixes);
    hide(dec_fam);
    hide(fam);
    hide(abs_target);
    lemma_inj(dec0(bs)->Some_0.0, i0, l as u64);
}

fn lea_x(t: &Boot, o: u64, r: Gpr, a: u64) -> (i: Instr)
    requires small(*t), a < 0x4000_0000_0000, o < 0x100,
    ensures i == (Instr::Lea { w: Width::W8, dst: r, m: mrip(off_to(*t, o as int, 7, a) as i64) }),
{
    Instr::Lea { w: Width::W8, dst: r, m: Mem { base: None, index: None, scale: 1, disp: a as i64 - (t.start + o + 7) as i64, rip: true } }
}

/// As `decode` at address 0 gives it.
fn call_x(t: &Boot, o: u64, a: u64) -> (i: Instr)
    requires small(*t), a < 0x4000_0000_0000, o < 0x100,
    ensures i == abs_target(Instr::Call { t: Target::Direct(wrap(off_to(*t, o as int, 5, a))) }, 5),
{
    Instr::Call { t: Target::Direct(a.wrapping_sub(t.start + o)) }
}

/// `start_i`, a CALL's or Jcc's target as `decode` at address 0 gives it.
#[verifier::spinoff_prover]
fn start_x(t: &Boot, o: u64) -> (r: (Instr, usize))
    requires small(*t), o < 0x1b,
    ensures r.1 < 16, r.1 == start_i(*t, o as int).1, r.0 == abs_target(start_i(*t, o as int).0, r.1 as u64),
{
    if o == 0x0 { (lea_x(t, 0x0, Gpr::Rdi, t.recs), 7) }
    else if o == 0x7 { (Instr::Setdoitm, 4) }
    else if o == 0xb { (Instr::Alu { op: Alu::Xor, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rax) }, 2) }
    else if o == 0xd { (Instr::Rddoitm { dst: Gpr::Rax }, 5) }
    else if o == 0x12 { (Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rsi), src: Opnd::Reg(Gpr::Rax) }, 3) }
    else if o == 0x15 { (call_x(t, 0x15, t.main), 5) }
    else if o == 0x1a { (Instr::Ud2, 2) }
    else { (Instr::Ud2, 0) }
}

#[verifier::spinoff_prover]
fn row(t: &Boot, bs: &[u8], o: usize) -> (r: bool)
    requires bs@.len() == START_LEN(), o < 0x1b, small(*t),
    ensures r ==> start_i(*t, o as int).1 != 0 ==> dec0(at15(bs@, o as int)) == Some(start_i(*t, o as int)),
{
    hide(dec);
    hide(abs_target);
    hide(dec0);
    hide(start_i);
    hide(small);
    let (want, l) = start_x(t, o as u64);
    if l == 0 {
        return true;
    }
    match decode(vstd::slice::slice_subrange(bs, o, o + 15), 0) {
        Some((i, n)) => {
            let ok = n == l && same_instr(i, want);
            proof { if ok { lemma_undo(at15(bs@, o as int), start_i(*t, o as int).0, l as nat); } }
            ok
        },
        None => false,
    }
}

fn rows(t: &Boot, bs: &[u8]) -> (r: bool)
    requires bs@.len() == START_LEN(), small(*t),
    ensures r ==> start_code(*t, bs@),
{
    hide(start_i);
    hide(dec0);
    hide(small);
    let mut o: usize = 0;
    while o < 0x1b
        invariant
            o <= 0x1b, bs@.len() == START_LEN(), small(*t),
            forall|i: int| 0 <= i < o && (#[trigger] start_i(*t, i)).1 != 0 ==> dec0(at15(bs@, i)) == Some(start_i(*t, i)),
        decreases 0x1b - o,
    {
        if !row(t, bs, o) {
            return false;
        }
        o += 1;
    }
    true
}

/// The `START_LEN` bytes at `start` of an executable segment.
fn start_bytes(img: &Image, start: u64) -> (r: Option<Vec<u8>>)
    ensures r matches Some(v) ==> v@.len() == START_LEN(),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.x && g.vaddr <= start && start - g.vaddr <= g.data.len() as u64 && g.data.len() - (start - g.vaddr) as usize >= 0x29 {
            let o = (start - g.vaddr) as usize;
            return Some(vstd::slice::slice_to_vec(vstd::slice::slice_subrange(g.data.as_slice(), o, o + 0x29)));
        }
        k += 1;
    }
    None
}

// ---- the records ----

fn recs_x(img: &Image, a: u64) -> (r: bool)
    ensures r ==> exists|k: int| 0 <= k < img.segs@.len() && #[trigger] recs_in(img.segs@[k], a),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        let n = g.data.len() as u64;
        if g.w && a % 8 == 0 && g.vaddr <= a && n <= a - g.vaddr && a - g.vaddr <= g.memsz && 4096 <= g.memsz - (a - g.vaddr) {
            assert(recs_in(img.segs@[k as int], a));
            return true;
        }
        k += 1;
    }
    false
}

// ---- the pages ----

fn floor_x(a: u64) -> (r: u64)
    ensures r == floor(a as int), r <= a,
{
    a / 4096 * 4096
}

/// The end of the last page of `g`.
fn end_x(g: &Seg) -> (r: u64)
    requires g.vaddr + g.memsz <= top_hp(),
    ensures r == ceil(g.vaddr + g.memsz), r <= top_hp() + PAGE,
{
    floor_x(g.vaddr + g.memsz + 4095)
}

fn pages_ok_x(img: &Image) -> (r: bool)
    requires low(*img),
    ensures r ==> pages_ok(*img),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant
            low(*img), k <= img.segs@.len(),
            forall|i: int, j: int| 0 <= i < j < k ==> page_apart(#[trigger] img.segs@[i], #[trigger] img.segs@[j]),
        decreases img.segs@.len() - k,
    {
        let h = &img.segs[k];
        assert(img.segs@[k as int].vaddr + img.segs@[k as int].memsz <= top_hp());
        let mut j: usize = 0;
        while j < k
            invariant
                low(*img), j <= k < img.segs@.len(), *h == img.segs@[k as int], h.vaddr + h.memsz <= top_hp(),
                forall|i: int| 0 <= i < j ==> page_apart(#[trigger] img.segs@[i], *h),
            decreases k - j,
        {
            let g = &img.segs[j];
            assert(img.segs@[j as int].vaddr + img.segs@[j as int].memsz <= top_hp());
            if g.w != h.w && end_x(g) > floor_x(h.vaddr) && end_x(h) > floor_x(g.vaddr) {
                return false;
            }
            j += 1;
        }
        k += 1;
    }
    true
}

// ---- a state the kernel can hand over ----

/// On a page of a writable segment.
pub open spec fn page_w(img: Image, a: u64) -> bool { exists|k: int| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], 0, a as int) && img.segs@[k].w }

pub open spec fn wit_rsp() -> u64 { 0x8000_0000_0000 }

/// 16 MiB of stack.
pub open spec fn STK_WIT() -> int { 0x100_0000 }

pub open spec fn in_slot(a: u64) -> bool { wit_rsp() - STK_WIT() <= a < wit_rsp() }

/// `a` is stack: mapped, writable and off the image.
pub open spec fn stack_at(img: Image, s: MState, a: u64) -> bool {
    s.mem.dom().contains(a) && s.wr.contains(a) && forall|k: int| 0 <= k < img.segs@.len() ==> !on_pages(#[trigger] img.segs@[k], 0, a as int)
}

/// The kernel can start the executable at `start` in the state `s`, with 16 MiB of stack, all above the image.
pub open spec fn start_at(img: Image, start: u64, s: MState) -> bool {
    &&& handed(img, 0, s) && s.rip == start && s.gpr[4] == wit_rsp()
    &&& forall|a: u64| in_slot(a) ==> #[trigger] stack_at(img, s, a)
    &&& forall|k: int| 0 <= k < img.segs@.len() ==> (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz <= wit_rsp() - STK_WIT()
}

pub open spec fn start_sat(img: Image, start: u64) -> bool { exists|s: MState| #[trigger] start_at(img, start, s) }

/// The image at 0 as in the file, every address mapped, the stack at 2^47.
pub open spec fn state1(img: Image, start: u64) -> MState {
    let all = Set::<u64>::from_finite_type(|a: u64| true);
    MState {
        rip: start, gpr: Seq::new(16, |i: int| if i == 4 { wit_rsp() } else { 0u64 }),
        mem: Map::<u64, u8>::new(all, |a: u64| if hit(img, a) { file_byte(img.segs@[hit_at(img, a)], 0, a as int) } else { 0u8 }),
        wr: Set::<u64>::from_finite_type(|a: u64| page_w(img, a) || in_slot(a)),
        ..state0(img, start)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_handed_sat(img: Image, start: u64)
    requires img_ok(img), low(img), pages_ok(img),
    ensures start_at(img, start, state1(img, start)),
{
    hide(file_byte);
    hide(floor);
    hide(ceil);
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    let s = state1(img, start);
    assert(state_ok(s)) by { lemma_state0(img, start); }
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) implies
        s.mem.dom().contains(a) && s.mem[a] == file_byte(img.segs@[k], 0, a as int) by {
        assert(hit(img, a));
        let h = hit_at(img, a);
        if h < k { assert(apart(img.segs@[h], img.segs@[k])); }
        if k < h { assert(apart(img.segs@[k], img.segs@[h])); }
        assert(h == k);
    }
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], 0, a as int) implies !in_slot(a) by {
        assert(img.segs@[k].vaddr + img.segs@[k].memsz <= top_hp());
        assert(a < top_hp() + PAGE) by { reveal(ceil); reveal(floor); }
    }
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], 0, a as int) && s.mem.dom().contains(a) implies
        (s.wr.contains(a) <==> img.segs@[k].w) by {
        assert(!in_slot(a));
        if img.segs@[k].w {
            assert(page_w(img, a));
        } else if page_w(img, a) {
            let h = choose|h: int| 0 <= h < img.segs@.len() && #[trigger] on_pages(img.segs@[h], 0, a as int) && img.segs@[h].w;
            if h < k { assert(page_apart(img.segs@[h], img.segs@[k])); }
            if k < h { assert(page_apart(img.segs@[k], img.segs@[h])); }
        }
    }
    assert forall|a: u64| in_slot(a) implies #[trigger] stack_at(img, s, a) by {}
    assert forall|a: u64| s.gpr[4] - 8 <= a < s.gpr[4] implies s.mem.dom().contains(a) && #[trigger] s.wr.contains(a)
        && forall|k: int| 0 <= k < img.segs@.len() ==> !on_pages(#[trigger] img.segs@[k], 0, a as int) by {
        assert(in_slot(a));
    }
    assert forall|k: int| 0 <= k < img.segs@.len() implies 0 + (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz + 2 * PAGE <= two64() by {}
}

// ---- the check ----

proof fn lemma_boot_ok(img: Image, t: Boot)
    requires img_ok(img), low(img), pages_ok(img), boot_img(img, t),
    ensures boot_ok(img, t), start_sat(img, t.start),
{
    hide(state1);
    hide(img_ok);
    hide(low);
    hide(pages_ok);
    hide(boot_img);
    hide(boot_run);
    hide(handed);
    assert forall|base: u64, fs: u64, e: Env, s: MState| #[trigger] handed(img, base, s) && s.rip == base + t.start implies
        #[trigger] boot_run(img, t, base, fs, e, s) by {
        lemma_boot(img, t, base, fs, e, s);
    }
    lemma_handed_sat(img, t.start);
    let s1 = state1(img, t.start);
    assert(start_at(img, t.start, s1));
    assert(handed(img, 0, s1) && s1.rip == 0 + t.start);
}

/// `img`'s start-up code does what `boot_ok` says.
pub fn check_boot(img: &Image, t: &Boot) -> (r: bool)
    ensures r ==> boot_ok(*img, *t) && start_sat(*img, t.start) && boot_img(*img, *t),
{
    hide(start_sat);
    hide(img_ok);
    hide(low);
    hide(holds);
    hide(boot_ok);
    hide(pages_ok);
    hide(start_code);
    hide(boot_img);
    if t.start >= 0x4000_0000_0000 || t.main >= 0x4000_0000_0000 || t.recs >= 0x4000_0000_0000 {
        return false;
    }
    let bs = match start_bytes(img, t.start) { Some(b) => b, None => return false };
    let ok = img_ok_x(img) && low_x(img) && img.rels.len() == 0 && img.relro_hi <= img.relro_lo && pages_ok_x(img) && recs_x(img, t.recs)
        && holds_x(img, t.start, bs.as_slice()) && rows(t, bs.as_slice());
    proof {
        if ok {
            assert(boot_img(*img, *t)) by { reveal(boot_img); }
            lemma_boot_ok(*img, *t);
        }
    }
    ok
}

} // verus!
