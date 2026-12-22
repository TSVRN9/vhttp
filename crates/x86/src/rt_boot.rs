//! **Start-up** (docs/x86/runtime.md §4, design D8): `_start`, proved on its bytes in the image, takes the state the kernel
//! hands over (`handed`) to the entry of `rt_start` with the image `elf::loaded`: relocated, and read-only where RELRO says.
//! It also asks for the constant-time mode and passes on what it reads back (design D9). If mprotect(2) fails, the run
//! ends in a UD2. `rt_boot_x::check_boot` compares the bytes, the relocation table and RELRO with the ELF file's own headers, so
//! neither the assembler's nor the linker's output is trusted.
#[cfg(verus_keep_ghost)]
use crate::abi::off_image;
#[cfg(verus_keep_ghost)]
use crate::alloc_wit::low;
use crate::elf::*;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_img::*;
use crate::mem_run::*;
use crate::mem_tr::*;
use crate::rt_boot_mem::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
#[cfg(verus_keep_ghost)]
use crate::rt_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::*;
use crate::state::*;
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use vstd::prelude::*;

verus! {

/// Addresses in the file: `_start`, `rt_start`, `rt_reloc`, and the operands of `_start`'s LEAs, the ends of the relocation
/// table and of the region to protect. They come from the symbol table and are not trusted.
pub struct Boot { pub start: u64, pub main: u64, pub reloc: u64, pub rlo: u64, pub rhi: u64, pub plo: u64, pub phi: u64 }

// ---- the code ----

/// The displacement from the end of the instruction at `o`, `l` bytes long, to `target`.
pub open spec fn off_to(t: Boot, o: int, l: int, target: u64) -> int { target - (t.start + o + l) }

/// The instruction at offset `o` of `_start`, targets relative, and its length.
pub open spec fn start_i(t: Boot, o: int) -> (Instr, nat) {
    let lea = |r: Gpr, a: u64| (Instr::Lea { w: Width::W8, dst: r, m: mrip(off_to(t, o, 7, a) as i64) }, 7nat);
    let call = |a: u64| (Instr::Call { t: Target::Direct(wrap(off_to(t, o, 5, a))) }, 5nat);
    let mov = |r: Gpr, q: Gpr| (Instr::Mov { w: Width::W8, dst: rg(r), src: rg(q) }, 3nat);
    if o == 0x0 { mov(Gpr::Rbx, Gpr::Rsp) }
    else if o == 0x3 { lea(Gpr::Rdi, 0) }
    else if o == 0xa { lea(Gpr::Rsi, t.rlo) }
    else if o == 0x11 { lea(Gpr::Rdx, t.rhi) }
    else if o == 0x18 { call(t.reloc) }
    else if o == 0x1d { lea(Gpr::Rdi, t.plo) }
    else if o == 0x24 { lea(Gpr::Rsi, t.phi) }
    else if o == 0x2b { mov(Gpr::Rax, Gpr::Rdi) }
    else if o == 0x2e { (alu(Alu::And, rg(Gpr::Rax), Opnd::Imm(0xfff)), 6) }
    else if o == 0x34 { (alu(Alu::Sub, rg(Gpr::Rdi), rg(Gpr::Rax)), 3) }
    else if o == 0x37 { (alu(Alu::Sub, rg(Gpr::Rsi), rg(Gpr::Rdi)), 3) }
    else if o == 0x3a { (Instr::Mov { w: Width::W4, dst: rg(Gpr::Rdx), src: Opnd::Imm(1) }, 5) }
    else if o == 0x3f { (Instr::Mov { w: Width::W4, dst: rg(Gpr::Rax), src: Opnd::Imm(10) }, 5) }
    else if o == 0x44 { (Instr::Syscall, 2) }
    else if o == 0x46 { (alu(Alu::Test, rg(Gpr::Rax), rg(Gpr::Rax)), 3) }
    else if o == 0x49 { (Instr::Jcc { c: Cond::Ne, t: 0x18 }, 2) }
    else if o == 0x4b { (Instr::Setdoitm, 4) }
    else if o == 0x4f { (Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, 2) }
    else if o == 0x51 { (Instr::Rddoitm { dst: Gpr::Rax }, 5) }
    else if o == 0x56 { mov(Gpr::Rdi, Gpr::Rbx) }
    else if o == 0x59 { mov(Gpr::Rsi, Gpr::Rax) }
    else if o == 0x5c { call(t.main) }
    else if o == 0x63 { (Instr::Ud2, 2) }
    else { (Instr::Ud2, 0) }
}

pub open spec fn START_LEN() -> int { 0x72 }

/// `bs` decodes to that.
pub open spec fn start_code(t: Boot, bs: Seq<u8>) -> bool {
    &&& bs.len() == START_LEN()
    &&& forall|o: int| 0 <= o < 0x64 && (#[trigger] start_i(t, o)).1 != 0 ==> dec0(at15(bs, o)) == Some(start_i(t, o))
}

/// The pages `_start` protects.
pub open spec fn prot_lo(t: Boot) -> int { floor(t.plo as int) }

pub open spec fn prot_hi(t: Boot) -> int { prot_lo(t) + page_up((t.phi - prot_lo(t)) as u64) }

/// They lie on the pages of one writable segment, hold RELRO, and hold no byte of a writable segment outside RELRO.
pub open spec fn relro_ok(img: Image, t: Boot) -> bool {
    &&& t.plo < t.phi
    &&& prot_lo(t) <= img.relro_lo && img.relro_hi <= prot_hi(t)
    &&& exists|k: int| 0 <= k < img.segs@.len() && #[trigger] on_seg(img.segs@[k], t)
    &&& forall|k: int| 0 <= k < img.segs@.len() && (#[trigger] img.segs@[k]).w ==> clear(img.segs@[k], prot_lo(t), img.relro_lo as int)
        && clear(img.segs@[k], img.relro_hi as int, prot_hi(t))
}

pub open spec fn on_seg(g: Seg, t: Boot) -> bool { g.w && floor(g.vaddr as int) <= prot_lo(t) && prot_hi(t) <= ceil(g.vaddr + g.memsz) }

/// No byte of `g` is in `[lo, hi)`.
pub open spec fn clear(g: Seg, lo: int, hi: int) -> bool { hi <= lo || g.memsz == 0 || g.vaddr + g.memsz <= lo || hi <= g.vaddr }

/// No page belongs to a writable and to another segment, so that the kernel can give each its permissions.
pub open spec fn pages_ok(img: Image) -> bool {
    forall|j: int, k: int| 0 <= j < k < img.segs@.len() ==> page_apart(#[trigger] img.segs@[j], #[trigger] img.segs@[k])
}

pub open spec fn page_apart(g: Seg, h: Seg) -> bool {
    g.w == h.w || ceil(g.vaddr + g.memsz) <= floor(h.vaddr as int) || ceil(h.vaddr + h.memsz) <= floor(g.vaddr as int)
}

pub open spec fn small(t: Boot) -> bool {
    let m = 0x4000_0000_0000u64;
    t.start < m && t.main < m && t.reloc < m && t.rlo < m && t.rhi < m && t.plo < m && t.phi < m
}

/// What `rt_boot_x::check_boot` finds.
pub open spec fn boot_img(img: Image, t: Boot) -> bool {
    &&& boots(img, t.rlo, t.rhi) && relro_ok(img, t) && small(t) && pages_ok(img) && low(img)
    &&& holds(img, t.reloc, reloc_code())
    &&& exists|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs)
}

// ---- what it gives ----

/// The run's end for the caller: `rt_start` returns to the UD2 after its CALL, with the stack as the kernel left it.
pub open spec fn boot_ret(t: Boot, base: u64) -> u64 { (base + t.start + 0x61) as u64 }

/// `s2`, at the entry of `rt_start(stack, mode)`, from the kernel's `s`: beside `loaded`, the writable segments too hold
/// the file's bytes relocated, and all memory outside the image and the one stack slot is as the kernel left it (`mid`).
pub open spec fn booted(img: Image, t: Boot, base: u64, s: MState, s2: MState) -> bool {
    &&& loaded(img, base, s2)
    &&& s2.rip == base + t.main && state_ok(s2) && !s2.df
    &&& s2.gpr[4] == s.gpr[4] - 8 && le_bytes(s2.mem, s2.gpr[4], 8) == boot_ret(t, base)
    &&& s2.gpr[7] == s.gpr[4]
    &&& s2.gpr[6] == (if s2.doitm is On { 1u64 } else { 0 })
    &&& mid(img, base, s, s2, img.rels@.len())
    &&& forall|a: u64| (forall|k: int| 0 <= k < img.segs@.len() ==> !on_pages(#[trigger] img.segs@[k], base, a as int)) ==>
        #[trigger] s2.wr.contains(a) == s.wr.contains(a)
}

/// The end of the run that `boot_run` speaks of.
pub open spec fn boot_fix(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState) -> Fix {
    Fix { ctx: Ctx { fs, code: code_of(img, base) }, e, ret: boot_ret(t, base), rsp0: (s.gpr[4] - 8) as u64, sp: s.gpr[4], at: 0, bs: seq![] }
}

/// `c` is the state at `_start`'s mprotect, `s2` that at the entry of `rt_start`, `m` steps after `s`.
pub open spec fn boot_ends(img: Image, t: Boot, base: u64, z: Fix, s: MState, c: MState, s2: MState, tr: Seq<Leak>, m: nat) -> bool {
    let a = (z.e.ans)(0, c);
    &&& c.gpr[0] == SYS_MPROTECT
    &&& is_err(a.gpr[0]) ==> forall|n: nat| n >= m ==> (#[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, 0, n)).end is Faulted
    &&& !is_err(a.gpr[0]) ==> leads(z, s, 0, s2, tr, seq![(c, a)], m) && booted(img, t, base, s, s2)
}

/// From `s`, entered at `_start`, the run makes one system call, mprotect. If that fails the run faults; else it comes to a
/// `booted` state, and goes on from there as a run entered at `rt_start` does.
pub open spec fn boot_run(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState) -> bool {
    exists|c: MState, s2: MState, tr: Seq<Leak>, m: nat| #[trigger] boot_ends(img, t, base, boot_fix(img, t, base, fs, e, s), s, c, s2, tr, m)
}

/// **Start-up**: `boot_run` from every state the kernel can hand over, and there is such a state.
pub open spec fn boot_ok(img: Image, t: Boot) -> bool {
    &&& forall|base: u64, fs: u64, e: Env, s: MState| #[trigger] handed(img, base, s) && env_ok(e) && s.rip == base + t.start ==>
        #[trigger] boot_run(img, t, base, fs, e, s)
    &&& exists|base: u64, s: MState| #[trigger] handed(img, base, s) && s.rip == base + t.start
}

// ---- the proof ----

/// A LEA of `target` gives `base + target`.
proof fn lemma_lea_at(t: Boot, base: u64, o: int, target: u64)
    requires small(t), target < 0x4000_0000_0000, 0 <= o < 0x100, base + t.start + 0x100 <= u64::MAX, base + target <= u64::MAX,
    ensures wrap((base + t.start) as u64 + o + 7 + (off_to(t, o, 7, target) as i64)) == base + target,
{
}

/// `_start` as run: its first 0x6b bytes, which end 15 after the last instruction before the return address.
pub open spec fn head_of(bs: Seq<u8>) -> Seq<u8> { bs.subrange(0, 0x6b) }

proof fn lemma_dec_head(t: Boot, bs: Seq<u8>, o: int)
    requires start_code(t, bs), 0 <= o <= 0x5c, start_i(t, o).1 != 0,
    ensures dec0(at15(head_of(bs), o)) == Some(start_i(t, o)),
{
    assert(at15(head_of(bs), o) =~= at15(bs, o));
}

/// Up to the CALL of `rt_reloc`.
#[verifier::spinoff_prover]
proof fn boot1(z: Fix, t: Boot, bs: Seq<u8>, base: u64, s: MState) -> (r: (Tr, MState))
    requires
        inside(z, s), s.rip == z.at, z.at == base + t.start, z.bs == head_of(bs), start_code(t, bs), small(t), base <= 0xffff_0000_0000_0000,
        s.gpr[4] >= 8, writable(s, (s.gpr[4] - 8) as u64, 8),
    ensures
        goes(z, s, r.1, r.0.tr, r.0.m),
        r.1.rip == base + t.reloc, r.1.mem == put_bytes(s.mem, (s.gpr[4] - 8) as u64, 8, (z.at + 0x1d) as nat), r.1.wr == s.wr, state_ok(r.1),
        r.1.df == s.df, r.1.doitm == s.doitm,
        r.1.gpr[4] == s.gpr[4] - 8, r.1.gpr[3] == s.gpr[4], r.1.gpr[7] == base, r.1.gpr[6] == base + t.rlo, r.1.gpr[2] == base + t.rhi,
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    hide(writable);
    hide(put_bytes);
    assert(z.bs.len() == 0x6b) by { reveal(start_code); }
    assert(pc(z, 0) == z.at);
    lemma_dec_head(t, bs, 0x0);
    lemma_dec_head(t, bs, 0x3);
    lemma_dec_head(t, bs, 0xa);
    lemma_dec_head(t, bs, 0x11);
    lemma_dec_head(t, bs, 0x18);
    let t0 = x_start(z, s);
    let t1 = x_mov(t0, 0x0, Gpr::Rbx, rg(Gpr::Rsp), 3);
    lemma_lea_at(t, base, 0x3, 0);
    let t2 = x_lea(t1, 0x3, Gpr::Rdi, off_to(t, 0x3, 7, 0) as i64, 7);
    lemma_lea_at(t, base, 0xa, t.rlo);
    let t3 = x_lea(t2, 0xa, Gpr::Rsi, off_to(t, 0xa, 7, t.rlo) as i64, 7);
    lemma_lea_at(t, base, 0x11, t.rhi);
    let t4 = x_lea(t3, 0x11, Gpr::Rdx, off_to(t, 0x11, 7, t.rhi) as i64, 7);
    let rel = wrap(off_to(t, 0x18, 5, t.reloc));
    assert(writable(t4.s, wrap(t4.s.gpr[4] - 8), 8)) by { reveal(writable); }
    x_call(t4, 0x18, rel, 5);
    assert(wrap(z.at + 0x18 + 5 + rel) == base + t.reloc);
    let u = after_call(t4.s, pc(z, 0x1d), wrap(z.at + 0x18 + 5 + rel));
    let tr = t4.tr + seq![p(z.at, 0x18), vt0(), Leak::Wr(wrap(t4.s.gpr[4] - 8), 8)];
    (Tr { tr, m: t4.m + 1, ..t4 }, u)
}

/// From the return of `rt_reloc` to the SYSCALL.
#[verifier::spinoff_prover]
proof fn boot2(z: Fix, t: Boot, bs: Seq<u8>, base: u64, s: MState) -> (r: Tr)
    requires
        inside(z, s), s.rip == pc(z, 0x1d), z.at == base + t.start, z.bs == head_of(bs), start_code(t, bs), small(t), base <= 0xffff_0000_0000_0000,
        base % PAGE == 0, t.plo < t.phi,
    ensures
        ok(r), r.z == z, r.s0 == s, r.s.rip == pc(z, 0x44), r.s.mem == s.mem, r.s.wr == s.wr, r.s.df == s.df, r.s.doitm == s.doitm,
        r.s.gpr[3] == s.gpr[3], r.s.gpr[0] == SYS_MPROTECT, r.s.gpr[7] == base + prot_lo(t), r.s.gpr[6] == t.phi - prot_lo(t), r.s.gpr[2] == 1,
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    assert(z.bs.len() == 0x6b) by { reveal(start_code); }
    lemma_dec_head(t, bs, 0x1d);
    lemma_dec_head(t, bs, 0x24);
    lemma_dec_head(t, bs, 0x2b);
    lemma_dec_head(t, bs, 0x2e);
    lemma_dec_head(t, bs, 0x34);
    lemma_dec_head(t, bs, 0x37);
    lemma_dec_head(t, bs, 0x3a);
    lemma_dec_head(t, bs, 0x3f);
    let t0 = x_start(z, s);
    lemma_lea_at(t, base, 0x1d, t.plo);
    let t1 = x_lea(t0, 0x1d, Gpr::Rdi, off_to(t, 0x1d, 7, t.plo) as i64, 7);
    lemma_lea_at(t, base, 0x24, t.phi);
    let t2 = x_lea(t1, 0x24, Gpr::Rsi, off_to(t, 0x24, 7, t.phi) as i64, 7);
    let t3 = x_mov(t2, 0x2b, Gpr::Rax, rg(Gpr::Rdi), 3);
    let t4 = x_alu(t3, 0x2e, Alu::And, Gpr::Rax, Opnd::Imm(0xfff), 6);
    let x = (base + t.plo) as u64;
    assert(x & 0xfff == x % 4096) by (bit_vector);
    assert(x % 4096 == t.plo as int % 4096);
    assert(t.plo - t.plo as int % 4096 == prot_lo(t));
    let t5 = x_alu(t4, 0x34, Alu::Sub, Gpr::Rdi, rg(Gpr::Rax), 3);
    let t6 = x_alu(t5, 0x37, Alu::Sub, Gpr::Rsi, rg(Gpr::Rdi), 3);
    let t7 = x_movi(t6, 0x3a, Gpr::Rdx, 1, 5);
    let t8 = x_movi(t7, 0x3f, Gpr::Rax, 10, 5);
    assert(inside(z, t8.s)) by { reveal(ok); }
    t8
}

/// After a successful mprotect, to the CALL of `rt_start`.
#[verifier::spinoff_prover]
proof fn boot3(z: Fix, t: Boot, bs: Seq<u8>, base: u64, s: MState) -> (r: (Tr, MState))
    requires
        inside(z, s), s.rip == pc(z, 0x46), z.at == base + t.start, z.bs == head_of(bs), start_code(t, bs), small(t), base <= 0xffff_0000_0000_0000,
        s.gpr[0] == 0, s.gpr[4] >= 8, writable(s, (s.gpr[4] - 8) as u64, 8),
    ensures
        goes(z, s, r.1, r.0.tr, r.0.m),
        r.1.rip == base + t.main, r.1.mem == put_bytes(s.mem, (s.gpr[4] - 8) as u64, 8, boot_ret(t, base) as nat), r.1.wr == s.wr, state_ok(r.1),
        r.1.df == s.df, r.1.gpr[4] == s.gpr[4] - 8, r.1.gpr[7] == s.gpr[3], r.1.gpr[6] == (if r.1.doitm is On { 1u64 } else { 0 }),
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    hide(writable);
    hide(put_bytes);
    assert(z.bs.len() == 0x6b) by { reveal(start_code); }
    lemma_dec_head(t, bs, 0x46);
    lemma_dec_head(t, bs, 0x49);
    lemma_dec_head(t, bs, 0x4b);
    lemma_dec_head(t, bs, 0x4f);
    lemma_dec_head(t, bs, 0x51);
    lemma_dec_head(t, bs, 0x56);
    lemma_dec_head(t, bs, 0x59);
    lemma_dec_head(t, bs, 0x5c);
    let t0 = x_start(z, s);
    let t1 = x_branch(t0, 0x46, Alu::Test, Gpr::Rax, rg(Gpr::Rax), 3, Cond::Ne, 0x18, 2, false, 0x4b);
    let t2 = x_setdoitm(t1, 0x4b, 4);
    let t3 = x_zero(t2, 0x4f, 2);
    let t4 = x_rddoitm(t3, 0x51, Gpr::Rax, 5);
    let t5 = x_mov(t4, 0x56, Gpr::Rdi, rg(Gpr::Rbx), 3);
    let t6 = x_mov(t5, 0x59, Gpr::Rsi, rg(Gpr::Rax), 3);
    let rel = wrap(off_to(t, 0x5c, 5, t.main));
    assert(writable(t6.s, wrap(t6.s.gpr[4] - 8), 8)) by { reveal(writable); }
    x_call(t6, 0x5c, rel, 5);
    assert(wrap(z.at + 0x5c + 5 + rel) == base + t.main);
    let u = after_call(t6.s, pc(z, 0x61), wrap(z.at + 0x5c + 5 + rel));
    let tr = t6.tr + seq![p(z.at, 0x5c), vt0(), Leak::Wr(wrap(t6.s.gpr[4] - 8), 8)];
    (Tr { tr, m: t6.m + 1, ..t6 }, u)
}

/// `mid` looks at memory only.
proof fn lemma_mid_mem(img: Image, base: u64, s: MState, t: MState, u: MState, n: nat)
    requires mid(img, base, s, t, n), u.mem == t.mem,
    ensures mid(img, base, s, u, n),
{
}

/// The stack slot below `rsp`: off the image, writable, and a store to it keeps `mid`.
#[verifier::spinoff_prover]
proof fn lemma_slot(img: Image, base: u64, s: MState, t: MState, u: MState, n: nat, v: u64)
    requires
        handed(img, base, s), mid(img, base, s, t, n), forall|a: u64| s.gpr[4] - 8 <= a < s.gpr[4] ==> #[trigger] t.wr.contains(a),
        u.mem == put_bytes(t.mem, (s.gpr[4] - 8) as u64, 8, v as nat),
    ensures
        mid(img, base, s, u, n), writable(t, (s.gpr[4] - 8) as u64, 8), mapped(u, (s.gpr[4] - 8) as u64, 8),
        le_bytes(u.mem, (s.gpr[4] - 8) as u64, 8) == v,
{
    hide(rel_byte);
    hide(file_byte);
    let p = (s.gpr[4] - 8) as u64;
    assert forall|k: int| 0 <= k < 8 implies t.mem.dom().contains(#[trigger] wrap(p + k)) && t.wr.contains(wrap(p + k)) by {
        assert(wrap(p + k) == p + k);
        assert(s.wr.contains((p + k) as u64));
    }
    lemma_put_frame(t.mem, p, 8, v as nat);
    vstd::arithmetic::power2::lemma2_to64();
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000);
    crate::alloc_heap::lemma_put_get(t.mem, p, 8, v as nat);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) implies u.mem[a] == t.mem[a] by {
        if p <= a < p + 8 {
            assert(s.wr.contains(a));
            lemma_pages(img.segs@[k], base, a as int);
        }
    }
}

/// `mid` before any relocation.
proof fn lemma_mid0(img: Image, base: u64, s: MState)
    requires handed(img, base, s),
    ensures mid(img, base, s, s, 0),
{
}

/// The call that `_start` makes has a row, and leaves the image `loaded` when it succeeds.
#[verifier::spinoff_prover]
proof fn lemma_protect(img: Image, t: Boot, base: u64, s: MState, c: MState)
    requires
        handed(img, base, s), relro_ok(img, t), small(t), mid(img, base, s, c, img.rels@.len()), c.wr == s.wr, state_ok(c),
        c.gpr[0] == SYS_MPROTECT, c.gpr[7] == base + prot_lo(t), c.gpr[6] == t.phi - prot_lo(t), c.gpr[2] == 1,
    ensures
        sys_pre(c), page_up(c.gpr[6]) == prot_hi(t) - prot_lo(t), base + prot_hi(t) <= two64(),
        forall|a: u64| #[trigger] in_range(c.gpr[7], page_up(c.gpr[6]), a) ==>
            exists|k: int| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], base, a as int),
{
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] on_seg(img.segs@[k], t);
    let g = img.segs@[k];
    assert(base + g.vaddr + g.memsz + 2 * PAGE <= two64());
    assert(prot_lo(t) <= t.plo);
    assert(c.gpr[7] % PAGE == 0);
    assert(ceil(g.vaddr + g.memsz) <= g.vaddr + g.memsz + PAGE);
    assert forall|a: u64| #[trigger] in_range(c.gpr[7], page_up(c.gpr[6]), a) implies on_pages(g, base, a as int) by {}
    assert forall|a: u64| #[trigger] in_range(arg(c, 0), page_up(arg(c, 1)), a) && c.mem.dom().contains(a) implies c.wr.contains(a) by {
        assert(on_pages(g, base, a as int));
    }
}

/// A successful mprotect at one address.
proof fn lemma_prot(c: MState, a: MState, x: u64)
    requires mprotect_ok(c, a), !is_err(a.gpr[0]),
    ensures a.wr.contains(x) <==> c.wr.contains(x) && !in_range(arg(c, 0), page_up(arg(c, 1)), x),
{
    let (p, n) = (arg(c, 0), page_up(arg(c, 1)));
    if in_range(p, n, x) {
        assert(!is_err(a.gpr[0]) ==> forall|y: u64| #[trigger] in_range(p, n, y) ==> !a.wr.contains(y));
        assert(!a.wr.contains(x));
    }
}

/// `loaded`'s clause for one address of segment `k`, from what the successful mprotect at `c` did.
#[verifier::spinoff_prover]
proof fn lemma_loaded_at(img: Image, t: Boot, base: u64, s: MState, c: MState, a: MState, u: MState, k: int, x: u64)
    requires
        handed(img, base, s), relro_ok(img, t), mid(img, base, s, u, img.rels@.len()), c.wr == s.wr,
        c.gpr[7] == base + prot_lo(t), page_up(c.gpr[6]) == prot_hi(t) - prot_lo(t), base + prot_hi(t) <= two64(), mprotect_ok(c, a), !is_err(a.gpr[0]),
        u.wr == a.wr, 0 <= k < img.segs@.len(), seg_hit(img.segs@[k], base, x as int),
    ensures
        u.mem.dom().contains(x), u.wr.contains(x) <==> stays_w(img, base, img.segs@[k], x as int),
        u.mem[x] == rel_byte(img.rels@, base, x as int, file_byte(img.segs@[k], base, x as int), img.rels@.len()),
{
    hide(rel_byte);
    hide(file_byte);
    hide(floor);
    hide(page_up);
    hide(ceil);
    hide(state_ok);
    let g = img.segs@[k];
    assert(on_pages(g, base, x as int)) by { reveal(floor); reveal(ceil); lemma_pages(g, base, x as int); }
    assert(s.wr.contains(x) <==> g.w);
    let inr = in_range(c.gpr[7], page_up(c.gpr[6]), x);
    assert(arg(c, 0) == c.gpr[7] && arg(c, 1) == c.gpr[6]);
    assert(inr == in_range(arg(c, 0), page_up(arg(c, 1)), x));
    lemma_prot(c, a, x);
    assert(a.wr.contains(x) <==> s.wr.contains(x) && !inr);
    if g.w {
        assert(clear(g, prot_lo(t), img.relro_lo as int) && clear(g, img.relro_hi as int, prot_hi(t)));
        assert(inr <==> base + img.relro_lo <= x < base + img.relro_hi);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_loadable(img: Image, base: u64, s: MState)
    requires handed(img, base, s), img_ok(img),
    ensures forall|k: int| 0 <= k < img.segs@.len() ==> seg_loadable(#[trigger] img.segs@[k], base),
{
    assert forall|k: int| 0 <= k < img.segs@.len() implies seg_loadable(#[trigger] img.segs@[k], base) by {
        assert(seg_loadable(img.segs@[k], 0));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_loaded(img: Image, t: Boot, base: u64, s: MState, c: MState, a: MState, u: MState)
    requires
        handed(img, base, s), img_ok(img), relro_ok(img, t), small(t), mid(img, base, s, u, img.rels@.len()), c.wr == s.wr,
        c.gpr[7] == base + prot_lo(t), page_up(c.gpr[6]) == prot_hi(t) - prot_lo(t), base + prot_hi(t) <= two64(), mprotect_ok(c, a), !is_err(a.gpr[0]),
        u.wr == a.wr,
    ensures loaded(img, base, u),
{
    hide(rel_byte);
    hide(file_byte);
    hide(handed);
    hide(mid);
    hide(relro_ok);
    hide(mprotect_ok);
    hide(prot_lo);
    hide(prot_hi);
    hide(page_up);
    hide(stays_w);
    hide(seg_loadable);
    lemma_loadable(img, base, s);
    assert forall|j: int, k: int| 0 <= j < k < img.segs@.len() implies {
        let (g, h) = (#[trigger] img.segs@[j], #[trigger] img.segs@[k]);
        g.vaddr + g.memsz <= h.vaddr || h.vaddr + h.memsz <= g.vaddr
    } by {
        assert(apart(img.segs@[j], img.segs@[k]));
    }
    assert forall|k: int, x: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, x as int) implies {
        let g = img.segs@[k];
        &&& u.mem.dom().contains(x)
        &&& u.wr.contains(x) <==> stays_w(img, base, g, x as int)
        &&& !stays_w(img, base, g, x as int) ==>
            u.mem[x] == rel_byte(img.rels@, base, x as int, file_byte(g, base, x as int), img.rels@.len())
    } by {
        lemma_loaded_at(img, t, base, s, c, a, u, k, x);
    }
}

/// A part of a routine's bytes, as a routine.
proof fn lemma_sub_code(z: Fix, y: Fix, o: int, s: MState)
    requires
        code_in(z, s.mem, s.wr), 0 <= o, o + y.bs.len() <= z.bs.len(), y.at == z.at + o, y.bs == z.bs.subrange(o, o + y.bs.len()), y.ctx == z.ctx,
    ensures code_in(y, s.mem, s.wr),
{
    assert forall|i: int| 0 <= i < y.bs.len() implies {
        let a = #[trigger] pc(y, i);
        s.mem.dom().contains(a) && y.ctx.code.contains(a) && !s.wr.contains(a) && s.mem[a] == y.bs[i]
    } by {
        assert(pc(y, i) == pc(z, o + i));
    }
}

/// `_start`'s code in place: the part before the return address, and the UD2 at 0x63.
#[verifier::spinoff_prover]
proof fn lemma_boot_code(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, u: MState, n: nat, z1: Fix, zf: Fix)
    requires
        handed(img, base, s), mid(img, base, s, u, n), img_ok(img), rels_ok(img), n <= img.rels@.len(), holds(img, t.start, bs), start_code(t, bs),
        forall|a: u64| #[trigger] u.wr.contains(a) ==> s.wr.contains(a), base + t.start + 0x100 <= u64::MAX,
        z1.at == base + t.start, z1.bs == head_of(bs), z1.ctx.code == code_of(img, base),
        zf.at == base + t.start + 0x63, zf.bs == bs.subrange(0x63, 0x72), zf.ctx == z1.ctx,
    ensures code_in(z1, u.mem, u.wr), code_in(zf, u.mem, u.wr),
{
    hide(code_in);
    hide(mid);
    hide(handed);
    hide(holds);
    let z = Fix { bs, ..z1 };
    lemma_mid_code(img, t.start, z, base, s, u, n);
    lemma_sub_code(z, z1, 0, u);
    lemma_sub_code(z, zf, 0x63, u);
}

/// The room above the image, and the code's own addresses.
proof fn lemma_room(img: Image, t: Boot, base: u64, s: MState)
    requires handed(img, base, s), boot_img(img, t),
    ensures base + t.start + 0x100 <= u64::MAX, base + t.reloc + 0x100 <= u64::MAX,
{
    let bs = choose|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs);
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_holds(img.segs@[k], t.start, bs);
    assert(base + img.segs@[k].vaddr + img.segs@[k].memsz + 2 * PAGE <= two64());
    let j = choose|j: int| 0 <= j < img.segs@.len() && #[trigger] seg_holds(img.segs@[j], t.reloc, reloc_code());
    assert(base + img.segs@[j].vaddr + img.segs@[j].memsz + 2 * PAGE <= two64());
}

/// From the entry of `_start` to its SYSCALL.
#[verifier::spinoff_prover]
proof fn lemma_to_sys(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z1: Fix, zr: Fix, zf: Fix) -> (r: (Seq<Leak>, nat, MState))
    requires
        handed(img, base, s), boot_img(img, t), start_code(t, bs), holds(img, t.start, bs), s.rip == base + t.start, base <= 0xffff_0000_0000_0000,
        z1.at == base + t.start, z1.bs == head_of(bs), z1.ctx.code == code_of(img, base), z1.sp == s.gpr[4], z1.rsp0 == s.gpr[4] - 8,
        z1.ret == boot_ret(t, base), zr == (Fix { at: (base + t.reloc) as u64, bs: reloc_code(), sp: (s.gpr[4] - 8) as u64, ..z1 }),
        zf == (Fix { at: (base + t.start + 0x63) as u64, bs: bs.subrange(0x63, 0x72), ..z1 }),
    ensures
        leads(z1, s, 0, r.2, r.0, seq![], r.1),
        inside(z1, r.2), r.2.rip == pc(z1, 0x44), r.2.wr == s.wr, r.2.df == s.df, mid(img, base, s, r.2, img.rels@.len()),
        r.2.gpr[3] == s.gpr[4], r.2.gpr[0] == SYS_MPROTECT, r.2.gpr[7] == base + prot_lo(t), r.2.gpr[6] == t.phi - prot_lo(t), r.2.gpr[2] == 1,
{
    hide(code_in);
    hide(start_code);
    hide(holds);
    hide(mid);
    hide(reloc_code);
    hide(le_bytes);
    hide(put_bytes);
    hide(rels_ok);
    hide(img_ok);
    hide(tab_ok);
    hide(prot_lo);
    lemma_room(img, t, base, s);
    let sp = (s.gpr[4] - 8) as u64;
    assert(forall|a: u64| sp <= a < s.gpr[4] ==> #[trigger] s.wr.contains(a));
    lemma_mid0(img, base, s);
    lemma_boot_code(img, t, bs, base, s, s, 0, z1, zf);
    assert(z1.bs.len() == 0x6b) by { reveal(start_code); }
    lemma_slot(img, base, s, s, MState { mem: put_bytes(s.mem, sp, 8, (z1.at + 0x1d) as nat), ..s }, 0, (z1.at + 0x1d) as u64);
    let (t1, u1) = boot1(z1, t, bs, base, s);
    lemma_slot(img, base, s, s, u1, 0, (z1.at + 0x1d) as u64);
    lemma_leads_goes(z1, z1, s, 0, u1, t1.tr, t1.m);
    lemma_mid_code(img, t.reloc, zr, base, s, u1, 0);
    assert(inside(zr, u1));
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] tab_in(img.segs@[k], img.rels@, t.rlo, t.rhi);
    assert(tab_in(img.segs@[k], img.rels@, t.rlo, t.rhi)) by { reveal(tab_ok); }
    assert(base + t.rhi <= u64::MAX);
    assert(at_head(zr, img, base, t.rlo, t.rhi, s, u1, 0));
    let (tr2, m2, v) = lemma_reloc(zr, img, base, t.rlo, t.rhi, s, u1, 0);
    let u2 = after_ret(v);
    lemma_leads_goes(z1, zr, u1, 0, u2, tr2, m2);
    assert(le_bytes(v.mem, sp, 8) == le_bytes(u1.mem, sp, 8)) by {
        assert forall|j: int| 0 <= j < 8 implies u1.mem[#[trigger] wrap(sp + j)] == v.mem[wrap(sp + j)] by {
            let a = wrap(sp + j);
            assert(a == sp + j);
            assert(s.wr.contains(a));
            assert(u1.mem.dom() == s.mem.dom()) by { reveal(mid); }
            assert(off_image(img, base, a as int, 1)) by {
                assert forall|k: int| 0 <= k < img.segs@.len() implies crate::abi_pass::disjoint(a as int, 1, base + (#[trigger] img.segs@[k]).vaddr, img.segs@[k].memsz as int) by {
                    if seg_hit(img.segs@[k], base, a as int) { lemma_pages(img.segs@[k], base, a as int); }
                }
            }
        }
        lemma_le_same(u1.mem, v.mem, sp, 8);
    }
    assert(u2.rip == pc(z1, 0x1d));
    lemma_mid_mem(img, base, s, v, u2, img.rels@.len());
    lemma_boot_code(img, t, bs, base, s, u2, img.rels@.len(), z1, zf);
    assert(inside(z1, u2));
    let t3 = boot2(z1, t, bs, base, u2);
    x_done(t3);
    lemma_leads_goes(z1, z1, u2, 0, t3.s, t3.tr, t3.m);
    lemma_mid_mem(img, base, s, u2, t3.s, img.rels@.len());
    let c0 = Seq::<(MState, MState)>::empty();
    assert(0 + c0.len() == 0 && c0 + c0 =~= c0);
    lemma_leads_trans(z1, s, 0, u1, t1.tr, c0, t1.m, u2, tr2, c0, m2);
    lemma_leads_trans(z1, s, 0, u2, t1.tr + tr2, c0, t1.m + m2, t3.s, t3.tr, c0, t3.m);
    (t1.tr + tr2 + t3.tr, t1.m + m2 + t3.m, t3.s)
}

/// The run so far, one system call made: it came back in `a`.
pub open spec fn back(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, c: MState, a: MState, z1: Fix, zf: Fix, tr: Seq<Leak>, m: nat) -> bool {
    &&& leads(z1, s, 0, a, tr, seq![(c, a)], m) && a == (z1.e.ans)(0, c)
    &&& inside(z1, a) && code_in(zf, a.mem, a.wr) && mid(img, base, s, a, img.rels@.len()) && a.rip == pc(z1, 0x46) && a.df == s.df
    &&& a.gpr[3] == s.gpr[4] && c.gpr[0] == SYS_MPROTECT && mprotect_ok(c, a) && c.wr == s.wr
    &&& c.gpr[7] == base + prot_lo(t) && page_up(c.gpr[6]) == prot_hi(t) - prot_lo(t) && base + prot_hi(t) <= two64()
    &&& forall|x: u64| #[trigger] in_range(c.gpr[7], page_up(c.gpr[6]), x) ==>
        exists|k: int| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], base, x as int)
}

pub open spec fn fixes(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z1: Fix, zf: Fix) -> bool {
    &&& handed(img, base, s) && boot_img(img, t) && start_code(t, bs) && holds(img, t.start, bs) && base + t.start + 0x100 <= u64::MAX
    &&& env_ok(z1.e) && s.rip == base + t.start && base <= 0xffff_0000_0000_0000
    &&& z1.at == base + t.start && z1.bs == head_of(bs) && z1.ctx.code == code_of(img, base) && z1.sp == s.gpr[4] && z1.rsp0 == s.gpr[4] - 8
    &&& z1.ret == boot_ret(t, base) && zf == Fix { at: (base + t.start + 0x63) as u64, bs: bs.subrange(0x63, 0x72), ..z1 }
}

/// What the kernel's answer to an mprotect is.
proof fn lemma_answered(e: Env, c: MState)
    requires env_ok(e), state_ok(c), sys_pre(c), c.gpr[0] == SYS_MPROTECT,
    ensures ({
        let a = (e.ans)(0, c);
        &&& state_ok(a) && mprotect_ok(c, a) && a.rip == c.rip && a.df == c.df && a.mem == c.mem
        &&& forall|x: u64| #[trigger] a.wr.contains(x) ==> c.wr.contains(x)
        &&& a.gpr[3] == c.gpr[3] && a.gpr[4] == c.gpr[4]
    }),
{
    let a = (e.ans)(0, c);
    assert(sys_ret(c, a) && sys_post(c, a));
}

/// `_start`'s mprotect, about to be made in `c`.
pub open spec fn asks(img: Image, t: Boot, base: u64, s: MState, c: MState) -> bool {
    &&& state_ok(c) && sys_pre(c) && mid(img, base, s, c, img.rels@.len()) && c.wr == s.wr && c.df == s.df
    &&& c.gpr[3] == s.gpr[4] && c.gpr[4] == s.gpr[4] && c.gpr[0] == SYS_MPROTECT
    &&& c.gpr[7] == base + prot_lo(t) && page_up(c.gpr[6]) == prot_hi(t) - prot_lo(t) && base + prot_hi(t) <= two64()
    &&& forall|x: u64| #[trigger] in_range(c.gpr[7], page_up(c.gpr[6]), x) ==>
        exists|k: int| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], base, x as int)
}

#[verifier::spinoff_prover]
proof fn lemma_asks(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z1: Fix, zf: Fix) -> (r: (MState, Seq<Leak>, nat))
    requires fixes(img, t, bs, base, s, z1, zf),
    ensures
        leads(z1, s, 0, r.0, r.1, seq![], r.2), inside(z1, r.0), r.0.rip == pc(z1, 0x44), asks(img, t, base, s, at_sys(z1, r.0, 0x44)),
{
    hide(code_in);
    hide(start_code);
    hide(holds);
    hide(mid);
    hide(reloc_code);
    hide(le_bytes);
    hide(rels_ok);
    hide(img_ok);
    hide(tab_ok);
    hide(prot_lo);
    hide(prot_hi);
    hide(sys_pre);
    hide(page_up);
    hide(relro_ok);
    let zr = Fix { at: (base + t.reloc) as u64, bs: reloc_code(), sp: (s.gpr[4] - 8) as u64, ..z1 };
    let (tr1, m1, u) = lemma_to_sys(img, t, bs, base, s, z1, zr, zf);
    let c = at_sys(z1, u, 0x44);
    lemma_mid_mem(img, base, s, u, c, img.rels@.len());
    lemma_protect(img, t, base, s, c);
    (u, tr1, m1)
}

/// `_start` through its system call: the run.
#[verifier::spinoff_prover]
proof fn lemma_called(z1: Fix, t: Boot, bs: Seq<u8>, s: MState, u: MState, tr1: Seq<Leak>, m1: nat) -> (r: (Seq<Leak>, nat))
    requires
        leads(z1, s, 0, u, tr1, seq![], m1), inside(z1, u), u.rip == pc(z1, 0x44), z1.bs == head_of(bs), start_code(t, bs), env_ok(z1.e),
        state_ok(at_sys(z1, u, 0x44)), sys_pre(at_sys(z1, u, 0x44)),
    ensures leads(z1, s, 0, (z1.e.ans)(0, at_sys(z1, u, 0x44)), r.0, seq![(at_sys(z1, u, 0x44), (z1.e.ans)(0, at_sys(z1, u, 0x44)))], r.1),
{
    hide(dec0);
    hide(sys_args);
    hide(start_i);
    hide(start_code);
    hide(sys_pre);
    hide(env_ok);
    hide(state_ok);
    hide(inside);
    let c = at_sys(z1, u, 0x44);
    let a = (z1.e.ans)(0, c);
    assert(start_i(t, 0x44) == (Instr::Syscall, 2nat)) by { reveal(start_i); }
    lemma_dec_head(t, bs, 0x44);
    assert(z1.bs.len() == 0x6b) by { reveal(start_code); }
    lemma_sys_step(z1, u, 0, 0x44);
    let cs = seq![(c, a)];
    let e1 = seq![p(z1.at, 0x44), Leak::Vt(sys_args(c))];
    let c0 = Seq::<(MState, MState)>::empty();
    assert(c0 + cs =~= cs && 0 + c0.len() == 0);
    lemma_leads_trans(z1, s, 0, u, tr1, c0, m1, a, e1, cs, 1);
    (tr1 + e1, m1 + 1)
}

/// `_start` through its system call.
#[verifier::spinoff_prover]
proof fn lemma_back(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z1: Fix, zf: Fix) -> (r: (MState, Seq<Leak>, nat))
    requires fixes(img, t, bs, base, s, z1, zf),
    ensures back(img, t, bs, base, s, r.0, (z1.e.ans)(0, r.0), z1, zf, r.1, r.2),
{
    hide(handed);
    hide(boots);
    hide(inside);
    hide(env_ok);
    hide(mprotect_ok);
    hide(code_in);
    hide(start_code);
    hide(holds);
    hide(mid);
    hide(reloc_code);
    hide(le_bytes);
    hide(rels_ok);
    hide(img_ok);
    hide(tab_ok);
    hide(prot_lo);
    hide(prot_hi);
    hide(sys_pre);
    hide(page_up);
    hide(relro_ok);
    let len = img.rels@.len();
    let (u, tr1, m1) = lemma_asks(img, t, bs, base, s, z1, zf);
    let c = at_sys(z1, u, 0x44);
    let a = (z1.e.ans)(0, c);
    let (tr, m) = lemma_called(z1, t, bs, s, u, tr1, m1);
    lemma_answered(z1.e, c);
    lemma_mid_mem(img, base, s, c, a, len);
    assert(img_ok(img) && rels_ok(img)) by { reveal(boots); }
    lemma_boot_code(img, t, bs, base, s, a, len, z1, zf);
    assert(z1.at + 0x100 <= u64::MAX && u.gpr[4] == z1.sp) by { reveal(inside); }
    assert(inside(z1, a)) by { reveal(inside); }
    (c, tr, m)
}

/// The call failed: TEST, JNE to the UD2.
#[verifier::spinoff_prover]
proof fn lemma_to_ud2(z1: Fix, t: Boot, bs: Seq<u8>, a: MState) -> (r: Tr)
    requires inside(z1, a), a.rip == pc(z1, 0x46), z1.bs == head_of(bs), start_code(t, bs), a.gpr[0] != 0,
    ensures goes(z1, a, r.s, r.tr, 2), r.s.rip == pc(z1, 0x63), r.s.mem == a.mem, r.s.wr == a.wr, r.s.gpr == a.gpr, state_ok(r.s),
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    assert(z1.bs.len() == 0x6b) by { reveal(start_code); }
    lemma_dec_head(t, bs, 0x46);
    lemma_dec_head(t, bs, 0x49);
    let q0 = x_start(z1, a);
    let q = x_branch(q0, 0x46, Alu::Test, Gpr::Rax, rg(Gpr::Rax), 3, Cond::Ne, 0x18, 2, true, 0x63);
    x_done(q);
    assert(inside(z1, q.s)) by { reveal(ok); }
    q
}

/// A run that comes to `_start`'s UD2 at `m` ends there.
#[verifier::spinoff_prover]
proof fn lemma_at_ud2(t: Boot, bs: Seq<u8>, s: MState, q: MState, z1: Fix, zf: Fix, tr: Seq<Leak>, cs: Seq<(MState, MState)>, m: nat)
    requires
        start_code(t, bs), leads(z1, s, 0, q, tr, cs, m), cs.len() == 1, inside(zf, q), q.rip == pc(zf, 0), same_run(z1, zf),
        zf.bs == bs.subrange(0x63, 0x72),
    ensures forall|n: nat| n >= m + 1 ==> (#[trigger] run(z1.ctx, z1.e, s, z1.ret, z1.rsp0, 0, n)).end is Faulted,
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    hide(run);
    hide(leads);
    hide(inside);
    assert(zf.bs.len() == 15) by { reveal(start_code); }
    assert(at15(zf.bs, 0) =~= at15(bs, 0x63)) by { reveal(start_code); }
    assert(dec0(at15(zf.bs, 0)) == Some((Instr::Ud2, 2nat))) by { reveal(start_code); assert(start_i(t, 0x63).1 != 0); }
    assert forall|n: nat| n >= m + 1 implies (#[trigger] run(z1.ctx, z1.e, s, z1.ret, z1.rsp0, 0, n)).end is Faulted by {
        let r = (n - m) as nat;
        lemma_ud2(zf, q, 1, 0, r);
        assert(run(z1.ctx, z1.e, s, z1.ret, z1.rsp0, 0, r + m).end is Faulted) by { reveal(leads); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_boot_fail(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, c: MState, a: MState, z1: Fix, zf: Fix, tr: Seq<Leak>, m: nat)
    requires fixes(img, t, bs, base, s, z1, zf), back(img, t, bs, base, s, c, a, z1, zf, tr, m), is_err(a.gpr[0]),
    ensures forall|n: nat| n >= m + 3 ==> (#[trigger] run(z1.ctx, z1.e, s, z1.ret, z1.rsp0, 0, n)).end is Faulted,
{
    hide(handed);
    hide(boot_img);
    hide(mprotect_ok);
    hide(on_pages);
    hide(env_ok);
    hide(code_in);
    hide(start_code);
    hide(holds);
    hide(mid);
    hide(run);
    hide(prot_lo);
    hide(prot_hi);
    hide(page_up);
    hide(code_of);
    hide(start_i);
    let cs = seq![(c, a)];
    let c0 = Seq::<(MState, MState)>::empty();
    let q = lemma_to_ud2(z1, t, bs, a);
    lemma_leads_goes(z1, z1, a, 1, q.s, q.tr, 2);
    assert(0 + cs.len() == 1 && (cs + c0).len() == 1);
    lemma_leads_trans(z1, s, 0, a, tr, cs, m, q.s, q.tr, c0, 2);
    assert(z1.at + 0x100 <= u64::MAX);
    assert(inside(zf, q.s));
    lemma_at_ud2(t, bs, s, q.s, z1, zf, tr + q.tr, cs + c0, m + 2);
}

/// It succeeded: the mode, and the CALL of `rt_start`.
#[verifier::spinoff_prover]
proof fn lemma_boot_good(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, c: MState, a: MState, z1: Fix, zf: Fix, tr: Seq<Leak>, m: nat)
    -> (r: (MState, Seq<Leak>, nat))
    requires fixes(img, t, bs, base, s, z1, zf), back(img, t, bs, base, s, c, a, z1, zf, tr, m), !is_err(a.gpr[0]),
    ensures leads(z1, s, 0, r.0, r.1, seq![(c, a)], r.2), booted(img, t, base, s, r.0),
{
    hide(code_in);
    hide(start_code);
    hide(holds);
    hide(mid);
    hide(reloc_code);
    hide(le_bytes);
    hide(put_bytes);
    hide(rels_ok);
    hide(img_ok);
    hide(tab_ok);
    hide(prot_lo);
    hide(prot_hi);
    hide(sys_pre);
    hide(page_up);
    hide(loaded);
    hide(relro_ok);
    let len = img.rels@.len();
    let cs = seq![(c, a)];
    let c0 = Seq::<(MState, MState)>::empty();
    assert(cs + c0 =~= cs && cs.len() == 1);
    assert(arg(c, 0) == c.gpr[7] && arg(c, 1) == c.gpr[6]);
    assert forall|x: u64| s.gpr[4] - 8 <= x < s.gpr[4] implies #[trigger] a.wr.contains(x) by {
        assert(s.wr.contains(x));
        assert(!in_range(arg(c, 0), page_up(arg(c, 1)), x));
    }
    let ret = boot_ret(t, base);
    let sp = (s.gpr[4] - 8) as u64;
    lemma_slot(img, base, s, a, MState { mem: put_bytes(a.mem, sp, 8, ret as nat), ..a }, len, ret);
    let (t3, v) = boot3(z1, t, bs, base, a);
    lemma_slot(img, base, s, a, v, len, ret);
    lemma_leads_goes(z1, z1, a, 1, v, t3.tr, t3.m);
    lemma_leads_trans(z1, s, 0, a, tr, cs, m, v, t3.tr, c0, t3.m);
    lemma_loaded(img, t, base, s, c, a, v);
    assert forall|x: u64| (forall|k: int| 0 <= k < img.segs@.len() ==> !on_pages(#[trigger] img.segs@[k], base, x as int)) implies
        #[trigger] v.wr.contains(x) == s.wr.contains(x) by {
        assert(!in_range(arg(c, 0), page_up(arg(c, 1)), x));
    }
    (v, tr + t3.tr, m + t3.m)
}

/// **`_start`**, whole.
#[verifier::spinoff_prover]
pub proof fn lemma_boot(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState)
    requires handed(img, base, s), boot_img(img, t), env_ok(e), s.rip == base + t.start,
    ensures boot_run(img, t, base, fs, e, s),
{
    hide(handed);
    hide(start_code);
    hide(holds);
    hide(run);
    hide(booted);
    hide(boot_img);
    hide(env_ok);
    hide(back);
    hide(start_i);
    lemma_room(img, t, base, s);
    let bs = choose|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs);
    assert(start_code(t, bs) && holds(img, t.start, bs)) by { reveal(boot_img); }
    let zb = boot_fix(img, t, base, fs, e, s);
    assert(s.gpr[4] >= 8 && base <= user_top()) by { reveal(handed); }
    let z1 = Fix { at: (base + t.start) as u64, bs: head_of(bs), ..zb };
    let zf = Fix { at: (base + t.start + 0x63) as u64, bs: bs.subrange(0x63, 0x72), ..z1 };
    let (c, tr, m) = lemma_back(img, t, bs, base, s, z1, zf);
    assert(c.gpr[0] == SYS_MPROTECT) by { reveal(back); }
    let a = (e.ans)(0, c);
    if is_err(a.gpr[0]) {
        lemma_boot_fail(img, t, bs, base, s, c, a, z1, zf, tr, m);
        assert(boot_ends(img, t, base, zb, s, c, s, seq![], m + 3));
    } else {
        let (v, tr2, m2) = lemma_boot_good(img, t, bs, base, s, c, a, z1, zf, tr, m);
        assert(leads(zb, s, 0, v, tr2, seq![(c, a)], m2)) by { reveal(leads); }
        assert(boot_ends(img, t, base, zb, s, c, v, tr2, m2));
    }
}

} // verus!
