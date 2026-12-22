//! **Start-up** (docs/x86/runtime.md §4, design D8): `_start`, proved on its bytes in the image, takes the state the kernel
//! hands over (`handed`) to the entry of `rt_start` with the image `elf::loaded`. The linker has filled in every address, so
//! there is nothing to relocate and nothing to protect: the kernel's mapping is the image, and `_start` makes no system call.
//! It passes on the address of the allocator's records, asks for the constant-time mode and passes on what it reads back (design D9). `rt_boot_x::check_boot` compares the
//! bytes and the headers of the file with that, so neither the assembler's nor the linker's output is trusted.
#[cfg(verus_keep_ghost)]
use crate::alloc_wit::low;
use crate::elf::*;
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_img::*;
use crate::mem_run::*;
use crate::mem_tr::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
#[cfg(verus_keep_ghost)]
use crate::rt_run::*;
use crate::state::*;
use crate::step::*;
#[cfg(verus_keep_ghost)]
use crate::sys::PAGE;
use vstd::prelude::*;

verus! {

/// Addresses in the file: `_start`, `rt_start` and the allocator's records. They come from the symbol table and are not trusted.
pub struct Boot { pub start: u64, pub main: u64, pub recs: u64 }

// ---- the code ----

/// The displacement from the end of the instruction at `o`, `l` bytes long, to `target`.
pub open spec fn off_to(t: Boot, o: int, l: int, target: u64) -> int { target - (t.start + o + l) }

/// The instruction at offset `o` of `_start`, targets relative, and its length.
pub open spec fn start_i(t: Boot, o: int) -> (Instr, nat) {
    if o == 0x0 { (Instr::Lea { w: Width::W8, dst: Gpr::Rdi, m: mrip(off_to(t, 0x0, 7, t.recs) as i64) }, 7) }
    else if o == 0x7 { (Instr::Setdoitm, 4) }
    else if o == 0xb { (Instr::Alu { op: Alu::Xor, w: Width::W4, dst: rg(Gpr::Rax), src: rg(Gpr::Rax) }, 2) }
    else if o == 0xd { (Instr::Rddoitm { dst: Gpr::Rax }, 5) }
    else if o == 0x12 { (Instr::Mov { w: Width::W8, dst: rg(Gpr::Rsi), src: rg(Gpr::Rax) }, 3) }
    else if o == 0x15 { (Instr::Call { t: Target::Direct(wrap(off_to(t, 0x15, 5, t.main))) }, 5) }
    else if o == 0x1a { (Instr::Ud2, 2) }
    else { (Instr::Ud2, 0) }
}

pub open spec fn START_LEN() -> int { 0x29 }

/// `bs` decodes to that.
pub open spec fn start_code(t: Boot, bs: Seq<u8>) -> bool {
    &&& bs.len() == START_LEN()
    &&& forall|o: int| 0 <= o < 0x1b && (#[trigger] start_i(t, o)).1 != 0 ==> dec0(at15(bs, o)) == Some(start_i(t, o))
}

// ---- the image ----

pub open spec fn floor(a: int) -> int { a / (PAGE as int) * PAGE }

pub open spec fn ceil(a: int) -> int { floor(a + PAGE - 1) }

/// `a` is in a page that segment `g` reaches, loaded at the page-aligned `base`.
pub open spec fn on_pages(g: Seg, base: u64, a: int) -> bool { base + floor(g.vaddr as int) <= a < base + ceil(g.vaddr + g.memsz) }

/// No page belongs to a writable and to another segment, so that the kernel can give each its permissions.
pub open spec fn pages_ok(img: Image) -> bool {
    forall|j: int, k: int| 0 <= j < k < img.segs@.len() ==> page_apart(#[trigger] img.segs@[j], #[trigger] img.segs@[k])
}

pub open spec fn page_apart(g: Seg, h: Seg) -> bool {
    g.w == h.w || ceil(g.vaddr + g.memsz) <= floor(h.vaddr as int) || ceil(h.vaddr + h.memsz) <= floor(g.vaddr as int)
}

/// Nothing is left to do to the image: no relocation, and no part to protect. A constant that holds an address is therefore
/// in a segment that is never writable, or `_start` would have to be trusted to leave it alone.
pub open spec fn done(img: Image) -> bool { img.rels@.len() == 0 && img.relro_hi <= img.relro_lo }

pub open spec fn small(t: Boot) -> bool { t.start < 0x4000_0000_0000 && t.main < 0x4000_0000_0000 && t.recs < 0x4000_0000_0000 }

/// sizeof of the allocator's records, 64 of 8 words.
pub open spec fn RECS() -> int { 4096 }

/// The records' place: 8 bytes aligned, in a writable segment, past its file bytes, so zero.
pub open spec fn recs_in(g: Seg, a: u64) -> bool { g.w && a % 8 == 0 && g.vaddr + g.data@.len() <= a && a + RECS() <= g.vaddr + g.memsz }

/// What `rt_boot_x::check_boot` finds.
pub open spec fn boot_img(img: Image, t: Boot) -> bool {
    &&& img_ok(img) && done(img) && small(t) && pages_ok(img) && low(img)
    &&& exists|k: int| 0 <= k < img.segs@.len() && #[trigger] recs_in(img.segs@[k], t.recs)
    &&& exists|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs)
}

// ---- the state the kernel hands over ----

/// Above every address Linux gives a process on x86-64 (Documentation/arch/x86/x86_64/mm.rst: 47 bits, 56 with 5-level
/// paging).
pub open spec fn user_top() -> u64 { 0x100_0000_0000_0000 }

/// The state in which execve(2) enters a static executable, as far as `_start` needs it: `img` is mapped as its file has it,
/// `ET_EXEC` at its own addresses and `ET_DYN` at a page-aligned `base` below `user_top`, each page with its segment's
/// permissions (gABI "Program Loading": permissions go by pages); DF is clear (psABI §3.4.1); and the 8 bytes below `rsp` are
/// stack, off the image's pages.
pub open spec fn handed(img: Image, base: u64, s: MState) -> bool {
    &&& state_ok(s) && !s.df
    &&& img.fixed ==> base == 0
    &&& base % PAGE == 0 && base <= user_top()
    &&& forall|k: int| 0 <= k < img.segs@.len() ==> base + (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz + 2 * PAGE <= two64()
    &&& forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) ==>
        s.mem.dom().contains(a) && s.mem[a] == file_byte(img.segs@[k], base, a as int)
    &&& forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] on_pages(img.segs@[k], base, a as int) && s.mem.dom().contains(a) ==>
        (s.wr.contains(a) <==> img.segs@[k].w)
    &&& s.gpr[4] >= 8
    &&& forall|a: u64| s.gpr[4] - 8 <= a < s.gpr[4] ==> s.mem.dom().contains(a) && #[trigger] s.wr.contains(a)
        && forall|k: int| 0 <= k < img.segs@.len() ==> !on_pages(#[trigger] img.segs@[k], base, a as int)
}

// ---- what it gives ----

/// `a` is mapped, writable and 0.
pub open spec fn zero_at(s: MState, a: u64) -> bool { s.mem.dom().contains(a) && s.wr.contains(a) && s.mem[a] == 0 }

/// So are the records at `p`.
pub open spec fn recs_zero(s: MState, p: int) -> bool { forall|a: u64| p <= a < p + RECS() ==> #[trigger] zero_at(s, a) }

/// The run's end for the caller: `rt_start` returns to the UD2 after its CALL, with the stack as the kernel left it.
pub open spec fn boot_ret(t: Boot, base: u64) -> u64 { (base + t.start + 0x1a) as u64 }

/// `s2`, at the entry of `rt_start(records, mode)`, from the kernel's `s`: beside `loaded`, the records are zero and writable, all memory but the one stack slot is
/// as the kernel left it, and so is what may be written.
pub open spec fn booted(img: Image, t: Boot, base: u64, s: MState, s2: MState) -> bool {
    &&& loaded(img, base, s2)
    &&& s2.rip == base + t.main && state_ok(s2) && !s2.df
    &&& s2.gpr[4] == s.gpr[4] - 8 && s2.mem == put_bytes(s.mem, s2.gpr[4], 8, boot_ret(t, base) as nat) && s2.wr == s.wr
    &&& s2.gpr[7] == base + t.recs && s2.gpr[7] % 8 == 0
    &&& recs_zero(s2, base + t.recs)
    &&& s2.gpr[6] == (if s2.doitm is On { 1u64 } else { 0 }) && s2.doitm == mode_set(s.doitm)
}

/// The end of the run that `boot_run` speaks of.
pub open spec fn boot_fix(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState) -> Fix {
    Fix { ctx: Ctx { fs, code: code_of(img, base) }, e, ret: boot_ret(t, base), rsp0: (s.gpr[4] - 8) as u64, sp: s.gpr[4], at: 0, bs: seq![] }
}

/// From `s`, entered at `_start`, the run comes to a `booted` state without a system call, and goes on from there as a run
/// entered at `rt_start` does.
pub open spec fn boot_run(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState) -> bool {
    exists|s2: MState, tr: Seq<Leak>, m: nat| #[trigger] goes(boot_fix(img, t, base, fs, e, s), s, s2, tr, m) && booted(img, t, base, s, s2)
}

/// **Start-up**: `boot_run` from every state the kernel can hand over, and there is such a state.
pub open spec fn boot_ok(img: Image, t: Boot) -> bool {
    &&& forall|base: u64, fs: u64, e: Env, s: MState| #[trigger] handed(img, base, s) && s.rip == base + t.start ==>
        #[trigger] boot_run(img, t, base, fs, e, s)
    &&& exists|base: u64, s: MState| #[trigger] handed(img, base, s) && s.rip == base + t.start
}

// ---- the proof ----

pub proof fn lemma_pages(g: Seg, base: u64, a: int)
    requires seg_hit(g, base, a),
    ensures on_pages(g, base, a),
{
}

/// The kernel's state is `loaded`, and stays so when only the stack slot changes.
#[verifier::spinoff_prover]
proof fn lemma_loaded(img: Image, base: u64, s: MState, u: MState)
    requires
        handed(img, base, s), img_ok(img), done(img), u.wr == s.wr, u.mem.dom() == s.mem.dom(),
        forall|a: u64| !(s.gpr[4] - 8 <= a < s.gpr[4]) ==> #[trigger] u.mem[a] == s.mem[a],
    ensures loaded(img, base, u),
{
    hide(file_byte);
    hide(on_pages);
    assert forall|k: int| 0 <= k < img.segs@.len() implies seg_loadable(#[trigger] img.segs@[k], base) by {
        assert(seg_loadable(img.segs@[k], 0));
    }
    assert forall|j: int, k: int| 0 <= j < k < img.segs@.len() implies {
        let (g, h) = (#[trigger] img.segs@[j], #[trigger] img.segs@[k]);
        g.vaddr + g.memsz <= h.vaddr || h.vaddr + h.memsz <= g.vaddr
    } by {
        assert(apart(img.segs@[j], img.segs@[k]));
    }
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) implies {
        let g = img.segs@[k];
        &&& u.mem.dom().contains(a)
        &&& u.wr.contains(a) <==> stays_w(img, base, g, a as int)
        &&& u.mem[a] == rel_byte(img.rels@, base, a as int, file_byte(g, base, a as int), img.rels@.len())
    } by {
        lemma_pages(img.segs@[k], base, a as int);
        if s.gpr[4] - 8 <= a < s.gpr[4] {
            assert(s.wr.contains(a));
        }
    }
}

/// `_start` as run: its first 0x24 bytes, which end 15 after the last instruction before the return address.
pub open spec fn head_of(bs: Seq<u8>) -> Seq<u8> { bs.subrange(0, 0x24) }

proof fn lemma_dec_head(t: Boot, bs: Seq<u8>, o: int)
    requires start_code(t, bs), 0 <= o <= 0x15, start_i(t, o).1 != 0,
    ensures dec0(at15(head_of(bs), o)) == Some(start_i(t, o)),
{
    assert(at15(head_of(bs), o) =~= at15(bs, o));
}

/// `_start`'s bytes in place.
#[verifier::spinoff_prover]
proof fn lemma_boot_code(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z: Fix)
    requires
        handed(img, base, s), img_ok(img), done(img), holds(img, t.start, bs), start_code(t, bs), z.at == base + t.start, z.bs == head_of(bs),
        z.ctx.code == code_of(img, base),
    ensures code_in(z, s.mem, s.wr), base + t.start + 0x29 <= u64::MAX,
{
    hide(handed);
    hide(holds);
    let y = Fix { bs, ..z };
    lemma_loaded(img, base, s, s);
    lemma_holds(img, t.start, y, base, s);
    assert forall|i: int| 0 <= i < z.bs.len() implies {
        let a = #[trigger] pc(z, i);
        s.mem.dom().contains(a) && z.ctx.code.contains(a) && !s.wr.contains(a) && s.mem[a] == z.bs[i]
    } by {
        assert(pc(z, i) == pc(y, i));
    }
}

/// The instructions.
#[verifier::spinoff_prover]
proof fn lemma_steps(z: Fix, t: Boot, bs: Seq<u8>, base: u64, s: MState) -> (r: (MState, Seq<Leak>, nat))
    requires
        inside(z, s), s.rip == z.at, z.at == base + t.start, z.bs == head_of(bs), start_code(t, bs), small(t), base <= user_top(),
        s.gpr[4] >= 8, writable(s, (s.gpr[4] - 8) as u64, 8),
    ensures
        goes(z, s, r.0, r.1, r.2), r.0.rip == base + t.main, r.0.mem == put_bytes(s.mem, (s.gpr[4] - 8) as u64, 8, boot_ret(t, base) as nat),
        r.0.wr == s.wr, state_ok(r.0), r.0.df == s.df, r.0.gpr[4] == s.gpr[4] - 8, r.0.gpr[7] == base + t.recs,
        r.0.gpr[6] == (if r.0.doitm is On { 1u64 } else { 0 }), r.0.doitm == mode_set(s.doitm),
{
    hide(dec0);
    hide(code_in);
    hide(start_code);
    hide(writable);
    hide(put_bytes);
    assert(z.bs.len() == 0x24) by { reveal(start_code); }
    assert(pc(z, 0) == z.at);
    lemma_dec_head(t, bs, 0x0);
    lemma_dec_head(t, bs, 0x7);
    lemma_dec_head(t, bs, 0xb);
    lemma_dec_head(t, bs, 0xd);
    lemma_dec_head(t, bs, 0x12);
    lemma_dec_head(t, bs, 0x15);
    let t0 = x_start(z, s);
    let t1 = x_lea(t0, 0x0, Gpr::Rdi, off_to(t, 0x0, 7, t.recs) as i64, 7);
    assert(wrap(z.at + 0x0 + 7 + (off_to(t, 0x0, 7, t.recs) as i64)) == base + t.recs);
    let t2 = x_setdoitm(t1, 0x7, 4);
    let t3 = x_zero(t2, 0xb, 2);
    let t4 = x_rddoitm(t3, 0xd, Gpr::Rax, 5);
    let t5 = x_mov(t4, 0x12, Gpr::Rsi, rg(Gpr::Rax), 3);
    let rel = wrap(off_to(t, 0x15, 5, t.main));
    assert(writable(t5.s, wrap(t5.s.gpr[4] - 8), 8)) by { reveal(writable); }
    x_call(t5, 0x15, rel, 5);
    assert(wrap(z.at + 0x15 + 5 + rel) == base + t.main);
    (after_call(t5.s, pc(z, 0x1a), wrap(z.at + 0x15 + 5 + rel)),
        t5.tr + seq![p(z.at, 0x15), vt0(), Leak::Wr(wrap(t5.s.gpr[4] - 8), 8)], t5.m + 1)
}

/// The records are zero and writable in the kernel's state, and stay so when only the stack slot changes.
#[verifier::spinoff_prover]
proof fn lemma_recs(img: Image, t: Boot, base: u64, s: MState, u: MState)
    requires
        handed(img, base, s), small(t), exists|k: int| 0 <= k < img.segs@.len() && #[trigger] recs_in(img.segs@[k], t.recs), u.wr == s.wr,
        u.mem.dom() == s.mem.dom(), forall|a: u64| !(s.gpr[4] - 8 <= a < s.gpr[4]) ==> #[trigger] u.mem[a] == s.mem[a],
    ensures
        (base + t.recs) % 8 == 0,
        recs_zero(u, base + t.recs),
{
    hide(on_pages);
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] recs_in(img.segs@[k], t.recs);
    let g = img.segs@[k];
    assert forall|a: u64| base + t.recs <= a < base + t.recs + RECS() implies #[trigger] zero_at(u, a) by {
        assert(seg_hit(g, base, a as int));
        lemma_pages(g, base, a as int);
        assert(on_pages(img.segs@[k], base, a as int));
        assert(s.wr.contains(a));
        assert(!(s.gpr[4] - 8 <= a < s.gpr[4]));
        assert(s.mem[a] == file_byte(g, base, a as int));
        assert(file_byte(g, base, a as int) == 0);
        assert(u.mem[a] == s.mem[a]);
    }
}

/// The run of `_start` from `s`, as `z` sees it.
#[verifier::spinoff_prover]
proof fn lemma_go(img: Image, t: Boot, bs: Seq<u8>, base: u64, s: MState, z: Fix) -> (r: (MState, Seq<Leak>, nat))
    requires
        handed(img, base, s), boot_img(img, t), s.rip == base + t.start, start_code(t, bs), holds(img, t.start, bs), z.at == base + t.start,
        z.bs == head_of(bs), z.ctx.code == code_of(img, base), z.sp == s.gpr[4], z.ret == boot_ret(t, base),
    ensures
        goes(z, s, r.0, r.1, r.2), r.0.rip == base + t.main, r.0.wr == s.wr, state_ok(r.0), r.0.df == s.df, r.0.gpr[4] == s.gpr[4] - 8,
        r.0.mem == put_bytes(s.mem, (s.gpr[4] - 8) as u64, 8, boot_ret(t, base) as nat), r.0.gpr[7] == base + t.recs,
        r.0.gpr[6] == (if r.0.doitm is On { 1u64 } else { 0 }), r.0.doitm == mode_set(s.doitm), r.0.mem.dom() == s.mem.dom(),
        forall|a: u64| !(s.gpr[4] - 8 <= a < s.gpr[4]) ==> #[trigger] r.0.mem[a] == s.mem[a],
{
    hide(start_code);
    hide(holds);
    hide(code_in);
    hide(on_pages);
    hide(put_bytes);
    lemma_boot_code(img, t, bs, base, s, z);
    assert(z.bs.len() == 0x24) by { reveal(start_code); }
    let sp = (s.gpr[4] - 8) as u64;
    assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(sp + k)) && s.wr.contains(wrap(sp + k)) by {
        assert(wrap(sp + k) == sp + k);
        assert(s.wr.contains((sp + k) as u64));
    }
    lemma_put_frame(s.mem, sp, 8, boot_ret(t, base) as nat);
    lemma_steps(z, t, bs, base, s)
}

/// The state `_start` ends in, as a run of its own.
#[verifier::spinoff_prover]
proof fn lemma_booted(img: Image, t: Boot, base: u64, s: MState, z: Fix) -> (r: (MState, Seq<Leak>, nat))
    requires handed(img, base, s), boot_img(img, t), s.rip == base + t.start, z.at == base + t.start,
        exists|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs) && z.bs == head_of(bs), z.ctx.code == code_of(img, base),
        z.sp == s.gpr[4], z.ret == boot_ret(t, base),
    ensures goes(z, s, r.0, r.1, r.2), booted(img, t, base, s, r.0),
{
    hide(start_code);
    hide(holds);
    hide(loaded);
    hide(put_bytes);
    hide(handed);
    hide(img_ok);
    hide(pages_ok);
    hide(low);
    hide(recs_in);
    hide(recs_zero);
    hide(state_ok);
    hide(done);
    let bs = choose|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs) && z.bs == head_of(bs);
    assert(s.gpr[4] >= 8 && !s.df) by { reveal(handed); }
    let (u, tr, m) = lemma_go(img, t, bs, base, s, z);
    lemma_loaded(img, base, s, u);
    lemma_recs(img, t, base, s, u);
    (u, tr, m)
}

/// **`_start`**, whole.
#[verifier::spinoff_prover]
pub proof fn lemma_boot(img: Image, t: Boot, base: u64, fs: u64, e: Env, s: MState)
    requires handed(img, base, s), boot_img(img, t), s.rip == base + t.start,
    ensures boot_run(img, t, base, fs, e, s),
{
    let bs = choose|bs: Seq<u8>| #[trigger] start_code(t, bs) && holds(img, t.start, bs);
    let zb = boot_fix(img, t, base, fs, e, s);
    assert(base + t.start <= u64::MAX) by { reveal(handed); }
    let z = Fix { at: (base + t.start) as u64, bs: head_of(bs), ..zb };
    let (u, tr, m) = lemma_booted(img, t, base, s, z);
    lemma_same_run(zb, z, s, u, tr, m);
}

/// `goes` asks the code bytes of `Fix` nothing: a run is one of the context's.
proof fn lemma_same_run(y: Fix, z: Fix, s: MState, u: MState, tr: Seq<Leak>, m: nat)
    requires goes(z, s, u, tr, m), y.ctx == z.ctx, y.e == z.e, y.ret == z.ret, y.rsp0 == z.rsp0,
    ensures goes(y, s, u, tr, m),
{
    reveal(goes);
}

} // verus!
