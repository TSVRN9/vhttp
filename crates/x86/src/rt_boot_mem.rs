//! What start-up does to the image in memory (docs/x86/runtime.md §4): `rt_reloc`, proved on its bytes, gives every byte
//! the value `elf::loaded` asks for (`rel_byte`). Proofs, and the specs of the state the kernel hands over.
#[cfg(verus_keep_ghost)]
use crate::abi::off_image;
#[cfg(verus_keep_ghost)]
use crate::alloc_heap::lemma_put_get;
use crate::elf::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_img::*;
use crate::mem_run::*;
use crate::mem_tr::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
#[cfg(verus_keep_ghost)]
use crate::rt_run::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::sys::PAGE;
use vstd::prelude::*;

verus! {

// ---- the state the kernel hands over ----

pub open spec fn floor(a: int) -> int { a / (PAGE as int) * PAGE }

pub open spec fn ceil(a: int) -> int { floor(a + PAGE - 1) }

/// `a` is in a page that segment `g` reaches, loaded at the page-aligned `base`.
pub open spec fn on_pages(g: Seg, base: u64, a: int) -> bool { base + floor(g.vaddr as int) <= a < base + ceil(g.vaddr + g.memsz) }

/// Above every address Linux gives a process on x86-64 (Documentation/arch/x86/x86_64/mm.rst: 47 bits, 56 with 5-level
/// paging).
pub open spec fn user_top() -> u64 { 0x100_0000_0000_0000 }

/// The state in which execve(2) enters a position-independent static executable, as far as `_start` needs it: `img` is
/// mapped at the page-aligned `base` as its file has it, not relocated, each page with its segment's permissions (gABI
/// "Program Loading": permissions go by pages), below `user_top`; DF is clear (psABI §3.4.1); and the 8 bytes below `rsp` are stack, off
/// the image's pages.
pub open spec fn handed(img: Image, base: u64, s: MState) -> bool {
    &&& state_ok(s) && !s.df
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

pub proof fn lemma_pages(g: Seg, base: u64, a: int)
    requires seg_hit(g, base, a),
    ensures on_pages(g, base, a),
{
}

// ---- during start-up ----

/// Not in the image, and not the stack slot that `_start`'s two calls write.
pub open spec fn elsewhere(img: Image, base: u64, sp: u64, a: u64) -> bool {
    off_image(img, base, a as int, 1) && !(sp - 8 <= a < sp)
}

/// `t`'s memory during start-up from `s`: the first `n` relocations are applied, and nothing else changed.
pub open spec fn mid(img: Image, base: u64, s: MState, t: MState, n: nat) -> bool {
    &&& t.mem.dom() == s.mem.dom()
    &&& forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) ==>
        t.mem[a] == rel_byte(img.rels@, base, a as int, file_byte(img.segs@[k], base, a as int), n)
    &&& forall|a: u64| s.mem.dom().contains(a) && elsewhere(img, base, s.gpr[4], a) ==> #[trigger] t.mem[a] == s.mem[a]
}

/// Relocation `j` is of 8 bytes in a writable segment.
pub open spec fn rel_in(img: Image, j: int) -> bool { exists|k: int| 0 <= k < img.segs@.len() && #[trigger] rel_home(img, j, k) }

pub open spec fn rel_home(img: Image, j: int, k: int) -> bool {
    let (g, r) = (img.segs@[k], img.rels@[j]);
    g.w && g.vaddr <= r.off && r.off + 8 <= g.vaddr + g.memsz
}

pub open spec fn rels_ok(img: Image) -> bool { forall|j: int| 0 <= j < img.rels@.len() ==> #[trigger] rel_in(img, j) }

/// Segment `g`, which is not writable, holds at `[lo, hi)` the relocations as the table of `Elf64_Rela` that `rt_reloc`
/// reads (psABI §4.4: offset, info, addend, 8 bytes each).
pub open spec fn tab_in(g: Seg, rels: Seq<Rel>, lo: u64, hi: u64) -> bool {
    &&& !g.w && g.vaddr <= lo && hi == lo + 24 * rels.len()
    &&& hi - g.vaddr <= g.data@.len() && hi - g.vaddr <= g.memsz
    &&& forall|j: int| 0 <= j < rels.len() ==> {
        &&& le8(g.data@, lo - g.vaddr + 24 * j) == (#[trigger] rels[j]).off
        &&& le8(g.data@, lo - g.vaddr + 24 * j + 16) == rels[j].addend as int % two64()
    }
}

pub open spec fn tab_ok(img: Image, lo: u64, hi: u64) -> bool {
    exists|k: int| 0 <= k < img.segs@.len() && #[trigger] tab_in(img.segs@[k], img.rels@, lo, hi)
}

/// What the start-up proofs use of an accepted image.
pub open spec fn boots(img: Image, lo: u64, hi: u64) -> bool { img_ok(img) && rels_ok(img) && tab_ok(img, lo, hi) }

// ---- bytes ----

proof fn lemma_put_byte(m: Map<u64, u8>, a: u64, n: nat, v: nat, j: int)
    requires a + n <= u64::MAX, 0 <= j < n, forall|k: int| 0 <= k < n ==> m.dom().contains(#[trigger] wrap(a + k)),
    ensures put_bytes(m, a, n, v)[(a + j) as u64] == byte_of(v as int, j),
    decreases n,
{
    let m1 = m.insert(a, (v % 0x100) as u8);
    assert(wrap(a + 0) == a);
    assert(m1.dom() =~= m.dom());
    assert forall|k: int| 0 <= k < n - 1 implies m1.dom().contains(#[trigger] wrap(wrap(a + 1) + k)) by {
        assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1)));
    }
    if j == 0 {
        lemma_put_frame(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
    } else {
        lemma_put_byte(m1, wrap(a + 1), (n - 1) as nat, v / 0x100, j - 1);
        assert((wrap(a + 1) + (j - 1)) as u64 == (a + j) as u64);
    }
}

/// Eight bytes in memory as they are in the file.
proof fn lemma_le8(m: Map<u64, u8>, a: u64, d: Seq<u8>, o: int)
    requires a + 8 <= u64::MAX, forall|j: int| 0 <= j < 8 ==> m[(a + j) as u64] == #[trigger] d[o + j],
    ensures le_bytes(m, a, 8) == le8(d, o),
{
    assert(m[(a + 0) as u64] == d[o + 0]);
    assert(m[(a + 1) as u64] == d[o + 1]);
    assert(m[(a + 2) as u64] == d[o + 2]);
    assert(m[(a + 3) as u64] == d[o + 3]);
    assert(m[(a + 4) as u64] == d[o + 4]);
    assert(m[(a + 5) as u64] == d[o + 5]);
    assert(m[(a + 6) as u64] == d[o + 6]);
    assert(m[(a + 7) as u64] == d[o + 7]);
    assert(le_bytes(m, wrap(a + 8), 0) == 0);
    assert(wrap((a + 7) as u64 + 1) == wrap(a + 8) && (8 - 7) as nat - 1 == (7 - 7) as nat);
    assert(le_bytes(m, wrap(a + 7), 1) == d[o + 7] as nat + 0x100 * le_bytes(m, wrap(a + 8), 0));
    assert(wrap((a + 6) as u64 + 1) == wrap(a + 7) && (8 - 6) as nat - 1 == (7 - 6) as nat);
    assert(le_bytes(m, wrap(a + 6), 2) == d[o + 6] as nat + 0x100 * le_bytes(m, wrap(a + 7), 1));
    assert(wrap((a + 5) as u64 + 1) == wrap(a + 6) && (8 - 5) as nat - 1 == (7 - 5) as nat);
    assert(le_bytes(m, wrap(a + 5), 3) == d[o + 5] as nat + 0x100 * le_bytes(m, wrap(a + 6), 2));
    assert(wrap((a + 4) as u64 + 1) == wrap(a + 5) && (8 - 4) as nat - 1 == (7 - 4) as nat);
    assert(le_bytes(m, wrap(a + 4), 4) == d[o + 4] as nat + 0x100 * le_bytes(m, wrap(a + 5), 3));
    assert(wrap((a + 3) as u64 + 1) == wrap(a + 4) && (8 - 3) as nat - 1 == (7 - 3) as nat);
    assert(le_bytes(m, wrap(a + 3), 5) == d[o + 3] as nat + 0x100 * le_bytes(m, wrap(a + 4), 4));
    assert(wrap((a + 2) as u64 + 1) == wrap(a + 3) && (8 - 2) as nat - 1 == (7 - 2) as nat);
    assert(le_bytes(m, wrap(a + 2), 6) == d[o + 2] as nat + 0x100 * le_bytes(m, wrap(a + 3), 5));
    assert(wrap((a + 1) as u64 + 1) == wrap(a + 2) && (8 - 1) as nat - 1 == (7 - 1) as nat);
    assert(le_bytes(m, wrap(a + 1), 7) == d[o + 1] as nat + 0x100 * le_bytes(m, wrap(a + 2), 6));
    assert(wrap((a + 0) as u64 + 1) == wrap(a + 1) && (8 - 0) as nat - 1 == (7 - 0) as nat);
    assert(le_bytes(m, wrap(a + 0), 8) == d[o + 0] as nat + 0x100 * le_bytes(m, wrap(a + 1), 7));
}

/// The bytes of a segment that is not writable are the file's all through start-up.
pub proof fn lemma_ro(img: Image, base: u64, s: MState, t: MState, n: nat, k: int, a: u64)
    requires
        mid(img, base, s, t, n), img_ok(img), rels_ok(img), n <= img.rels@.len(), 0 <= k < img.segs@.len(), !img.segs@[k].w,
        seg_hit(img.segs@[k], base, a as int),
    ensures t.mem[a] == file_byte(img.segs@[k], base, a as int),
{
    assert forall|j: int| 0 <= j < n implies !(base + (#[trigger] img.rels@[j]).off <= a < base + img.rels@[j].off + 8) by {
        assert(rel_in(img, j));
        let i = choose|i: int| 0 <= i < img.segs@.len() && #[trigger] rel_home(img, j, i);
        if i < k { assert(apart(img.segs@[i], img.segs@[k])); } else if k < i { assert(apart(img.segs@[k], img.segs@[i])); }
    }
    lemma_rel_none(img.rels@, base, a as int, file_byte(img.segs@[k], base, a as int), n);
}

/// Bytes the image holds are in place all through start-up, while the writable addresses are still the kernel's.
pub proof fn lemma_mid_code(img: Image, sym: u64, z: Fix, base: u64, s: MState, t: MState, n: nat)
    requires
        handed(img, base, s), mid(img, base, s, t, n), img_ok(img), rels_ok(img), n <= img.rels@.len(), holds(img, sym, z.bs), z.at == base + sym,
        z.ctx.code == code_of(img, base), forall|a: u64| #[trigger] t.wr.contains(a) ==> s.wr.contains(a),
    ensures code_in(z, t.mem, t.wr),
{
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] seg_holds(img.segs@[k], sym, z.bs);
    let g = img.segs@[k];
    assert(seg_loadable(g, 0));
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let a = #[trigger] pc(z, o);
        t.mem.dom().contains(a) && z.ctx.code.contains(a) && !t.wr.contains(a) && t.mem[a] == z.bs[o]
    } by {
        let a = pc(z, o);
        assert(a == base + sym + o);
        assert(seg_hit(g, base, a as int));
        assert(in_code(img, base, a));
        lemma_code_of(img, base, a);
        lemma_pages(g, base, a as int);
        lemma_ro(img, base, s, t, n, k, a);
        assert(g.data@[sym - g.vaddr + o] == z.bs[o]);
    }
}

/// Bytes outside the image are the same in `t` and `u`.
pub open spec fn off_same(img: Image, base: u64, t: MState, u: MState) -> bool {
    &&& u.mem.dom() == t.mem.dom()
    &&& forall|a: u64| t.mem.dom().contains(a) && off_image(img, base, a as int, 1) ==> #[trigger] u.mem[a] == t.mem[a]
}

pub open spec fn rel_word(img: Image, base: u64, j: int) -> u64 { wrap(base + img.rels@[j].addend) }

/// One relocation.
#[verifier::spinoff_prover]
proof fn lemma_mid_step(img: Image, base: u64, s: MState, t: MState, t2: MState, n: nat)
    requires
        handed(img, base, s), img_ok(img), rels_ok(img), mid(img, base, s, t, n), n < img.rels@.len(), t.wr == s.wr,
        t2.mem == put_bytes(t.mem, (base + img.rels@[n as int].off) as u64, 8, rel_word(img, base, n as int) as nat),
    ensures
        mid(img, base, s, t2, n + 1),
        mapped(t, (base + img.rels@[n as int].off) as u64, 8), writable(t, (base + img.rels@[n as int].off) as u64, 8),
        base + img.rels@[n as int].off + 8 <= u64::MAX, off_same(img, base, t, t2),
{
    let r = img.rels@[n as int];
    let pt = (base + r.off) as u64;
    let v = rel_word(img, base, n as int);
    assert(rel_in(img, n as int));
    let i = choose|i: int| 0 <= i < img.segs@.len() && #[trigger] rel_home(img, n as int, i);
    let h = img.segs@[i];
    assert(base + h.vaddr + h.memsz + 2 * PAGE <= two64());
    assert forall|j: int| 0 <= j < 8 implies t.mem.dom().contains(#[trigger] wrap(pt + j)) && t.wr.contains(wrap(pt + j)) by {
        let a = wrap(pt + j);
        assert(a == pt + j);
        assert(seg_hit(h, base, a as int));
        lemma_pages(h, base, a as int);
    }
    lemma_put_frame(t.mem, pt, 8, v as nat);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) implies
        t2.mem[a] == rel_byte(img.rels@, base, a as int, file_byte(img.segs@[k], base, a as int), n + 1) by {
        if pt <= a < pt + 8 {
            lemma_put_byte(t.mem, pt, 8, v as nat, a - pt);
        } else {
            assert(t2.mem[a] == t.mem[a]);
        }
    }
    assert forall|a: u64| s.mem.dom().contains(a) && elsewhere(img, base, s.gpr[4], a) implies #[trigger] t2.mem[a] == s.mem[a] by {
        if pt <= a < pt + 8 { assert(seg_hit(h, base, a as int)); }
        assert(t2.mem[a] == t.mem[a]);
    }
    assert forall|a: u64| t.mem.dom().contains(a) && off_image(img, base, a as int, 1) implies #[trigger] t2.mem[a] == t.mem[a] by {
        if pt <= a < pt + 8 { assert(seg_hit(h, base, a as int)); }
    }
}

/// Eight bytes of a segment that is not writable.
#[verifier::spinoff_prover]
proof fn lemma_file8(img: Image, base: u64, s: MState, t: MState, n: nat, k: int, o: int)
    requires
        handed(img, base, s), img_ok(img), rels_ok(img), mid(img, base, s, t, n), n <= img.rels@.len(),
        0 <= k < img.segs@.len(), !img.segs@[k].w, 0 <= o, o + 8 <= img.segs@[k].data@.len(), o + 8 <= img.segs@[k].memsz,
    ensures ({
        let a = base + img.segs@[k].vaddr + o;
        a + 8 <= u64::MAX && mapped(t, a as u64, 8) && le_bytes(t.mem, a as u64, 8) == le8(img.segs@[k].data@, o)
    }),
{
    hide(le8);
    hide(le_bytes);
    let g = img.segs@[k];
    assert(base + g.vaddr + g.memsz + 2 * PAGE <= two64());
    let a = (base + g.vaddr + o) as u64;
    assert forall|j: int| 0 <= j < 8 implies t.mem[(a + j) as u64] == #[trigger] g.data@[o + j] && t.mem.dom().contains((a + j) as u64) by {
        let x = (a + j) as u64;
        assert(seg_hit(g, base, x as int));
        lemma_ro(img, base, s, t, n, k, x);
    }
    assert forall|j: int| 0 <= j < 8 implies t.mem.dom().contains(#[trigger] wrap(a + j)) by {
        assert(wrap(a + j) == (a + j) as u64);
        assert(t.mem[(a + j) as u64] == g.data@[o + j]);
    }
    lemma_le8(t.mem, a, g.data@, o);
}

/// The two words of entry `n` that `rt_reloc` reads.
#[verifier::spinoff_prover]
proof fn lemma_entry(img: Image, base: u64, lo: u64, hi: u64, s: MState, t: MState, n: nat)
    requires handed(img, base, s), boots(img, lo, hi), mid(img, base, s, t, n), n < img.rels@.len(),
    ensures ({
        let a = base + lo + 24 * n;
        &&& base + hi <= u64::MAX && a + 24 <= base + hi
        &&& mapped(t, a as u64, 8) && mapped(t, (a + 16) as u64, 8)
        &&& le_bytes(t.mem, a as u64, 8) == img.rels@[n as int].off
        &&& le_bytes(t.mem, (a + 16) as u64, 8) == img.rels@[n as int].addend as int % two64()
    }),
{
    hide(mid);
    hide(mapped);
    hide(le_bytes);
    hide(le8);
    hide(rels_ok);
    hide(img_ok);
    let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] tab_in(img.segs@[k], img.rels@, lo, hi);
    let g = img.segs@[k];
    assert(base + g.vaddr + g.memsz + 2 * PAGE <= two64());
    let r = img.rels@[n as int];
    let o = lo - g.vaddr + 24 * n;
    lemma_file8(img, base, s, t, n, k, o);
    lemma_file8(img, base, s, t, n, k, o + 16);
}

// ---- rt_reloc ----

/// `t` is at the head of the loop with `n` entries done.
pub open spec fn at_head(z: Fix, img: Image, base: u64, lo: u64, hi: u64, s: MState, t: MState, n: nat) -> bool {
    &&& inside(z, t) && t.rip == pc(z, 0) && z.bs == reloc_code() && t.wr == s.wr
    &&& mid(img, base, s, t, n) && n <= img.rels@.len()
    &&& t.gpr[7] == base && t.gpr[6] == base + lo + 24 * n && t.gpr[2] == base + hi && base + hi <= u64::MAX
}

/// What the loop keeps besides.
pub open spec fn calm(img: Image, base: u64, t: MState, u: MState) -> bool {
    &&& off_same(img, base, t, u)
    &&& u.wr == t.wr && u.df == t.df && u.doitm == t.doitm && u.xmm == t.xmm
    &&& forall|j: int| 0 <= j < 16 && j != 0 && j != 1 && j != 6 ==> #[trigger] u.gpr[j] == t.gpr[j]
}

/// One turn of the loop.
#[verifier::spinoff_prover]
proof fn reloc_turn(z: Fix, img: Image, base: u64, lo: u64, hi: u64, s: MState, t: MState, n: nat) -> (r: (Tr, nat))
    requires handed(img, base, s), boots(img, lo, hi), at_head(z, img, base, lo, hi, s, t, n), n < img.rels@.len(),
    ensures ok(r.0), r.0.z == z, r.0.s0 == t, at_head(z, img, base, lo, hi, s, r.0.s, n + 1), calm(img, base, t, r.0.s),
{
    hide(dec0);
    hide(code_in);
    hide(reloc_code);
    hide(handed);
    hide(boots);
    hide(mid);
    hide(mapped);
    hide(writable);
    hide(le_bytes);
    hide(put_bytes);
    lemma_entry(img, base, lo, hi, s, t, n);
    let r = img.rels@[n as int];
    let a = (base + lo + 24 * n) as u64;
    reloc_dec(0x0);
    reloc_dec(0x3);
    reloc_dec(0x5);
    reloc_dec(0x8);
    reloc_dec(0xc);
    reloc_dec(0xf);
    reloc_dec(0x12);
    reloc_dec(0x15);
    reloc_dec(0x19);
    let t0 = x_start(z, t);
    let t1 = x_breq(t0, 0x0, Gpr::Rsi, Gpr::Rdx, 3, 0x16, 2, false, 5);
    assert(mapped(t1.s, a, 8) && mapped(t1.s, (a + 16) as u64, 8)) by { reveal(mapped); }
    let t2 = x_ldd(t1, 0x5, Gpr::Rax, Gpr::Rsi, 0, 3);
    assert(mapped(t2.s, (a + 16) as u64, 8)) by { reveal(mapped); }
    let t3 = x_ldd(t2, 0x8, Gpr::Rcx, Gpr::Rsi, 16, 4);
    let t4 = x_alu(t3, 0xc, Alu::Add, Gpr::Rax, rg(Gpr::Rdi), 3);
    let t5 = x_alu(t4, 0xf, Alu::Add, Gpr::Rcx, rg(Gpr::Rdi), 3);
    let pt = (base + r.off) as u64;
    let v = rel_word(img, base, n as int);
    let ghost_m = MState { mem: put_bytes(t.mem, pt, 8, v as nat), ..t };
    assert(boots(img, lo, hi) ==> img_ok(img) && rels_ok(img)) by { reveal(boots); }
    lemma_mid_step(img, base, s, t, ghost_m, n);
    assert(t5.s.gpr[0] == pt);
    assert(t5.s.gpr[1] == v);
    assert(mapped(t5.s, pt, 8) && writable(t5.s, pt, 8)) by { reveal(mapped); reveal(writable); }
    let t6 = x_std(t5, 0x12, Gpr::Rax, 0, Gpr::Rcx, 3);
    let t7 = x_alu(t6, 0x15, Alu::Add, Gpr::Rsi, Opnd::Imm(0x18), 4);
    let t8 = x_jmp(t7, 0x19, 0xffffffffffffffe5, 2, 0);
    assert(mid(img, base, s, t8.s, n + 1)) by { reveal(mid); }
    assert(inside(z, t8.s)) by { reveal(ok); }
    (t8, t8.m)
}

/// The loop from its head with `n` entries done to the return.
pub proof fn lemma_reloc(z: Fix, img: Image, base: u64, lo: u64, hi: u64, s: MState, t: MState, n: nat) -> (r: (Seq<Leak>, nat, MState))
    requires handed(img, base, s), boots(img, lo, hi), at_head(z, img, base, lo, hi, s, t, n), mapped(t, t.gpr[4], 8),
    ensures
        goes(z, t, after_ret(r.2), r.0, r.1), state_ok(r.2), calm(img, base, t, r.2), mid(img, base, s, r.2, img.rels@.len()),
    decreases img.rels@.len() - n,
{
    hide(dec0);
    hide(code_in);
    hide(reloc_code);
    hide(handed);
    hide(mid);
    hide(le_bytes);
    if n < img.rels@.len() {
        let (u, _) = reloc_turn(z, img, base, lo, hi, s, t, n);
        assert(mapped(u.s, u.s.gpr[4], 8)) by { reveal(mid); }
        x_done(u);
        let (tr, m, v) = lemma_reloc(z, img, base, lo, hi, s, u.s, n + 1);
        lemma_goes_trans(z, t, u.s, after_ret(v), u.tr, u.m, tr, m);
        (u.tr + tr, u.m + m, v)
    } else {
        reloc_dec(0x0);
        reloc_dec(0x3);
        reloc_dec(0x1b);
        assert(t.gpr[6] == t.gpr[2]) by {
            let k = choose|k: int| 0 <= k < img.segs@.len() && #[trigger] tab_in(img.segs@[k], img.rels@, lo, hi);
        }
        let t0 = x_start(z, t);
        let t1 = x_breq(t0, 0x0, Gpr::Rsi, Gpr::Rdx, 3, 0x16, 2, true, 0x1b);
        x_ret(t1, 0x1b, 1);
        assert(mid(img, base, s, t1.s, n)) by { reveal(mid); }
        assert(inside(z, t1.s)) by { reveal(ok); }
        (t1.tr + seq![p(z.at, 0x1b), vt0(), Leak::Rd(t1.s.gpr[4], 8)], t1.m + 1, t1.s)
    }
}

} // verus!
