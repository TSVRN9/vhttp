//! Constants of the image in `tv` (docs/x86/design.md §8): a read-only word of the loaded image is a region of the list `gs`
//! whose value is known (`RLen::Rom`), so a load of it is a constant, or the load base plus one for a slot that a relocation fills
//! (a GOT slot, a pointer in a table). `roms` picks the words the code may read; nothing it picks is trusted, `rom_x` reads each
//! out of the image and refuses a word that is writable or that a relocation overlaps in part.
use crate::abi::Layout;
use crate::decode::decode;
use crate::elf::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_img::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{n_ok, own};
#[cfg(verus_keep_ghost)]
use crate::tv_term::bmod;
use vstd::prelude::*;

verus! {

/// The region of the read-only word: `w` bytes at image offset `at`.
pub open spec fn rom_rg(at: u64, w: u8, v: u64, rel: bool) -> Rg { Rg { arg: 0, p: 16, len: RLen::Rom { at, v, rel }, w, x: false } }

/// `base + a`, for `a` in the word, is in segment `g`, which holds it for good, with file byte `d`.
pub open spec fn ro_byte(img: Image, a: int, d: u8) -> bool {
    exists|k: int| 0 <= k < img.segs@.len() && {
        let g = #[trigger] img.segs@[k];
        seg_hit(g, 0, a) && !stays_w(img, 0, g, a) && file_byte(g, 0, a) == d
    }
}

/// No relocation touches the word, which is `v` in the file.
pub open spec fn plain(img: Image, at: u64, w: u8, v: u64) -> bool {
    last_rel(img.rels@, -1, at, w) && forall|j: int| 0 <= j < w ==> #[trigger] file_at(img, at + j) == byte_of(v as int, j)
}

/// The last relocation that touches the word makes it `base + v`.
pub open spec fn moved(img: Image, at: u64, w: u8, v: u64) -> bool {
    exists|i: int| 0 <= i < img.rels@.len() && #[trigger] last_rel(img.rels@, i, at, w) && img.rels@[i].off == at && v == wrap(img.rels@[i].addend as int)
}

/// What the image says of the word. An executable at fixed addresses has load base 0, so that a word of it is also `base` and that word.
pub open spec fn rom_at(img: Image, at: u64, w: u8, v: u64, rel: bool) -> bool {
    &&& n_ok(w) && at + w <= u64::MAX
    &&& forall|j: int| 0 <= j < w ==> ro_byte(img, at + j, #[trigger] file_at(img, at + j))
    &&& if rel { w == 8 && (moved(img, at, w, v) || img.fixed && plain(img, at, w, v)) } else { plain(img, at, w, v) }
}

/// The file's byte at `a`, of the first segment there.
pub open spec fn file_at(img: Image, a: int) -> u8 { choose|d: u8| ro_byte(img, a, d) }

/// No relocation after the `i`-th touches the word.
pub open spec fn last_rel(rels: Seq<Rel>, i: int, at: u64, w: u8) -> bool {
    forall|j: int| i < j < rels.len() ==> (#[trigger] rels[j]).off + 8 <= at || at + w <= rels[j].off
}

// ---- what a loaded image gives ----

proof fn lemma_byte_of(v: int, j: int)
    requires 0 <= v, 0 <= j,
    ensures byte_of(v, j) == byte_of(v / 0x100, j - 1) || j == 0,
{
}

/// The bytes of `v` are `v`, up to the width.
proof fn lemma_le_of(m: Map<u64, u8>, a: u64, n: nat, v: int)
    requires 0 <= v, forall|j: int| 0 <= j < n ==> m[#[trigger] wrap(a + j)] == byte_of(v, j),
    ensures n == 1 ==> le_bytes(m, a, n) == v % 0x100, n == 2 ==> le_bytes(m, a, n) == v % 0x1_0000,
        n == 4 ==> le_bytes(m, a, n) == v % 0x1_0000_0000, n == 8 ==> le_bytes(m, a, n) == v % 0x1_0000_0000_0000_0000,
        n <= 8 ==> le_bytes(m, a, n) == v % p256(n),
    decreases n,
{
    reveal_with_fuel(p256, 9);
    if n > 0 {
        assert(wrap(a + 0) == a);
        assert forall|j: int| 0 <= j < n - 1 implies m[#[trigger] wrap(wrap(a + 1) + j)] == byte_of(v / 0x100, j) by {
            assert(wrap(wrap(a + 1) + j) == wrap(a + (j + 1)));
            assert(byte_of(v, j + 1) == byte_of(v / 0x100, j));
        }
        lemma_le_of(m, wrap(a + 1), (n - 1) as nat, v / 0x100);
        let p = p256((n - 1) as nat);
        lemma_p256((n - 1) as nat);
        assert(p256(n) == 0x100 * p);
        assert(v % (0x100 * p) == 0x100 * ((v / 0x100) % p) + v % 0x100) by {
            vstd::arithmetic::div_mod::lemma_breakdown(v, 0x100, p);
        }
    }
}

spec fn p256(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 0x100 * p256((n - 1) as nat) }
}

proof fn lemma_p256(n: nat)
    ensures p256(n) > 0,
    decreases n,
{
    if n > 0 { lemma_p256((n - 1) as nat); }
}

/// After the last relocation that touches the word, the rest change nothing.
proof fn lemma_rel_last(rels: Seq<Rel>, base: u64, at: u64, w: u8, a: int, d: u8, i: int, n: nat)
    requires i < n <= rels.len(), last_rel(rels, i, at, w), base + at <= a < base + at + w, i >= -1,
    ensures rel_byte(rels, base, a, d, n) == if i < 0 { d } else { rel_byte(rels, base, a, d, (i + 1) as nat) },
    decreases n,
{
    if n > i + 1 {
        assert(rels[n - 1].off + 8 <= at || at + w <= rels[n - 1].off);
        lemma_rel_last(rels, base, at, w, a, d, i, (n - 1) as nat);
    }
}

/// **The word is in place** in every state the image is loaded in, and in none is it writable.
#[verifier::spinoff_prover]
pub proof fn lemma_rom(img: Image, at: u64, w: u8, v: u64, rel: bool, lay: Layout, s: MState)
    requires rom_at(img, at, w, v, rel), loaded(img, lay.base, s),
    ensures rom_ok(at, v, rel, w, lay, s),
{
    hide(byte_of);
    let base = lay.base;
    let reloc = rel && moved(img, at, w, v);
    let i = if reloc {
        choose|i: int| 0 <= i < img.rels@.len() && #[trigger] last_rel(img.rels@, i, at, w) && img.rels@[i].off == at && v == wrap(img.rels@[i].addend as int)
    } else { -1 };
    let x: int = if reloc { (base + img.rels@[i].addend) % two64() } else { v as int };
    assert(0 <= x);
    assert forall|j: int| 0 <= j < w implies {
        let a = #[trigger] wrap(base + at + j);
        a == base + at + j && s.mem.dom().contains(a) && !s.wr.contains(a) && s.mem[a] == byte_of(x, j)
    } by {
        let d = file_at(img, at + j);
        assert(ro_byte(img, at + j, d));
        let k = choose|k: int| 0 <= k < img.segs@.len() && {
            let g = #[trigger] img.segs@[k];
            seg_hit(g, 0, at + j) && !stays_w(img, 0, g, at + j) && file_byte(g, 0, at + j) == d
        };
        let g = img.segs@[k];
        assert(seg_loadable(g, base));
        let a = (base + at + j) as u64;
        assert(wrap(base + at + j) == a);
        assert(seg_hit(g, base, a as int));
        assert(!stays_w(img, base, g, a as int));
        assert(file_byte(g, base, a as int) == d);
        lemma_rel_last(img.rels@, base, at, w, a as int, d, i, img.rels@.len());
        assert(s.mem[a] == rel_byte(img.rels@, base, a as int, d, img.rels@.len()));
        if reloc {
            let r = img.rels@[i];
            assert(img.rels@.len() > i);
            assert(a - (base + r.off) == j);
        }
    }
    assert(base + at + w <= 0x1_0000_0000_0000_0000) by { let a = wrap(base + at + (w - 1)); assert(a == base + at + (w - 1)); }
    lemma_wrap_small(base + at);
    assert forall|j: int| 0 <= j < w implies s.mem[#[trigger] wrap(wrap(base + at) + j)] == byte_of(x, j) by {
        assert(wrap(base + at + j) == wrap(wrap(base + at) + j));
    }
    lemma_le_of(s.mem, wrap(base + at), w as nat, x);
    if rel && !reloc {
        assert(base == 0);
        lemma_v_small(img, at, w, v);
    } else if rel {
        assert(wrap(base + v) as int == x) by {
            let c = img.rels@[i].addend as int;
            assert(v == wrap(c));
            vstd::arithmetic::div_mod::lemma_add_mod_noop_right(base as int, c, two64());
        }
    } else {
        lemma_v_small(img, at, w, v);
    }
}

proof fn lemma_wrap_small(x: int)
    requires 0 <= x < 0x1_0000_0000_0000_0000,
    ensures wrap(x) == x,
{
}

/// Nothing is claimed of a value too wide for the word: `rom_ok` reads it modulo the width.
proof fn lemma_v_small(img: Image, at: u64, w: u8, v: u64)
    ensures n_ok(w) ==> v as int % bmod(w) as int == v as nat % bmod(w),
{
}

// ---- reading a word out of the image ----

/// The byte at image offset `a`, if a segment holds it for good.
fn ro_x(img: &Image, a: u64) -> (r: Option<u8>)
    requires a < u64::MAX,
    ensures r matches Some(d) ==> ro_byte(*img, a as int, d),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.vaddr <= a && a - g.vaddr < g.memsz && (!g.w || (img.relro_lo <= a && a < img.relro_hi)) {
            let o = a - g.vaddr;
            let d = if o < g.data.len() as u64 { g.data[o as usize] } else { 0 };
            proof {
                assert(seg_hit(img.segs@[k as int], 0, a as int));
                assert(file_byte(img.segs@[k as int], 0, a as int) == d);
            }
            return Some(d);
        }
        k += 1;
    }
    None
}

/// Two segments do not give one address two bytes.
proof fn lemma_one_byte(img: Image, a: int, d: u8)
    requires ro_byte(img, a, d),
    ensures ro_byte(img, a, file_at(img, a)),
{
}

/// The word's file bytes, low first, and that they are for good. `None` too if two segments claim the address.
fn word_x(img: &Image, at: u64, w: u8) -> (r: Option<u64>)
    requires n_ok(w), at + w < u64::MAX, segs_apart(*img),
    ensures r matches Some(v) ==> forall|j: int| 0 <= j < w ==> ro_byte(*img, at + j, #[trigger] file_at(*img, at + j)) && file_at(*img, at + j) == byte_of(v as int, j),
{
    let mut v: u64 = 0;
    let mut k: u8 = w;
    proof { reveal_with_fuel(p256, 9); }
    while k > 0
        invariant
            n_ok(w), k <= w, at + w < u64::MAX, segs_apart(*img), v < p256((w - k) as nat), w - k <= 8,
            forall|j: int| k <= j < w ==> ro_byte(*img, at + j, #[trigger] file_at(*img, at + j)) && file_at(*img, at + j) == byte_of(v as int, j - k),
        decreases k,
    {
        let ghost (v0, k0) = (v, k);
        k = k - 1;
        let d = match ro_x(img, at + k as u64) { Some(d) => d, None => return None };
        proof {
            reveal_with_fuel(p256, 9);
            assert(p256((w - k0) as nat) * 0x100 == p256((w - k) as nat));
        }
        v = v * 0x100 + d as u64;
        proof {
            lemma_segs_one(*img, at + k, d);
            assert(v as int / 0x100 == v0 && v as int % 0x100 == d);
            assert forall|j: int| k <= j < w implies ro_byte(*img, at + j, #[trigger] file_at(*img, at + j)) && file_at(*img, at + j) == byte_of(v as int, j - k) by {
                if j > k { assert(byte_of(v as int, j - k) == byte_of(v0 as int, j - k0)); }
            }
        }
    }
    Some(v)
}

pub open spec fn segs_apart(img: Image) -> bool {
    forall|j: int, k: int| 0 <= j < k < img.segs@.len() ==> crate::mem_img::apart(#[trigger] img.segs@[j], #[trigger] img.segs@[k])
}

proof fn lemma_segs_one(img: Image, a: int, d: u8)
    requires segs_apart(img), ro_byte(img, a, d),
    ensures file_at(img, a) == d, ro_byte(img, a, file_at(img, a)),
{
    let e = file_at(img, a);
    assert(ro_byte(img, a, e));
    let j = choose|k: int| 0 <= k < img.segs@.len() && { let g = #[trigger] img.segs@[k]; seg_hit(g, 0, a) && !stays_w(img, 0, g, a) && file_byte(g, 0, a) == d };
    let k = choose|k: int| 0 <= k < img.segs@.len() && { let g = #[trigger] img.segs@[k]; seg_hit(g, 0, a) && !stays_w(img, 0, g, a) && file_byte(g, 0, a) == e };
    if j < k { assert(crate::mem_img::apart(img.segs@[j], img.segs@[k])); }
    if k < j { assert(crate::mem_img::apart(img.segs@[k], img.segs@[j])); }
}

/// The last relocation that touches the word; `None` if there is none.
fn last_x(img: &Image, at: u64, w: u8) -> (r: Option<usize>)
    requires at + w < u64::MAX,
    ensures
        r matches Some(i) ==> i < img.rels@.len() && last_rel(img.rels@, i as int, at, w),
        r is None ==> last_rel(img.rels@, -1, at, w),
{
    let mut i: usize = img.rels.len();
    while i > 0
        invariant i <= img.rels@.len(), at + w < u64::MAX, last_rel(img.rels@, i - 1, at, w),
        decreases i,
    {
        let off = img.rels[i - 1].off;
        let below = off <= at && at - off >= 8;
        let above = at + w as u64 <= off;
        if !below && !above { return Some(i - 1); }
        i -= 1;
    }
    None
}

/// Whether `a` is in an executable segment. A choice of `rom_x`, so nothing is said of it.
fn in_code(img: &Image, a: u64) -> bool {
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.x && g.vaddr <= a && a - g.vaddr < g.memsz { return true; }
        k += 1;
    }
    false
}

/// The word, if the image fixes it.
pub fn rom_x(img: &Image, at: u64, w: u8) -> (r: Option<Rg>)
    requires segs_apart(*img),
    ensures r matches Some(g) ==> g.w == w && exists|v: u64, rel: bool| g == #[trigger] rom_rg(at, w, v, rel) && rom_at(*img, at, w, v, rel),
{
    if !(w == 1 || w == 2 || w == 4 || w == 8) || at >= u64::MAX - 8 { return None; }
    let v = match word_x(img, at, w) { Some(v) => v, None => return None };
    match last_x(img, at, w) {
        None => {
            // the address of code in an executable at fixed addresses: a branch through the word wants it as one
            let rel = w == 8 && img.fixed && in_code(img, v);
            proof { assert(plain(*img, at, w, v)); assert(rom_at(*img, at, w, v, rel)); assert(rom_rg(at, w, v, rel).w == w); }
            Some(Rg { arg: 0, p: 16, len: RLen::Rom { at, v, rel }, w, x: false })
        },
        Some(i) => {
            let r = &img.rels[i];
            if w != 8 || r.off != at { return None; }
            let c = crate::tv_step_opnd::i2u(r.addend);
            proof { assert(last_rel(img.rels@, i as int, at, w)); assert(moved(*img, at, w, c)); assert(rom_at(*img, at, w, c, true)); assert(rom_rg(at, w, c, true).w == w); }
            Some(Rg { arg: 0, p: 16, len: RLen::Rom { at, v: c, rel: true }, w, x: false })
        },
    }
}

/// Every region of `gs` from `n` on is a word of the image.
pub open spec fn all_rom(img: Image, gs: Seq<Rg>, n: int) -> bool {
    forall|k: int| n <= k < gs.len() ==> exists|at: u64, w: u8, v: u64, rel: bool| #[trigger] gs[k] == #[trigger] rom_rg(at, w, v, rel) && rom_at(img, at, w, v, rel)
}

/// Adding words of the image to the regions keeps them right, and says nothing new of what the call may write.
pub proof fn lemma_roms(img: Image, gs: Seq<Rg>, all: Seq<Rg>, lay: Layout, s: MState)
    requires all_rom(img, all, gs.len() as int), gs.len() <= all.len(), all.take(gs.len() as int) == gs, rgs_ok(gs, lay, s), loaded(img, lay.base, s),
    ensures rgs_ok(all, lay, s),
{
    hide(loaded);
    hide(rom_at);
    assert forall|k: int| 0 <= k < all.len() implies rg_ok(#[trigger] all[k], lay, s) by {
        if k < gs.len() { assert(all.take(gs.len() as int)[k] == all[k]); assert(rg_ok(gs[k], lay, s)); } else {
            let (at, w, v, rel) = choose|at: u64, w: u8, v: u64, rel: bool| #[trigger] all[k] == #[trigger] rom_rg(at, w, v, rel) && rom_at(img, at, w, v, rel);
            lemma_rom(img, at, w, v, rel, lay, s);
        }
    }
    assert(crate::tv_mem::apart(all, s)) by {
        assert forall|j: int, k: int, a: u64| 0 <= j < all.len() && 0 <= k < all.len() && j != k && (#[trigger] all[k]).x && #[trigger] rg_has(all[k], s, a)
            implies !rg_has(#[trigger] all[j], s, a) by {
            assert(k < gs.len());
            assert(all.take(gs.len() as int)[k] == all[k]);
            if j < gs.len() { assert(all.take(gs.len() as int)[j] == all[j]); assert(gs[j] == all[j] && gs[k] == all[k]); } else {
                let (at, w, v, rel) = choose|at: u64, w: u8, v: u64, rel: bool| #[trigger] all[j] == #[trigger] rom_rg(at, w, v, rel) && rom_at(img, at, w, v, rel);
                assert(rg_len(all[j], s) == 0);
            }
        }
    }
}

pub proof fn lemma_roms_x(img: Image, gs: Seq<Rg>, all: Seq<Rg>, s: MState)
    requires all_rom(img, all, gs.len() as int), gs.len() <= all.len(), all.take(gs.len() as int) == gs,
    ensures forall|a: u64| #[trigger] xset(all, s, a) == xset(gs, s, a),
{
    hide(rom_at);
    assert forall|a: u64| #[trigger] xset(all, s, a) == xset(gs, s, a) by {
        if xset(all, s, a) {
            let k = choose|k: int| 0 <= k < all.len() && (#[trigger] all[k]).x && rg_has(all[k], s, a);
            assert(k < gs.len());
            assert(all.take(gs.len() as int)[k] == all[k]);
            assert(gs[k].x);
        }
        if xset(gs, s, a) {
            let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], s, a);
            assert(all.take(gs.len() as int)[k] == all[k]);
            assert(all[k].x);
        }
    }
}

// ---- which words ----

/// `gs` is `g0` and words of the image after it.
#[verifier::opaque]
pub open spec fn grown(img: Image, g0: Seq<Rg>, gs: Seq<Rg>) -> bool {
    all_rom(img, gs, g0.len() as int) && g0.len() <= gs.len() && gs.take(g0.len() as int) == g0
}

/// Adds the word if the image has it and the list does not; its value.
fn add_rom(img: &Image, gs: &mut Vec<Rg>, at: u64, w: u8, Ghost(g0): Ghost<Seq<Rg>>) -> (r: Option<u64>)
    requires segs_apart(*img), grown(*img, g0, old(gs)@),
    ensures grown(*img, g0, final(gs)@),
{
    hide(rom_at);
    let mut k: usize = 0;
    while k < gs.len()
        invariant grown(*img, g0, gs@),
        decreases gs@.len() - k,
    {
        if let RLen::Rom { at: a, v, .. } = gs[k].len { if a == at && gs[k].w == w { return Some(v); } }
        k += 1;
    }
    let g = match rom_x(img, at, w) { Some(g) => g, None => return None };
    let ghost g1 = gs@;
    gs.push(g);
    proof {
        reveal(grown);
        assert(gs@.take(g0.len() as int) =~= g1.take(g0.len() as int));
        assert forall|k: int| g0.len() <= k < gs@.len() implies exists|at: u64, w: u8, v: u64, rel: bool| #[trigger] gs@[k] == #[trigger] rom_rg(at, w, v, rel) && rom_at(*img, at, w, v, rel) by {
            if k < g1.len() { assert(g1[k] == gs@[k]); } else { assert(gs@[k] == g); }
        }
    }
    match g.len { RLen::Rom { v, .. } => Some(v), _ => None }
}

/// The word at `at` once more, as `base + v`: an executable at fixed addresses has base 0 (`tv_base0`).
fn add_twin(img: &Image, gs: &mut Vec<Rg>, at: u64, Ghost(g0): Ghost<Seq<Rg>>)
    requires segs_apart(*img), grown(*img, g0, old(gs)@),
    ensures grown(*img, g0, final(gs)@),
{
    hide(rom_at);
    if !img.fixed { return; }
    let Some(g) = rom_x(img, at, 8) else { return };
    let v = match g.len { RLen::Rom { v, rel: false, .. } => v, _ => return };
    let ghost g1 = gs@;
    gs.push(Rg { arg: 0, p: 16, len: RLen::Rom { at, v, rel: true }, w: 8, x: false });
    proof {
        reveal(grown);
        reveal(rom_at);
        assert(gs@.take(g0.len() as int) =~= g1.take(g0.len() as int));
        let (v1, r1) = choose|v1: u64, r1: bool| g == #[trigger] rom_rg(at, 8, v1, r1) && rom_at(*img, at, 8, v1, r1);
        assert(rom_rg(at, 8, v1, r1).len == g.len);
        assert(rom_at(*img, at, 8, v, true) && gs@.last() == rom_rg(at, 8, v, true));
        assert forall|k: int| g0.len() <= k < gs@.len() implies exists|at: u64, w: u8, v: u64, rel: bool| #[trigger] gs@[k] == #[trigger] rom_rg(at, w, v, rel) && rom_at(*img, at, w, v, rel) by {
            if k < g1.len() { assert(g1[k] == gs@[k]); }
        }
    }
}

/// A jump table has at most this many entries read.
pub const TABLE: u64 = 256;

/// 32-bit entries from `at` on, as long as they lead back into the code.
fn add_table(img: &Image, gs: &mut Vec<Rg>, at: u64, sym: u64, len: u64, Ghost(g0): Ghost<Seq<Rg>>)
    requires segs_apart(*img), grown(*img, g0, old(gs)@),
    ensures grown(*img, g0, final(gs)@),
{
    let mut k: u64 = 0;
    while k < TABLE
        invariant segs_apart(*img), grown(*img, g0, gs@), k <= TABLE,
        decreases TABLE - k,
    {
        let v = match add_rom(img, gs, at.wrapping_add(4 * k), 4, Ghost(g0)) { Some(v) => v, None => return };
        let t = at.wrapping_add(if v < 0x8000_0000 { v } else { v.wrapping_add(0xffff_ffff_0000_0000) });
        if t < sym || t - sym >= len { return; }
        k += 1;
    }
}

/// How many eight-byte words are read from the address of a LEA on, for the callees that get it as a pointer.
pub const WORDS: u64 = 32;

fn add_words(img: &Image, gs: &mut Vec<Rg>, at: u64, Ghost(g0): Ghost<Seq<Rg>>)
    requires segs_apart(*img), grown(*img, g0, old(gs)@),
    ensures grown(*img, g0, final(gs)@),
{
    let mut k: u64 = 0;
    while k < WORDS
        invariant segs_apart(*img), grown(*img, g0, gs@), k <= WORDS,
        decreases WORDS - k,
    {
        if add_rom(img, gs, at.wrapping_add(8 * k), 8, Ghost(g0)).is_none() { return; }
        k += 1;
    }
}

fn wbytes(w: Width) -> u8 { match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 } }

/// An instruction's memory operand and its width; 0 for LEA's address, which reads nothing.
pub fn mem_of(i: &Instr) -> Option<(Mem, u8)> {
    match *i {
        Instr::Mov { w, src: Opnd::Mem(mm), .. } | Instr::Alu { w, src: Opnd::Mem(mm), .. } | Instr::Alu { w, dst: Opnd::Mem(mm), .. } => Some((mm, wbytes(w))),
        Instr::Movx { src_w, src: Opnd::Mem(mm), .. } => Some((mm, wbytes(src_w))),
        Instr::Call { t: Target::Ind(Opnd::Mem(mm)) } | Instr::Jmp { t: Target::Ind(Opnd::Mem(mm)) } => Some((mm, 8)),
        Instr::Sse { src: Opnd::Mem(mm), .. } => Some((mm, 16)),
        Instr::Lea { m: mm, .. } => Some((mm, 0)),
        _ => None,
    }
}

/// Adds to `gs` the words `code`, at image offset `sym`, may read: the RIP-relative operands, and from the address of each
/// RIP-relative LEA on, the entries of a jump table and `WORDS` words; where a base and an index register are read, also as many elements from the last such
/// address.
pub fn roms(img: &Image, code: &Vec<u8>, sym: u64, gs: &mut Vec<Rg>)
    requires segs_apart(*img),
    ensures grown(*img, old(gs)@, final(gs)@),
{
    hide(crate::decode::dec);
    hide(segs_apart);
    let ghost g0 = gs@;
    let mut o: usize = 0;
    let len = code.len();
    let mut tabs: Vec<u64> = Vec::new();
    proof { reveal(grown); assert(gs@.take(g0.len() as int) =~= g0); }
    while o < len
        invariant len == code@.len(), segs_apart(*img), grown(*img, g0, gs@), g0 == old(gs)@, o <= len,
        decreases len - o,
    {
        let end = if len - o > 15 { o + 15 } else { len };
        let bs = vstd::slice::slice_subrange(code.as_slice(), o, end);
        let pc = sym.wrapping_add(o as u64);
        let (i, l) = match decode(bs, pc) { Some(x) => x, None => return };
        if l == 0 || l > len - o { return; }
        if let Some((mm, w)) = mem_of(&i) {
            if mm.rip {
                let at = pc.wrapping_add(l as u64).wrapping_add(crate::tv_step_opnd::i2u(mm.disp));
                if w == 0 {
                    add_table(img, gs, at, sym, len as u64, Ghost(g0));
                    add_words(img, gs, at, Ghost(g0));
                    if tabs.len() < 64 { tabs.push(at); }
                } else {
                    let _ = add_rom(img, gs, at, if w == 16 { 8 } else { w }, Ghost(g0));
                    if w == 16 { let _ = add_rom(img, gs, at.wrapping_add(8), 8, Ghost(g0)); add_twin(img, gs, at, Ghost(g0)); }
                }
            } else if (w == 1 || w == 2 || w == 4 || w == 8) && mm.base.is_some() && mm.index.is_some() && tabs.len() > 0 {
                let mut k: u64 = 0;
                let at = tabs[tabs.len() - 1].wrapping_add(crate::tv_step_opnd::i2u(mm.disp));
                while k < TABLE
                    invariant segs_apart(*img), grown(*img, g0, gs@), k <= TABLE,
                    decreases TABLE - k,
                {
                    if add_rom(img, gs, at.wrapping_add(k.wrapping_mul(mm.scale as u64)), w, Ghost(g0)).is_none() { break; }
                    k += 1;
                }
            }
        }
        o += l;
    }
}

} // verus!
