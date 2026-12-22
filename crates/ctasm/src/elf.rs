//! The executable image (docs/design/ct-asm.md §5.1): `elf_image` relates an ELF64 file to its loadable segments,
//! function symbols, dynamic relocations and RELRO range (ELF gABI, x86-64 psABI §4.4); `loaded` is the memory the
//! loader maps at base `b` (P-OS 2), RELATIVE relocations applied. `v0_path` reads a v0 symbol name's path (the
//! Rust v0 mangling grammar's `N`, `C` and `I` productions, crate disambiguators dropped). Trusted specs (premise v);
//! `read_elf` is verified against them (`elf_image`: the gABI's ELF64 header, program headers and section headers).
#[cfg(verus_keep_ghost)]
pub use crate::elf_v0::v0_path;
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
use vstd::prelude::*;

verus! {

pub struct Seg { pub vaddr: u64, pub data: Vec<u8>, pub memsz: u64, pub r: bool, pub w: bool, pub x: bool }

/// A `.symtab` entry of type `STT_FUNC` (and defined, `st_shndx != SHN_UNDEF`): its name bytes as stored (mangled),
/// value, size, `STB_GLOBAL`, `STV_DEFAULT`.
pub struct Sym { pub name: Vec<u8>, pub value: u64, pub size: u64, pub global: bool, pub default_vis: bool }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RelKind { Relative, GlobDat, JumpSlot, Irelative }

/// A `.rela.dyn`/`.rela.plt` entry: the slot's vaddr, its kind, the symbol name (empty for RELATIVE) and the addend.
pub struct Rel { pub off: u64, pub kind: RelKind, pub sym: Vec<u8>, pub addend: i64 }

pub struct Image { pub segs: Vec<Seg>, pub syms: Vec<Sym>, pub rels: Vec<Rel>, pub relro_lo: u64, pub relro_hi: u64 }

// ---- views (the Vec fields as sequences) ----

pub struct SegV { pub vaddr: u64, pub data: Seq<u8>, pub memsz: u64, pub r: bool, pub w: bool, pub x: bool }
pub struct SymV { pub name: Seq<u8>, pub value: u64, pub size: u64, pub global: bool, pub default_vis: bool }
pub struct RelV { pub off: u64, pub kind: RelKind, pub sym: Seq<u8>, pub addend: i64 }

pub open spec fn seg_v(s: Seg) -> SegV { SegV { vaddr: s.vaddr, data: s.data@, memsz: s.memsz, r: s.r, w: s.w, x: s.x } }
pub open spec fn sym_v(s: Sym) -> SymV { SymV { name: s.name@, value: s.value, size: s.size, global: s.global, default_vis: s.default_vis } }
pub open spec fn rel_v(r: Rel) -> RelV { RelV { off: r.off, kind: r.kind, sym: r.sym@, addend: r.addend } }
pub open spec fn segs_v(v: Seq<Seg>) -> Seq<SegV> { v.map_values(|s: Seg| seg_v(s)) }
pub open spec fn syms_v(v: Seq<Sym>) -> Seq<SymV> { v.map_values(|s: Sym| sym_v(s)) }
pub open spec fn rels_v(v: Seq<Rel>) -> Seq<RelV> { v.map_values(|s: Rel| rel_v(s)) }

// ---- little-endian fields ----

pub open spec fn le2(b: Seq<u8>, o: int) -> int { b[o] as int + 0x100 * b[o + 1] as int }
pub open spec fn le4(b: Seq<u8>, o: int) -> int { le2(b, o) + 0x1_0000 * le2(b, o + 2) }
pub open spec fn le8(b: Seq<u8>, o: int) -> int { le4(b, o) + 0x1_0000_0000 * le4(b, o + 4) }

pub open spec fn two64() -> int { 0x1_0000_0000_0000_0000 }

// ---- file header (gABI "ELF Header", x86-64 psABI §4.1) ----

/// ELF64 (EI_CLASS 2), little-endian (EI_DATA 1), EV_CURRENT, `ET_DYN` (3), `EM_X86_64` (62), 64-byte header,
/// 56-byte program headers, 64-byte section headers, both tables inside the file.
pub open spec fn hdr_ok(b: Seq<u8>) -> bool {
    &&& b.len() >= 64
    &&& b[0] == 0x7fu8 && b[1] == 0x45u8 && b[2] == 0x4cu8 && b[3] == 0x46u8 && b[4] == 2u8 && b[5] == 1u8 && b[6] == 1u8
    &&& le2(b, 16) == 3 && le2(b, 18) == 62 && le4(b, 20) == 1
    &&& le2(b, 52) == 64 && le2(b, 54) == 56 && le2(b, 58) == 64
    &&& le8(b, 32) + 56 * le2(b, 56) <= b.len()
    &&& le8(b, 40) + 64 * le2(b, 60) <= b.len()
}

pub open spec fn phoff(b: Seq<u8>) -> int { le8(b, 32) }
pub open spec fn phnum(b: Seq<u8>) -> int { le2(b, 56) }
pub open spec fn shoff(b: Seq<u8>) -> int { le8(b, 40) }
pub open spec fn shnum(b: Seq<u8>) -> int { le2(b, 60) }

// ---- program headers (Elf64_Phdr) ----

pub open spec fn ph_at(b: Seq<u8>, i: int) -> int { phoff(b) + 56 * i }
pub open spec fn ph_type(b: Seq<u8>, i: int) -> u32 { le4(b, ph_at(b, i)) as u32 }
pub open spec fn ph_flags(b: Seq<u8>, i: int) -> u32 { le4(b, ph_at(b, i) + 4) as u32 }
pub open spec fn ph_off(b: Seq<u8>, i: int) -> int { le8(b, ph_at(b, i) + 8) }
pub open spec fn ph_vaddr(b: Seq<u8>, i: int) -> int { le8(b, ph_at(b, i) + 16) }
pub open spec fn ph_filesz(b: Seq<u8>, i: int) -> int { le8(b, ph_at(b, i) + 32) }
pub open spec fn ph_memsz(b: Seq<u8>, i: int) -> int { le8(b, ph_at(b, i) + 40) }

pub const PT_LOAD: u32 = 1;
pub const PT_GNU_RELRO: u32 = 0x6474e552;

/// A `PT_LOAD` header's file bytes are in the file, fit its memory size, and its memory range does not wrap; so does
/// a `PT_GNU_RELRO`'s range.
pub open spec fn ph_ok(b: Seq<u8>, i: int) -> bool {
    &&& ph_type(b, i) == PT_LOAD ==> {
        &&& ph_off(b, i) + ph_filesz(b, i) <= b.len() && ph_filesz(b, i) <= ph_memsz(b, i)
        &&& ph_vaddr(b, i) + ph_memsz(b, i) <= two64()
    }
    &&& ph_type(b, i) == PT_GNU_RELRO ==> ph_vaddr(b, i) + ph_memsz(b, i) <= two64()
}

pub open spec fn seg_of(b: Seq<u8>, i: int) -> SegV {
    SegV {
        vaddr: ph_vaddr(b, i) as u64,
        data: b.subrange(ph_off(b, i), ph_off(b, i) + ph_filesz(b, i)),
        memsz: ph_memsz(b, i) as u64,
        r: (ph_flags(b, i) & 4u32) != 0u32,
        w: (ph_flags(b, i) & 2u32) != 0u32,
        x: (ph_flags(b, i) & 1u32) != 0u32,
    }
}

/// The `PT_LOAD` segments among the first `n` program headers, in table order.
pub open spec fn load_segs(b: Seq<u8>, n: nat) -> Seq<SegV>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let p = load_segs(b, (n - 1) as nat);
        if ph_type(b, (n - 1) as int) == PT_LOAD { p.push(seg_of(b, (n - 1) as int)) } else { p }
    }
}

/// How many `PT_GNU_RELRO` headers are among the first `n`, and the last one's range.
pub open spec fn relro_cnt(b: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        relro_cnt(b, (n - 1) as nat) + if ph_type(b, (n - 1) as int) == PT_GNU_RELRO { 1nat } else { 0nat }
    }
}

pub open spec fn relro_lo(b: Seq<u8>, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else if ph_type(b, (n - 1) as int) == PT_GNU_RELRO { ph_vaddr(b, (n - 1) as int) } else { relro_lo(b, (n - 1) as nat) }
}

pub open spec fn relro_hi(b: Seq<u8>, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else if ph_type(b, (n - 1) as int) == PT_GNU_RELRO {
        ph_vaddr(b, (n - 1) as int) + ph_memsz(b, (n - 1) as int)
    } else { relro_hi(b, (n - 1) as nat) }
}

// ---- section headers (Elf64_Shdr) ----

pub open spec fn sh_at(b: Seq<u8>, i: int) -> int { shoff(b) + 64 * i }
pub open spec fn sh_type(b: Seq<u8>, i: int) -> u32 { le4(b, sh_at(b, i) + 4) as u32 }
pub open spec fn sh_flags(b: Seq<u8>, i: int) -> u64 { le8(b, sh_at(b, i) + 8) as u64 }
pub open spec fn sh_off(b: Seq<u8>, i: int) -> int { le8(b, sh_at(b, i) + 24) }
pub open spec fn sh_size(b: Seq<u8>, i: int) -> int { le8(b, sh_at(b, i) + 32) }
pub open spec fn sh_link(b: Seq<u8>, i: int) -> int { le4(b, sh_at(b, i) + 40) }
pub open spec fn sh_entsize(b: Seq<u8>, i: int) -> int { le8(b, sh_at(b, i) + 56) }

pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_DYNSYM: u32 = 11;

/// Section `j` is a string table inside the file.
pub open spec fn strtab_ok(b: Seq<u8>, j: int) -> bool {
    0 <= j < shnum(b) && sh_type(b, j) == SHT_STRTAB && sh_off(b, j) + sh_size(b, j) <= b.len()
}

/// Section `i` is a symbol table of 24-byte entries inside the file, linked to a string table.
pub open spec fn symtab_ok(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < shnum(b) && sh_type(b, i) == SHT_SYMTAB
    &&& sh_entsize(b, i) == 24 && sh_size(b, i) % 24 == 0 && sh_off(b, i) + sh_size(b, i) <= b.len()
    &&& strtab_ok(b, sh_link(b, i))
}

pub open spec fn dynsym_ok(b: Seq<u8>, j: int) -> bool {
    &&& 0 <= j < shnum(b) && sh_type(b, j) == SHT_DYNSYM
    &&& sh_entsize(b, j) == 24 && sh_size(b, j) % 24 == 0 && sh_off(b, j) + sh_size(b, j) <= b.len()
    &&& strtab_ok(b, sh_link(b, j))
}

/// The first NUL in `[p, hi)`.
pub open spec fn nul_pos(b: Seq<u8>, p: int, hi: int) -> Option<int>
    decreases hi - p,
{
    if p < 0 || p >= hi || p >= b.len() { None } else if b[p] == 0u8 { Some(p) } else { nul_pos(b, p + 1, hi) }
}

// ---- symbols (Elf64_Sym) ----

pub open spec fn sy_at(b: Seq<u8>, sy: int, j: int) -> int { sh_off(b, sy) + 24 * j }
pub open spec fn st_name(b: Seq<u8>, sy: int, j: int) -> int { le4(b, sy_at(b, sy, j)) }
pub open spec fn st_info(b: Seq<u8>, sy: int, j: int) -> u8 { b[sy_at(b, sy, j) + 4] }
pub open spec fn st_other(b: Seq<u8>, sy: int, j: int) -> u8 { b[sy_at(b, sy, j) + 5] }
pub open spec fn st_shndx(b: Seq<u8>, sy: int, j: int) -> int { le2(b, sy_at(b, sy, j) + 6) }
pub open spec fn st_value(b: Seq<u8>, sy: int, j: int) -> int { le8(b, sy_at(b, sy, j) + 8) }
pub open spec fn st_size(b: Seq<u8>, sy: int, j: int) -> int { le8(b, sy_at(b, sy, j) + 16) }

/// Entry `j` is an `STT_FUNC` (type 2) with a definition.
pub open spec fn is_fsym(b: Seq<u8>, sy: int, j: int) -> bool { (st_info(b, sy, j) & 0xfu8) == 2u8 && st_shndx(b, sy, j) != 0 }

pub open spec fn sname_lo(b: Seq<u8>, sy: int, j: int) -> int { sh_off(b, sh_link(b, sy)) + st_name(b, sy, j) }
pub open spec fn sname_hi(b: Seq<u8>, sy: int) -> int { sh_off(b, sh_link(b, sy)) + sh_size(b, sh_link(b, sy)) }

/// A function entry's name starts inside its string table and ends at a NUL inside it.
pub open spec fn sym_valid(b: Seq<u8>, sy: int, j: int) -> bool {
    is_fsym(b, sy, j) ==> st_name(b, sy, j) < sh_size(b, sh_link(b, sy)) && nul_pos(b, sname_lo(b, sy, j), sname_hi(b, sy)) is Some
}

pub open spec fn sym_of(b: Seq<u8>, sy: int, j: int) -> SymV {
    SymV {
        name: b.subrange(sname_lo(b, sy, j), nul_pos(b, sname_lo(b, sy, j), sname_hi(b, sy)).unwrap_or(0)),
        value: st_value(b, sy, j) as u64,
        size: st_size(b, sy, j) as u64,
        global: (st_info(b, sy, j) >> 4u8) == 1u8,
        default_vis: (st_other(b, sy, j) & 3u8) == 0u8,
    }
}

/// The function symbols among the first `n` entries of table `sy`, in table order.
pub open spec fn sym_seq(b: Seq<u8>, sy: int, n: nat) -> Seq<SymV>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let p = sym_seq(b, sy, (n - 1) as nat);
        if is_fsym(b, sy, (n - 1) as int) { p.push(sym_of(b, sy, (n - 1) as int)) } else { p }
    }
}

// ---- relocations (Elf64_Rela) ----

/// An allocated `SHT_RELA` section (`.rela.dyn`, `.rela.plt`).
pub open spec fn is_rela(b: Seq<u8>, i: int) -> bool { sh_type(b, i) == SHT_RELA && (sh_flags(b, i) & 2u64) != 0u64 }

/// A relocation section holds 24-byte entries inside the file and links to the dynamic symbol table.
pub open spec fn rela_ok(b: Seq<u8>, i: int) -> bool {
    &&& sh_entsize(b, i) == 24 && sh_size(b, i) % 24 == 0 && sh_off(b, i) + sh_size(b, i) <= b.len()
    &&& dynsym_ok(b, sh_link(b, i))
}

pub open spec fn re_at(b: Seq<u8>, i: int, e: int) -> int { sh_off(b, i) + 24 * e }
pub open spec fn r_off(b: Seq<u8>, i: int, e: int) -> u64 { le8(b, re_at(b, i, e)) as u64 }
pub open spec fn r_info(b: Seq<u8>, i: int, e: int) -> u64 { le8(b, re_at(b, i, e) + 8) as u64 }
pub open spec fn r_addend(b: Seq<u8>, i: int, e: int) -> i64 { (le8(b, re_at(b, i, e) + 16) as u64) as i64 }
pub open spec fn r_type(b: Seq<u8>, i: int, e: int) -> u64 { r_info(b, i, e) & 0xffff_ffffu64 }
pub open spec fn r_sym(b: Seq<u8>, i: int, e: int) -> u64 { r_info(b, i, e) >> 32u64 }

/// `R_X86_64_RELATIVE` (8), `GLOB_DAT` (6), `JUMP_SLOT` (7), `IRELATIVE` (37); any other type is not an image.
pub open spec fn rkind(t: u64) -> Option<RelKind> {
    if t == 8 { Some(RelKind::Relative) } else if t == 6 { Some(RelKind::GlobDat) }
    else if t == 7 { Some(RelKind::JumpSlot) } else if t == 37 { Some(RelKind::Irelative) } else { None }
}

pub open spec fn rkind_of(b: Seq<u8>, i: int, e: int) -> RelKind {
    match rkind(r_type(b, i, e)) { Some(k) => k, None => RelKind::Relative }
}

/// Entry `e` of relocation section `i` names its symbol: for a non-RELATIVE entry with a symbol index, the dynamic
/// symbol is in the table and its name ends at a NUL in `.dynstr`.
pub open spec fn rel_named(b: Seq<u8>, i: int, e: int) -> bool {
    !(rkind_of(b, i, e) is Relative) && r_sym(b, i, e) != 0
}

pub open spec fn dsy(b: Seq<u8>, i: int) -> int { sh_link(b, i) }
pub open spec fn dent_at(b: Seq<u8>, i: int, e: int) -> int { sh_off(b, dsy(b, i)) + 24 * (r_sym(b, i, e) as int) }
pub open spec fn rname_lo(b: Seq<u8>, i: int, e: int) -> int {
    sh_off(b, sh_link(b, dsy(b, i))) + le4(b, dent_at(b, i, e))
}
pub open spec fn rname_hi(b: Seq<u8>, i: int) -> int { sh_off(b, sh_link(b, dsy(b, i))) + sh_size(b, sh_link(b, dsy(b, i))) }

pub open spec fn rel_ent_ok(b: Seq<u8>, i: int, e: int) -> bool {
    &&& rkind(r_type(b, i, e)) is Some
    &&& rel_named(b, i, e) ==> {
        &&& (r_sym(b, i, e) as int) < sh_size(b, dsy(b, i)) / 24
        &&& le4(b, dent_at(b, i, e)) < sh_size(b, sh_link(b, dsy(b, i)))
        &&& nul_pos(b, rname_lo(b, i, e), rname_hi(b, i)) is Some
    }
}

pub open spec fn rel_of(b: Seq<u8>, i: int, e: int) -> RelV {
    RelV {
        off: r_off(b, i, e),
        kind: rkind_of(b, i, e),
        sym: if rel_named(b, i, e) {
            b.subrange(rname_lo(b, i, e), nul_pos(b, rname_lo(b, i, e), rname_hi(b, i)).unwrap_or(0))
        } else { Seq::empty() },
        addend: r_addend(b, i, e),
    }
}

pub open spec fn sec_rels(b: Seq<u8>, i: int, n: nat) -> Seq<RelV>
    decreases n,
{
    if n == 0 { Seq::empty() } else { sec_rels(b, i, (n - 1) as nat).push(rel_of(b, i, (n - 1) as int)) }
}

/// The relocations of the first `n` sections: each allocated `SHT_RELA` section's entries, in table order.
pub open spec fn all_rels(b: Seq<u8>, n: nat) -> Seq<RelV>
    decreases n,
{
    if n == 0 { Seq::empty() } else if is_rela(b, (n - 1) as int) {
        all_rels(b, (n - 1) as nat) + sec_rels(b, (n - 1) as int, (sh_size(b, (n - 1) as int) / 24) as nat)
    } else { all_rels(b, (n - 1) as nat) }
}

/// A RELATIVE slot (8 bytes) lies inside a segment's memory.
pub open spec fn rel_in_segs(segs: Seq<Seg>, r: Rel) -> bool {
    r.kind is Relative ==> exists|k: int| 0 <= k < segs.len() && #[trigger] segs[k].vaddr <= r.off
        && r.off as int + 8 <= segs[k].vaddr as int + segs[k].memsz as int
}

/// `b` is the ELF64 little-endian x86-64 `ET_DYN` file whose `PT_LOAD` program headers give `img.segs` (file bytes,
/// zero fill to `memsz`, R/W/X), whose single `SHT_SYMTAB`'s defined `STT_FUNC` entries are `img.syms` in table
/// order, whose allocated `SHT_RELA` sections' entries (types RELATIVE, GLOB_DAT, JUMP_SLOT, IRELATIVE only) are
/// `img.rels` in table order, and whose `PT_GNU_RELRO` (at most one) is `[relro_lo, relro_hi)` (0, 0 if absent).
/// ELF gABI ch. 4 and 5, x86-64 psABI §4.4. Every offset and size is inside the file.
pub open spec fn elf_image(b: Seq<u8>, img: Image) -> bool {
    &&& hdr_ok(b)
    &&& forall|i: int| 0 <= i < phnum(b) ==> #[trigger] ph_ok(b, i)
    &&& relro_cnt(b, phnum(b) as nat) <= 1
    &&& img.relro_lo as int == relro_lo(b, phnum(b) as nat) && img.relro_hi as int == relro_hi(b, phnum(b) as nat)
    &&& segs_v(img.segs@) == load_segs(b, phnum(b) as nat)
    &&& exists|sy: int| {
        &&& symtab_ok(b, sy)
        &&& forall|j: int| 0 <= j < shnum(b) && j != sy ==> #[trigger] sh_type(b, j) != SHT_SYMTAB
        &&& forall|j: int| 0 <= j < sh_size(b, sy) / 24 ==> #[trigger] sym_valid(b, sy, j)
        &&& syms_v(img.syms@) == sym_seq(b, sy, (sh_size(b, sy) / 24) as nat)
    }
    &&& forall|i: int| 0 <= i < shnum(b) && #[trigger] is_rela(b, i) ==> {
        &&& rela_ok(b, i)
        &&& forall|e: int| 0 <= e < sh_size(b, i) / 24 ==> #[trigger] rel_ent_ok(b, i, e)
    }
    &&& rels_v(img.rels@) == all_rels(b, shnum(b) as nat)
    &&& forall|k: int| 0 <= k < img.rels@.len() ==> #[trigger] rel_in_segs(img.segs@, img.rels@[k])
}

// ---- the loaded image ----

/// Address `a` is in segment `k`'s memory at base `b`.
pub open spec fn seg_hit(img: Image, b: u64, k: int, a: int) -> bool {
    b as int + img.segs@[k].vaddr as int <= a < b as int + img.segs@[k].vaddr as int + img.segs@[k].memsz as int
}

/// The last segment (in table order, the one the loader maps last) covering `a` among the first `n`, or -1.
pub open spec fn seg_idx(img: Image, b: u64, a: int, n: nat) -> int
    decreases n,
{
    if n == 0 { -1 } else if n <= img.segs@.len() && seg_hit(img, b, (n - 1) as int, a) { (n - 1) as int }
    else { seg_idx(img, b, a, (n - 1) as nat) }
}

/// `a` is one of the image's addresses at base `b`: inside some segment's memory range.
pub open spec fn covers(img: Image, b: u64, a: int) -> bool {
    seg_idx(img, b, a, img.segs@.len()) >= 0
}

/// Byte `j` of the 8-byte little-endian `v`.
pub open spec fn byte_of(v: int, j: int) -> u8 { ((v / pow256(j as nat)) % 256) as u8 }

/// The byte the loader leaves at `a` after the first `n` relocations, if the model fixes it: the segment's byte (file
/// byte or zero fill), a RELATIVE slot's `b + addend` (mod 2^64); a slot of any other kind is not fixed.
pub open spec fn mem_byte(img: Image, b: u64, a: int, n: nat) -> Option<u8>
    decreases n,
{
    if n == 0 || n > img.rels@.len() {
        let k = seg_idx(img, b, a, img.segs@.len());
        let d = img.segs@[k].data@;
        let o = a - b as int - img.segs@[k].vaddr as int;
        Some(if 0 <= o < d.len() { d[o] } else { 0u8 })
    } else {
        let r = img.rels@[(n - 1) as int];
        let s = b as int + r.off as int;
        if s <= a < s + 8 {
            if r.kind is Relative { Some(byte_of((b as int + r.addend as int) % two64(), a - s)) } else { None }
        } else { mem_byte(img, b, a, (n - 1) as nat) }
    }
}

/// The memory the loader maps at base `b` (P-OS 2): every segment byte at `b + vaddr + k`, zero fill up to `memsz`
/// (later segments over earlier ones), each RELATIVE slot holding `b + addend` (8 bytes, little-endian, later
/// relocations over earlier ones); `w` is the set of writable addresses after RELRO is applied. Import slots
/// (GLOB_DAT, JUMP_SLOT) and IRELATIVE slots hold values the model does not fix. The image's addresses are mapped;
/// `mem` and `w` are unconstrained elsewhere (the stack and the views live there). A base at which a segment
/// would wrap the address space is not a load.
/// Address `a` of the image loaded at `b` is writable once loaded: the segment the loader maps there (`seg_idx`) is
/// writable and `a` is outside RELRO. Code outside the root may have changed such a byte, so `loaded` fixes none.
pub open spec fn img_w(img: Image, b: u64, a: int) -> bool {
    img.segs@[seg_idx(img, b, a, img.segs@.len())].w
        && !((b as int + img.relro_lo as int) <= a && a < (b as int + img.relro_hi as int))
}

pub open spec fn loaded(img: Image, b: u64, mem: Map<u64, u8>, w: Set<u64>) -> bool {
    &&& forall|k: int| 0 <= k < img.segs@.len() ==> #[trigger] img.segs@[k].vaddr as int + img.segs@[k].memsz as int + b as int <= two64()
    &&& forall|a: u64| #[trigger] covers(img, b, a as int) ==> {
        &&& mem.dom().contains(a)
        &&& !img_w(img, b, a as int) ==> (mem_byte(img, b, a as int, img.rels@.len()) matches Some(v) ==> mem[a] == v)
        &&& w.contains(a) <==> img_w(img, b, a as int)
    }
}

// ---- exec ----

pub fn rd2(b: &[u8], o: usize) -> (v: u16)
    requires o + 2 <= b.len(),
    ensures v as int == le2(b@, o as int),
{
    b[o] as u16 + 0x100u16 * (b[o + 1] as u16)
}

pub fn rd4(b: &[u8], o: usize) -> (v: u32)
    requires o + 4 <= b.len(),
    ensures v as int == le4(b@, o as int),
{
    rd2(b, o) as u32 + 0x1_0000u32 * (rd2(b, o + 2) as u32)
}

pub fn rd8(b: &[u8], o: usize) -> (v: u64)
    requires o + 8 <= b.len(),
    ensures v as int == le8(b@, o as int),
{
    rd4(b, o) as u64 + 0x1_0000_0000u64 * (rd4(b, o + 4) as u64)
}

/// `x` as a `usize`, for an `x` inside the file.
fn us(x: u64, len: usize) -> (r: usize)
    requires x <= len as u64,
    ensures r as int == x as int, r <= len,
{
    x as usize
}

/// Section header field readers.
fn sh4(b: &[u8], i: usize, o: usize) -> (v: u32)
    requires hdr_ok(b@), i < shnum(b@), o <= 60,
    ensures v as int == le4(b@, sh_at(b@, i as int) + o as int),
{
    rd4(b, shoff_x(b) + 64 * i + o)
}

fn sh8(b: &[u8], i: usize, o: usize) -> (v: u64)
    requires hdr_ok(b@), i < shnum(b@), o <= 56,
    ensures v as int == le8(b@, sh_at(b@, i as int) + o as int),
{
    rd8(b, shoff_x(b) + 64 * i + o)
}

fn shoff_x(b: &[u8]) -> (v: usize)
    requires hdr_ok(b@),
    ensures v as int == shoff(b@), v + 64 * shnum(b@) <= b.len(),
{
    us(rd8(b, 40), b.len())
}

fn shnum_x(b: &[u8]) -> (v: usize)
    requires hdr_ok(b@),
    ensures v as int == shnum(b@),
{
    rd2(b, 60) as usize
}

fn check_hdr(b: &[u8]) -> (ok: bool)
    ensures ok ==> hdr_ok(b@),
{
    if b.len() < 64 { return false; }
    if b[0] != 0x7f || b[1] != 0x45 || b[2] != 0x4c || b[3] != 0x46 || b[4] != 2 || b[5] != 1 || b[6] != 1 { return false; }
    if rd2(b, 16) != 3 || rd2(b, 18) != 62 || rd4(b, 20) != 1 { return false; }
    if rd2(b, 52) != 64 || rd2(b, 54) != 56 || rd2(b, 58) != 64 { return false; }
    let phoff = rd8(b, 32);
    let shoff = rd8(b, 40);
    let phnum = rd2(b, 56) as u64;
    let shnum = rd2(b, 60) as u64;
    let len = b.len() as u64;
    phoff <= len && 56 * phnum <= len - phoff && shoff <= len && 64 * shnum <= len - shoff
}

/// The first NUL in `[p, hi)`.
fn find_nul(b: &[u8], p: usize, hi: usize) -> (r: Option<usize>)
    requires hi <= b.len(),
    ensures r matches Some(e) ==> nul_pos(b@, p as int, hi as int) == Some(e as int) && p <= e < hi,
{
    let mut i = p;
    while i < hi
        invariant hi <= b.len(), p <= i || p > hi, nul_pos(b@, p as int, hi as int) == nul_pos(b@, i as int, hi as int),
        decreases hi - i,
    {
        if b[i] == 0 { return Some(i); }
        i += 1;
    }
    None
}

proof fn lemma_segs_push(v: Seq<Seg>, x: Seg)
    ensures segs_v(v.push(x)) == segs_v(v).push(seg_v(x)),
{
    assert(segs_v(v.push(x)) =~= segs_v(v).push(seg_v(x)));
}

proof fn lemma_syms_push(v: Seq<Sym>, x: Sym)
    ensures syms_v(v.push(x)) == syms_v(v).push(sym_v(x)),
{
    assert(syms_v(v.push(x)) =~= syms_v(v).push(sym_v(x)));
}

proof fn lemma_rels_push(v: Seq<Rel>, x: Rel)
    ensures rels_v(v.push(x)) == rels_v(v).push(rel_v(x)),
{
    assert(rels_v(v.push(x)) =~= rels_v(v).push(rel_v(x)));
}

/// The `PT_LOAD` segments and the RELRO range.
fn read_segs(b: &[u8]) -> (r: Option<(Vec<Seg>, u64, u64)>)
    requires hdr_ok(b@),
    ensures r matches Some((segs, lo, hi)) ==> {
        &&& forall|i: int| 0 <= i < phnum(b@) ==> #[trigger] ph_ok(b@, i)
        &&& relro_cnt(b@, phnum(b@) as nat) <= 1
        &&& lo as int == relro_lo(b@, phnum(b@) as nat) && hi as int == relro_hi(b@, phnum(b@) as nat)
        &&& segs_v(segs@) == load_segs(b@, phnum(b@) as nat)
    },
{
    let pho = us(rd8(b, 32), b.len());
    let phn = rd2(b, 56) as usize;
    let len = b.len();
    let mut segs: Vec<Seg> = Vec::new();
    let mut cnt: u64 = 0;
    let mut lo: u64 = 0;
    let mut hi: u64 = 0;
    let mut i: usize = 0;
    let mut pos: usize = pho;
    while i < phn
        invariant
            hdr_ok(b@), len == b@.len(), pho as int == phoff(b@), phn as int == phnum(b@), i <= phn,
            pos as int == phoff(b@) + 56 * i,
            forall|j: int| 0 <= j < i ==> #[trigger] ph_ok(b@, j),
            segs_v(segs@) == load_segs(b@, i as nat),
            cnt as int == relro_cnt(b@, i as nat), cnt <= 1,
            lo as int == relro_lo(b@, i as nat), hi as int == relro_hi(b@, i as nat),
        decreases phn - i,
    {
        let ty = rd4(b, pos);
        let flags = rd4(b, pos + 4);
        let off = rd8(b, pos + 8);
        let va = rd8(b, pos + 16);
        let fsz = rd8(b, pos + 32);
        let msz = rd8(b, pos + 40);
        proof {
            assert(ph_at(b@, i as int) == pos as int);
            assert(ty == ph_type(b@, i as int));
            assert(flags == ph_flags(b@, i as int));
            assert(off as int == ph_off(b@, i as int) && va as int == ph_vaddr(b@, i as int));
            assert(fsz as int == ph_filesz(b@, i as int) && msz as int == ph_memsz(b@, i as int));
        }
        if ty == 1 {
            if off > len as u64 || fsz > len as u64 - off || fsz > msz || msz > u64::MAX - va { return None; }
            let ghost old = segs@;
            let sl = vstd::slice::slice_subrange(b, us(off, len), us(off + fsz, len));
            let data = vstd::slice::slice_to_vec(sl);
            let s = Seg { vaddr: va, data, memsz: msz, r: flags & 4 != 0, w: flags & 2 != 0, x: flags & 1 != 0 };
            proof {
                assert(seg_v(s) == seg_of(b@, i as int));
                lemma_segs_push(old, s);
            }
            segs.push(s);
        } else if ty == 0x6474e552 {
            if msz > u64::MAX - va || cnt >= 1 { return None; }
            cnt = 1;
            lo = va;
            hi = va + msz;
        }
        proof { assert(ph_ok(b@, i as int)); }
        i += 1;
        pos += 56;
    }
    Some((segs, lo, hi))
}

/// The unique `SHT_SYMTAB` section, with `symtab_ok`.
fn find_symtab(b: &[u8]) -> (r: Option<usize>)
    requires hdr_ok(b@),
    ensures r matches Some(sy) ==> {
        &&& symtab_ok(b@, sy as int)
        &&& forall|j: int| 0 <= j < shnum(b@) && j != sy ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB
    },
{
    let n = shnum_x(b);
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            hdr_ok(b@), n as int == shnum(b@), i <= n,
            match found {
                Some(sy) => sy < i && sh_type(b@, sy as int) == SHT_SYMTAB
                    && forall|j: int| 0 <= j < i && j != sy ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB,
                None => forall|j: int| 0 <= j < i ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB,
            },
        decreases n - i,
    {
        if sh4(b, i, 4) == 2 {
            if found.is_some() { return None; }
            found = Some(i);
        }
        i += 1;
    }
    let sy = found?;
    // symtab_ok
    let len = b.len() as u64;
    if sh8(b, sy, 56) != 24 { return None; }
    let sz = sh8(b, sy, 32);
    let off = sh8(b, sy, 24);
    if sz % 24 != 0 || off > len || sz > len - off { return None; }
    let l = sh4(b, sy, 40) as usize;
    if l >= n || sh4(b, l, 4) != 3 { return None; }
    let loff = sh8(b, l, 24);
    let lsz = sh8(b, l, 32);
    if loff > len || lsz > len - loff { return None; }
    Some(sy)
}

fn read_syms(b: &[u8], sy: usize) -> (r: Option<Vec<Sym>>)
    requires hdr_ok(b@), symtab_ok(b@, sy as int),
    ensures r matches Some(v) ==> {
        &&& forall|j: int| 0 <= j < sh_size(b@, sy as int) / 24 ==> #[trigger] sym_valid(b@, sy as int, j)
        &&& syms_v(v@) == sym_seq(b@, sy as int, (sh_size(b@, sy as int) / 24) as nat)
    },
{
    let len = b.len();
    let off = us(sh8(b, sy, 24), len);
    let size = us(sh8(b, sy, 32), len);
    let l = sh4(b, sy, 40) as usize;
    let stroff = us(sh8(b, l, 24), len);
    let strsz = us(sh8(b, l, 32), len);
    let cnt = size / 24;
    let mut v: Vec<Sym> = Vec::new();
    let mut j: usize = 0;
    let mut pos: usize = off;
    while j < cnt
        invariant
            hdr_ok(b@), symtab_ok(b@, sy as int), off as int == sh_off(b@, sy as int), size as int == sh_size(b@, sy as int),
            l as int == sh_link(b@, sy as int), stroff as int == sh_off(b@, l as int), strsz as int == sh_size(b@, l as int),
            strtab_ok(b@, l as int),
            cnt == size / 24, size % 24 == 0, off + size <= b.len(), stroff + strsz <= b.len(), j <= cnt,
            pos as int == off + 24 * j,
            forall|k: int| 0 <= k < j ==> #[trigger] sym_valid(b@, sy as int, k),
            syms_v(v@) == sym_seq(b@, sy as int, j as nat),
        decreases cnt - j,
    {
        let nm = rd4(b, pos) as usize;
        let info = b[pos + 4];
        let other = b[pos + 5];
        let shndx = rd2(b, pos + 6);
        let val = rd8(b, pos + 8);
        let sz = rd8(b, pos + 16);
        proof { assert(pos as int == sy_at(b@, sy as int, j as int)); }
        if (info & 0xf) == 2 && shndx != 0 {
            if nm >= strsz { return None; }
            let e = match find_nul(b, stroff + nm, stroff + strsz) { Some(e) => e, None => { return None; } };
            let ghost old = v@;
            let name = vstd::slice::slice_to_vec(vstd::slice::slice_subrange(b, stroff + nm, e));
            let s = Sym { name, value: val, size: sz, global: (info >> 4) == 1, default_vis: (other & 3) == 0 };
            proof {
                assert(sym_v(s) == sym_of(b@, sy as int, j as int));
                lemma_syms_push(old, s);
            }
            v.push(s);
        }
        proof { assert(sym_valid(b@, sy as int, j as int)); }
        j += 1;
        pos += 24;
    }
    Some(v)
}

/// The rela section `i`, if `is_rela`: checks `rela_ok` (a bool for the caller to act on).
fn check_rela(b: &[u8], i: usize) -> (ok: bool)
    requires hdr_ok(b@), i < shnum(b@),
    ensures ok ==> rela_ok(b@, i as int),
{
    let n = shnum_x(b);
    let len = b.len() as u64;
    if sh8(b, i, 56) != 24 { return false; }
    let sz = sh8(b, i, 32);
    let off = sh8(b, i, 24);
    if sz % 24 != 0 || off > len || sz > len - off { return false; }
    let d = sh4(b, i, 40) as usize;
    if d >= n || sh4(b, d, 4) != 11 || sh8(b, d, 56) != 24 { return false; }
    let dsz = sh8(b, d, 32);
    let doff = sh8(b, d, 24);
    if dsz % 24 != 0 || doff > len || dsz > len - doff { return false; }
    let l = sh4(b, d, 40) as usize;
    if l >= n || sh4(b, l, 4) != 3 { return false; }
    let loff = sh8(b, l, 24);
    let lsz = sh8(b, l, 32);
    loff <= len && lsz <= len - loff
}

/// Append the entries of relocation section `i` (`is_rela`, `rela_ok`).
fn read_sec(b: &[u8], i: usize, v: &mut Vec<Rel>) -> (ok: bool)
    requires hdr_ok(b@), i < shnum(b@), is_rela(b@, i as int), rela_ok(b@, i as int),
    ensures
        ok ==> {
            &&& forall|e: int| 0 <= e < sh_size(b@, i as int) / 24 ==> #[trigger] rel_ent_ok(b@, i as int, e)
            &&& rels_v(final(v)@) == rels_v(old(v)@) + sec_rels(b@, i as int, (sh_size(b@, i as int) / 24) as nat)
        },
{
    let len = b.len();
    let off = us(sh8(b, i, 24), len);
    let size = us(sh8(b, i, 32), len);
    let d = sh4(b, i, 40) as usize;
    let doff = us(sh8(b, d, 24), len);
    let dcnt = us(sh8(b, d, 32), len) / 24;
    let l = sh4(b, d, 40) as usize;
    let stroff = us(sh8(b, l, 24), len);
    let strsz = us(sh8(b, l, 32), len);
    let cnt = size / 24;
    let ghost base = rels_v(old(v)@);
    let mut e: usize = 0;
    let mut pos: usize = off;
    while e < cnt
        invariant
            hdr_ok(b@), i < shnum(b@), rela_ok(b@, i as int), len == b@.len(),
            off as int == sh_off(b@, i as int), size as int == sh_size(b@, i as int),
            d as int == sh_link(b@, i as int), doff as int == sh_off(b@, d as int),
            dcnt as int == sh_size(b@, d as int) / 24, doff + 24 * dcnt <= len,
            l as int == sh_link(b@, d as int), stroff as int == sh_off(b@, l as int),
            strsz as int == sh_size(b@, l as int), stroff + strsz <= len,
            cnt == size / 24, size % 24 == 0, off + size <= len, e <= cnt, pos as int == off + 24 * e,
            forall|k: int| 0 <= k < e ==> #[trigger] rel_ent_ok(b@, i as int, k),
            rels_v(v@) == base + sec_rels(b@, i as int, e as nat),
        decreases cnt - e,
    {
        let ro = rd8(b, pos);
        let info = rd8(b, pos + 8);
        let ad = rd8(b, pos + 16);
        let typ = info & 0xffff_ffff;
        let sym = info >> 32;
        proof {
            assert(pos as int == re_at(b@, i as int, e as int));
            assert(typ == r_type(b@, i as int, e as int) && sym == r_sym(b@, i as int, e as int));
        }
        let kind = if typ == 8 { RelKind::Relative } else if typ == 6 { RelKind::GlobDat }
            else if typ == 7 { RelKind::JumpSlot } else if typ == 37 { RelKind::Irelative } else { return false; };
        proof { assert(rkind(typ) is Some && kind == rkind_of(b@, i as int, e as int)); }
        let named = !matches!(kind, RelKind::Relative) && sym != 0;
        proof { assert(named == rel_named(b@, i as int, e as int)); }
        let name: Vec<u8> = if named {
            if sym >= dcnt as u64 { return false; }
            let dpos = doff + 24 * (sym as usize);
            let nm = rd4(b, dpos) as usize;
            if nm >= strsz { return false; }
            let en = match find_nul(b, stroff + nm, stroff + strsz) { Some(x) => x, None => { return false; } };
            proof {
                assert(dpos as int == dent_at(b@, i as int, e as int));
                assert(nm as int == le4(b@, dent_at(b@, i as int, e as int)));
                assert(stroff as int + nm as int == rname_lo(b@, i as int, e as int));
                assert(stroff as int + strsz as int == rname_hi(b@, i as int));
            }
            vstd::slice::slice_to_vec(vstd::slice::slice_subrange(b, stroff + nm, en))
        } else { Vec::new() };
        let ghost old_v = v@;
        let r = Rel { off: ro, kind, sym: name, addend: ad as i64 };
        proof {
            assert(rel_ent_ok(b@, i as int, e as int));
            assert(rel_v(r) == rel_of(b@, i as int, e as int));
            lemma_rels_push(old_v, r);
            assert(base + sec_rels(b@, i as int, (e + 1) as nat)
                =~= (base + sec_rels(b@, i as int, e as nat)).push(rel_of(b@, i as int, e as int)));
        }
        v.push(r);
        e += 1;
        pos += 24;
    }
    true
}

fn read_rels(b: &[u8]) -> (r: Option<Vec<Rel>>)
    requires hdr_ok(b@),
    ensures r matches Some(v) ==> {
        &&& forall|i: int| 0 <= i < shnum(b@) && #[trigger] is_rela(b@, i) ==> {
            &&& rela_ok(b@, i)
            &&& forall|e: int| 0 <= e < sh_size(b@, i) / 24 ==> #[trigger] rel_ent_ok(b@, i, e)
        }
        &&& rels_v(v@) == all_rels(b@, shnum(b@) as nat)
    },
{
    let n = shnum_x(b);
    let mut v: Vec<Rel> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            hdr_ok(b@), n as int == shnum(b@), i <= n,
            forall|k: int| 0 <= k < i && #[trigger] is_rela(b@, k) ==> {
                &&& rela_ok(b@, k)
                &&& forall|e: int| 0 <= e < sh_size(b@, k) / 24 ==> #[trigger] rel_ent_ok(b@, k, e)
            },
            rels_v(v@) == all_rels(b@, i as nat),
        decreases n - i,
    {
        let ty = sh4(b, i, 4);
        let fl = sh8(b, i, 8);
        proof { assert(ty == sh_type(b@, i as int) && fl == sh_flags(b@, i as int)); }
        if ty == 4 && (fl & 2) != 0 {
            if !check_rela(b, i) { return None; }
            if !read_sec(b, i, &mut v) { return None; }
        }
        i += 1;
    }
    Some(v)
}

/// Every RELATIVE slot is inside a segment's memory.
fn rels_in_segs(segs: &Vec<Seg>, rels: &Vec<Rel>) -> (ok: bool)
    ensures ok ==> forall|k: int| 0 <= k < rels@.len() ==> #[trigger] rel_in_segs(segs@, rels@[k]),
{
    let mut k: usize = 0;
    while k < rels.len()
        invariant forall|q: int| 0 <= q < k ==> #[trigger] rel_in_segs(segs@, rels@[q]), k <= rels@.len(),
        decreases rels@.len() - k,
    {
        if matches!(rels[k].kind, RelKind::Relative) {
            let mut found = false;
            let mut s: usize = 0;
            while s < segs.len()
                invariant
                    s <= segs@.len(), k < rels@.len(),
                    found ==> exists|q: int| 0 <= q < segs@.len() && #[trigger] segs@[q].vaddr <= rels@[k as int].off
                        && rels@[k as int].off as int + 8 <= segs@[q].vaddr as int + segs@[q].memsz as int,
                decreases segs@.len() - s,
            {
                let sg = &segs[s];
                if sg.vaddr <= rels[k].off && (rels[k].off - sg.vaddr) as u128 + 8 <= sg.memsz as u128 {
                    found = true;
                    proof { assert(segs@[s as int].vaddr <= rels@[k as int].off); }
                }
                s += 1;
            }
            if !found { return false; }
        }
        proof { assert(rel_in_segs(segs@, rels@[k as int])); }
        k += 1;
    }
    true
}

/// Read the image from the file's bytes.
pub fn read_elf(b: &[u8]) -> (r: Option<Image>)
    ensures r matches Some(img) ==> elf_image(b@, img),
{
    if !check_hdr(b) { return None; }
    let (segs, lo, hi) = read_segs(b)?;
    let sy = find_symtab(b)?;
    let syms = read_syms(b, sy)?;
    let rels = read_rels(b)?;
    if !rels_in_segs(&segs, &rels) { return None; }
    let img = Image { segs, syms, rels, relro_lo: lo, relro_hi: hi };
    proof {
        assert(symtab_ok(b@, sy as int));
    }
    Some(img)
}


/// Non-vacuity of `loaded` (CTASM-R2's P-OS 2): a concrete image (one RW segment, `[1, 2]` of file data in 4 bytes of
/// memory at 0x1000, no relocations, no RELRO) has a base, a memory and a writable set that satisfy it, so no clause of
/// `loaded` contradicts another.
pub fn witness_elf_loaded() -> (img: Image)
    ensures exists|mem: Map<u64, u8>, w: Set<u64>| loaded(img, 0u64, mem, w),
{
    let mut d: Vec<u8> = Vec::new();
    d.push(1u8);
    d.push(2u8);
    let mut segs: Vec<Seg> = Vec::new();
    segs.push(Seg { vaddr: 0x1000, data: d, memsz: 4, r: true, w: true, x: false });
    let img = Image { segs, syms: Vec::new(), rels: Vec::new(), relro_lo: 0, relro_hi: 0 };
    proof {
        assert(img.segs@.len() == 1);
        assert(img.rels@.len() == 0);
        assert(img.segs@[0].vaddr == 0x1000u64 && img.segs@[0].memsz == 4u64 && img.segs@[0].w);
        assert(img.segs@[0].data@ =~= seq![1u8, 2u8]);
        let w = Set::<u64>::empty().insert(0x1000u64).insert(0x1001u64).insert(0x1002u64).insert(0x1003u64);
        let mem = Map::<u64, u8>::new(w,
            |a: u64| if a - 0x1000 < 2 { img.segs@[0].data@[(a - 0x1000) as int] } else { 0u8 });
        assert forall|a: u64| #[trigger] covers(img, 0u64, a as int) implies {
            &&& mem.dom().contains(a)
            &&& mem_byte(img, 0u64, a as int, img.rels@.len()) matches Some(v) ==> mem[a] == v
            &&& w.contains(a) <==> (img.segs@[seg_idx(img, 0u64, a as int, img.segs@.len())].w
                && !((0u64 as int + img.relro_lo as int) <= (a as int) && (a as int) < (0u64 as int + img.relro_hi as int)))
        } by {
            reveal_with_fuel(seg_idx, 2);
            assert(seg_hit(img, 0u64, 0, a as int));
            assert(seg_idx(img, 0u64, a as int, 1) == 0);
        }
        assert(loaded(img, 0u64, mem, w));
    }
    img
}

} // verus!
