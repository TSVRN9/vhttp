//! The executable as a file and as loaded memory (docs/x86/design.md §6): ELF64 per the gABI and the x86-64 psABI. The
//! types, `elf_image` and the reader (`elf_read`) are phase ctasm's `elf` (18ce0032). `loaded` is the image
//! once our start-up code has relocated it, so the static linker's output is read, not trusted.
#[cfg(verus_keep_ghost)]
use crate::state::{Flags, MState};
use vstd::prelude::*;

verus! {

pub struct Seg { pub vaddr: u64, pub data: Vec<u8>, pub memsz: u64, pub r: bool, pub w: bool, pub x: bool }

/// A defined `STT_FUNC` entry of `.symtab`: name bytes as stored (mangled), value, size, `STB_GLOBAL`, `STV_DEFAULT`.
pub struct Sym { pub name: Vec<u8>, pub value: u64, pub size: u64, pub global: bool, pub default_vis: bool }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RelKind { Relative, GlobDat, JumpSlot, Irelative }

/// A dynamic relocation: the slot's vaddr, its kind, the symbol name (empty for `Relative`) and the addend.
pub struct Rel { pub off: u64, pub kind: RelKind, pub sym: Vec<u8>, pub addend: i64 }

/// `fixed`: the file is `ET_EXEC`, linked for the addresses in it; else `ET_DYN`, which runs at any base.
pub struct Image { pub fixed: bool, pub segs: Vec<Seg>, pub syms: Vec<Sym>, pub rels: Vec<Rel>, pub relro_lo: u64, pub relro_hi: u64 }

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

/// ELF64 (EI_CLASS 2), little-endian (EI_DATA 1), EV_CURRENT, `ET_DYN` (3) or `ET_EXEC` (2), `EM_X86_64` (62), 64-byte
/// header, 56-byte program headers, 64-byte section headers, both tables inside the file.
pub open spec fn hdr_ok(b: Seq<u8>) -> bool {
    &&& b.len() >= 64
    &&& b[0] == 0x7fu8 && b[1] == 0x45u8 && b[2] == 0x4cu8 && b[3] == 0x46u8 && b[4] == 2u8 && b[5] == 1u8 && b[6] == 1u8
    &&& (le2(b, 16) == 3 || le2(b, 16) == 2) && le2(b, 18) == 62 && le4(b, 20) == 1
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
pub const SHT_REL: u32 = 9;
pub const SHT_RELR: u32 = 19;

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

/// An allocated `SHT_REL` (9) or `SHT_RELR` (19) section (gABI "Sections"): relocations `rels` would not list, so the
/// file is refused. The x86-64 psABI §4.4 uses `Elf64_Rela` only.
pub open spec fn unread_rel(b: Seq<u8>, i: int) -> bool {
    (sh_type(b, i) == SHT_REL || sh_type(b, i) == SHT_RELR) && (sh_flags(b, i) & 2u64) != 0u64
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

/// `img` is what the file `b` holds: `b` is the ELF64 little-endian x86-64 file, `ET_EXEC` if `img.fixed` and else `ET_DYN`, whose `PT_LOAD` program headers give `img.segs` (file bytes,
/// zero fill to `memsz`, R/W/X), whose single `SHT_SYMTAB`'s defined `STT_FUNC` entries are `img.syms` in table
/// order, whose allocated `SHT_RELA` sections' entries (types RELATIVE, GLOB_DAT, JUMP_SLOT, IRELATIVE only) are
/// `img.rels` in table order, and whose `PT_GNU_RELRO` (at most one) is `[relro_lo, relro_hi)` (0, 0 if absent).
/// No allocated `SHT_REL` or `SHT_RELR` section. Every `img` field is fixed by `b`. Relocations are read from the
/// section headers, not `PT_DYNAMIC`: what the start-up code applies is proved against `loaded`, not assumed.
/// ELF gABI ch. 4 and 5, x86-64 psABI §4.4. Every offset and size is inside the file.
pub open spec fn elf_image(b: Seq<u8>, img: Image) -> bool {
    &&& hdr_ok(b) && img.fixed == (le2(b, 16) == 2)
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
    &&& forall|i: int| 0 <= i < shnum(b) ==> !#[trigger] unread_rel(b, i)
    &&& rels_v(img.rels@) == all_rels(b, shnum(b) as nat)
    &&& forall|k: int| 0 <= k < img.rels@.len() ==> #[trigger] rel_in_segs(img.segs@, img.rels@[k])
}


/// Read the image from the file's bytes.
pub fn read_elf(b: &[u8]) -> (r: Option<Image>)
    ensures r matches Some(img) ==> elf_image(b@, img),
{
    crate::elf_read::read_image(b)
}

// ---- the loaded image ----

/// Address `a` is in the memory of segment `g` loaded at `base` (gABI "Program Header": `p_memsz` bytes at `p_vaddr`).
pub open spec fn seg_hit(g: Seg, base: u64, a: int) -> bool {
    base + g.vaddr <= a < base + g.vaddr + g.memsz
}

/// The byte of segment `g` at `a` as the file gives it: a file byte, or zero from `p_filesz` to `p_memsz` (gABI
/// "Program Header").
pub open spec fn file_byte(g: Seg, base: u64, a: int) -> u8 {
    let o = a - base - g.vaddr;
    if 0 <= o < g.data@.len() { g.data@[o] } else { 0u8 }
}

/// Byte `j` of the little-endian `v`.
pub open spec fn byte_of(v: int, j: int) -> u8
    decreases j,
{
    if j <= 0 { (v % 0x100) as u8 } else { byte_of(v / 0x100, j - 1) }
}

/// The byte at `a` after the first `n` relocations, all RELATIVE, over the byte `d`: each stores `base + addend`
/// (psABI §4.4, `R_X86_64_RELATIVE`: word64 `B + A`), 8 bytes little-endian at `base + off`, the later over the earlier.
pub open spec fn rel_byte(rels: Seq<Rel>, base: u64, a: int, d: u8, n: nat) -> u8
    decreases n,
{
    if n == 0 || n > rels.len() { d } else {
        let r = rels[n - 1];
        let p = base + r.off;
        if p <= a < p + 8 { byte_of((base + r.addend) % two64(), a - p) } else { rel_byte(rels, base, a, d, (n - 1) as nat) }
    }
}

/// `a`, an address of segment `g`, is still writable once loaded: `g` is writable and `a` is outside RELRO, which the
/// start-up code protects (`PT_GNU_RELRO`), at exactly `[relro_lo, relro_hi)`, not rounded to pages.
pub open spec fn stays_w(img: Image, base: u64, g: Seg, a: int) -> bool {
    g.w && !(base + img.relro_lo <= a < base + img.relro_hi)
}

/// A segment the model can hold at `base`: its memory does not wrap the address space, it is readable (a mapped byte
/// of `MState` can be loaded), and it is not both writable and executable, so no code address is writable.
pub open spec fn seg_loadable(g: Seg, base: u64) -> bool {
    base + g.vaddr + g.memsz <= two64() && g.r && !(g.w && g.x)
}

/// `s` holds `img` at `base`, which is 0 for an `ET_EXEC` file (gABI "Program Header": its `p_vaddr` are the addresses in
/// memory), relocated: every segment's memory is mapped at `base + vaddr`; an address is in `s.wr`
/// iff its segment is writable and it is outside RELRO; every byte that is not writable is the file's (zero past the
/// file data) with each `Relative` slot holding `base + addend`. The bytes of a segment that stays writable are
/// unconstrained: code that ran earlier may have changed them. Nothing is said of addresses outside the segments,
/// where the stack and the heap are. False for a relocation of another kind (it would run code of another file), for a
/// segment that is not `seg_loadable`, and for segments that overlap.
pub open spec fn loaded(img: Image, base: u64, s: MState) -> bool {
    &&& img.fixed ==> base == 0
    &&& forall|k: int| 0 <= k < img.rels@.len() ==> (#[trigger] img.rels@[k]).kind is Relative
    &&& forall|k: int| 0 <= k < img.segs@.len() ==> seg_loadable(#[trigger] img.segs@[k], base)
    &&& forall|j: int, k: int| 0 <= j < k < img.segs@.len() ==> {
        let (g, h) = (#[trigger] img.segs@[j], #[trigger] img.segs@[k]);
        g.vaddr + g.memsz <= h.vaddr || h.vaddr + h.memsz <= g.vaddr
    }
    &&& forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) ==> {
        let g = img.segs@[k];
        &&& s.mem.dom().contains(a)
        &&& s.wr.contains(a) <==> stays_w(img, base, g, a as int)
        &&& !stays_w(img, base, g, a as int) ==>
            s.mem[a] == rel_byte(img.rels@, base, a as int, file_byte(g, base, a as int), img.rels@.len())
    }
}

/// `a` is in an executable segment of `img` loaded at `base`.
pub open spec fn in_code(img: Image, base: u64, a: u64) -> bool {
    exists|k: int| 0 <= k < img.segs@.len() && (#[trigger] img.segs@[k]).x && seg_hit(img.segs@[k], base, a as int)
}

/// The executable addresses of `img` loaded at `base`.
pub open spec fn code_of(img: Image, base: u64) -> Set<u64> {
    Set::<u64>::from_finite_type(|a: u64| in_code(img, base, a))
}

pub broadcast proof fn lemma_code_of(img: Image, base: u64, a: u64)
    ensures #[trigger] code_of(img, base).contains(a) <==> in_code(img, base, a),
{
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    assert(Set::<u64>::full() is Some);
}

/// Non-vacuity of `loaded`, with a relocation (exec, so that the image's `Vec`s are really built): at base 0x10000, a
/// read-only segment at 0x1000 (file bytes 1, 2, then zero fill to 16) whose slot at 0x1008 gets `0x10000 + 0x1000`,
/// an executable segment at 0x2000 and a writable one at 0x3000.
pub fn witness_elf_loaded() -> (img: Image)
    ensures
        img.rels@.len() == 1 && img.rels@[0].kind is Relative,
        exists|s: MState| {
            &&& #[trigger] loaded(img, 0x10000u64, s)
            &&& s.mem[0x11000u64] == 1u8 && s.mem[0x11009u64] == 0x10u8 && s.mem[0x1100au64] == 0x01u8
            &&& !s.wr.contains(0x11000u64) && s.wr.contains(0x13000u64)
        },
        code_of(img, 0x10000u64).contains(0x12000u64) && !code_of(img, 0x10000u64).contains(0x11000u64),
{
    let mut d: Vec<u8> = Vec::new();
    d.push(1u8);
    d.push(2u8);
    let mut c: Vec<u8> = Vec::new();
    c.push(0xc3u8);
    let mut segs: Vec<Seg> = Vec::new();
    segs.push(Seg { vaddr: 0x1000, data: d, memsz: 16, r: true, w: false, x: false });
    segs.push(Seg { vaddr: 0x2000, data: c, memsz: 1, r: true, w: false, x: true });
    segs.push(Seg { vaddr: 0x3000, data: Vec::new(), memsz: 4, r: true, w: true, x: false });
    let mut rels: Vec<Rel> = Vec::new();
    rels.push(Rel { off: 0x1008, kind: RelKind::Relative, sym: Vec::new(), addend: 0x1000 });
    let img = Image { fixed: false, segs, syms: Vec::new(), rels, relro_lo: 0, relro_hi: 0 };
    proof {
        broadcast use vstd::set_lib::range_set_properties;
        broadcast use vstd::set::group_set_lemmas;
        broadcast use lemma_code_of;
        let base = 0x10000u64;
        let dom = Set::<u64>::range(0x11000u64, 0x11010u64).insert(0x12000u64).union(Set::<u64>::range(0x13000u64, 0x13004u64));
        let wr = Set::<u64>::range(0x13000u64, 0x13004u64);
        let mem = Map::<u64, u8>::new(dom, |a: u64| {
            let g = if a < 0x12000 { img.segs@[0] } else if a < 0x13000 { img.segs@[1] } else { img.segs@[2] };
            rel_byte(img.rels@, base, a as int, file_byte(g, base, a as int), 1)
        });
        let s = MState { rip: 0, gpr: Seq::empty(), xmm: Seq::empty(),
            flags: Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None }, mem, wr, df: false, doitm: crate::state::Doitm::Nop };
        assert(img.segs@.len() == 3 && img.rels@.len() == 1);
        assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) implies {
            let g = img.segs@[k];
            &&& s.mem.dom().contains(a)
            &&& s.wr.contains(a) <==> stays_w(img, base, g, a as int)
            &&& !stays_w(img, base, g, a as int) ==>
                s.mem[a] == rel_byte(img.rels@, base, a as int, file_byte(g, base, a as int), img.rels@.len())
        } by {
            assert(k == 0 || k == 1 || k == 2);
        }
        assert(loaded(img, base, s));
        // the slot: 0x11000 = 00 10 01 00 .. little-endian; the file's first byte is untouched
        assert(byte_of(0x11000, 1) == 0x10u8) by (compute);
        assert(byte_of(0x11000, 2) == 0x01u8) by (compute);
        reveal_with_fuel(rel_byte, 2);
        assert(seg_hit(img.segs@[0], base, 0x11000));
        assert(seg_hit(img.segs@[0], base, 0x11009));
        assert(seg_hit(img.segs@[0], base, 0x1100a));
        assert(seg_hit(img.segs@[2], base, 0x13000));
        assert(s.mem[0x11000u64] == 1u8);
        assert(s.mem[0x11009u64] == 0x10u8);
        assert(s.mem[0x1100au64] == 0x01u8);
        assert(seg_hit(img.segs@[1], base, 0x12000));
        assert(in_code(img, base, 0x12000u64));
        assert(!in_code(img, base, 0x11000u64));
    }
    img
}

} // verus!
