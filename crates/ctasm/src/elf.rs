//! The executable image (docs/design/ct-asm.md §5.1): `elf_image` relates an ELF64 file to its loadable segments,
//! function symbols, dynamic relocations and RELRO range (ELF gABI, x86-64 psABI §4.4); `loaded` is the memory the
//! loader maps at base `b` (P-OS 2), RELATIVE relocations applied. `v0_path` reads a v0 symbol name's path (the
//! Rust v0 mangling grammar's `N`, `C` and `I` productions, crate disambiguators dropped). Trusted specs (premise v);
//! `read_elf` is verified against them.
use vstd::prelude::*;

verus! {

pub struct Seg { pub vaddr: u64, pub data: Vec<u8>, pub memsz: u64, pub r: bool, pub w: bool, pub x: bool }

/// A `.symtab` entry of type `STT_FUNC`: its name bytes as stored (mangled), value, size, `STB_GLOBAL`, `STV_DEFAULT`.
pub struct Sym { pub name: Vec<u8>, pub value: u64, pub size: u64, pub global: bool, pub default_vis: bool }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RelKind { Relative, GlobDat, JumpSlot, Irelative }

/// A `.rela.dyn`/`.rela.plt` entry: the slot's vaddr, its kind, the symbol name (empty for RELATIVE) and the addend.
pub struct Rel { pub off: u64, pub kind: RelKind, pub sym: Vec<u8>, pub addend: i64 }

pub struct Image { pub segs: Vec<Seg>, pub syms: Vec<Sym>, pub rels: Vec<Rel>, pub relro_lo: u64, pub relro_hi: u64 }

/// `b` is the ELF64 little-endian x86-64 `ET_DYN` file whose program headers give `img.segs`, whose `.symtab`
/// `STT_FUNC` entries are `img.syms` in table order, whose dynamic relocations are `img.rels` and whose
/// `PT_GNU_RELRO` is `[relro_lo, relro_hi)`.
// SC-STUB: sc-ct-asm
pub open spec fn elf_image(b: Seq<u8>, img: Image) -> bool { false }

/// The memory the loader maps at base `b` (P-OS 2): every segment byte at `b + vaddr + k`, zero fill up to `memsz`,
/// each RELATIVE slot holding `b + addend` (8 bytes, little-endian); `w` is the set of writable addresses after
/// RELRO is applied. Import slots (GLOB_DAT, JUMP_SLOT) hold values the model does not fix.
// SC-STUB: sc-ct-asm
pub open spec fn loaded(img: Image, b: u64, mem: Map<u64, u8>, w: Set<u64>) -> bool { false }

/// The path segments of a v0 symbol (`_R` ...): `Some([crate, module.., item])` for an `N`/`C` path, an `I` path's
/// inner path for a generic instance; `None` for anything else (legacy `_ZN` included).
// SC-STUB: sc-ct-asm
pub open spec fn v0_path(sym: Seq<u8>) -> Option<Seq<Seq<u8>>> { None }

/// Read the image from the file's bytes.
// SC-STUB: sc-ct-asm
pub fn read_elf(b: &[u8]) -> (r: Option<Image>)
    ensures r matches Some(img) ==> elf_image(b@, img),
{
    None
}

} // verus!
