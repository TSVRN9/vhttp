//! The executable as a file and as loaded memory (docs/x86/design.md §6): ELF64 per the gABI and the x86-64 psABI. The
//! types are phase ctasm's `elf` (18ce0032), whose `elf_image` and `read_elf` fill the stubs. `loaded` is the image
//! once our start-up code has relocated it, so the static linker's output is read, not trusted.
#[cfg(verus_keep_ghost)]
use crate::state::MState;
use vstd::prelude::*;

verus! {

pub struct Seg { pub vaddr: u64, pub data: Vec<u8>, pub memsz: u64, pub r: bool, pub w: bool, pub x: bool }

/// A defined `STT_FUNC` entry of `.symtab`: name bytes as stored (mangled), value, size, `STB_GLOBAL`, `STV_DEFAULT`.
pub struct Sym { pub name: Vec<u8>, pub value: u64, pub size: u64, pub global: bool, pub default_vis: bool }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RelKind { Relative, GlobDat, JumpSlot, Irelative }

/// A dynamic relocation: the slot's vaddr, its kind, the symbol name (empty for `Relative`) and the addend.
pub struct Rel { pub off: u64, pub kind: RelKind, pub sym: Vec<u8>, pub addend: i64 }

pub struct Image { pub segs: Vec<Seg>, pub syms: Vec<Sym>, pub rels: Vec<Rel>, pub relro_lo: u64, pub relro_hi: u64 }

/// `img` is what the file `b` holds.
// SC-STUB: cl-x86-elf
pub open spec fn elf_image(b: Seq<u8>, img: Image) -> bool {
    false
}

// SC-STUB: cl-x86-elf
pub fn read_elf(b: &[u8]) -> (r: Option<Image>)
    ensures r matches Some(img) ==> elf_image(b@, img),
{
    None
}

/// `s` holds `img` at `base`, relocated: every segment mapped with its permissions, each `Relative` slot at `base` plus
/// the addend. False for an image with a relocation of another kind: it would run code of another file. Bytes of a segment
/// that stays writable are unconstrained: code that ran earlier may have changed them.
// SC-STUB: cl-x86-elf
pub open spec fn loaded(img: Image, base: u64, s: MState) -> bool {
    false
}

/// The executable addresses of `img` loaded at `base`.
// SC-STUB: cl-x86-elf
pub open spec fn code_of(img: Image, base: u64) -> Set<u64> {
    Set::empty()
}

} // verus!
