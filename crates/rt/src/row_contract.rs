//! **Contracts of the shipped machine code** (docs/x86/source.md §2): each function here checks a table of rows on the executable and, of one of them, says
//! that the machine code keeps the Verus contract of the function it was compiled from. The one premise is `ctmir::contract::meets`.
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::contract::meets;
#[cfg(verus_keep_ghost)]
use ctmir::contract_int::int_fn;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ready::can;
use ctmir::policy::Policy;
use ctmir::sem_eff_ok::Wit;
use ctmir::sem_eff_ready::{x_int_fn, x_ready, IntTy};
use liballoc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use x86::abi::World;
#[cfg(verus_keep_ghost)]
use x86::contract_int::{thm_word_row, word_kept};
use x86::elf::Image;
use x86::mem::MemTab;
use x86::refine::Row;
use x86::refined_table::check_refined;
use x86::tv::Cert;

verus! {

/// `wire::varint::varint_len`, row `k` of `tab`: called with `v <= VARINT_MAX`, the code returns the length of `v`'s shortest varint in `rax`, if its MIR
/// completes. `w` and `rk` are found by a search that nothing rests on (`ctmir::sem_eff_search`).
pub fn varint_len_kept(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>, k: usize, w: &Wit, rk: &Vec<usize>) -> (r: bool)
    ensures
        r ==> k < tab@.len() && (meets(*m, tab@[k as int].inst as nat, wire::varint::varint_len, true)
            ==> word_kept::<u64, usize, _>(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@[k as int], wire::varint::varint_len)),
{
    if k >= tab.len() { return false; }
    let i = tab[k].inst;
    if !x_int_fn(m, i, &IntTy::U64, &IntTy::Usize) || !x_ready(m, pol, w, rk, i) { return false; }
    if !check_refined(img, mt, m, pol, tab, cs) { return false; }
    proof { thm_word_row::<u64, usize, _>(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, tab@[k as int], rk@, wire::varint::varint_len); }
    true
}

} // verus!
