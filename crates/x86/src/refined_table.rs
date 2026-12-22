//! `tv::check_table` with its claim cut to the refinement, for what is proved from it (`contract_int`): the rest of `row_sound` stays out of those proofs.
#[cfg(verus_keep_ghost)]
use crate::abi::World;
use crate::elf::Image;
use crate::mem::MemTab;
use crate::refine::Row;
#[cfg(verus_keep_ghost)]
use crate::refine::{ct_x86, entry_sat, fn_refines, LeakFn};
#[cfg(verus_keep_ghost)]
use crate::tv::{row_ok, row_sound};
use crate::tv::{check_table, Cert};
#[cfg(verus_keep_ghost)]
use crate::tv_fun::leak_o;
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::ct_mir;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
use ctmir::policy::Policy;
use vstd::prelude::*;

verus! {

/// The machine code of row `r` refines the MIR it names.
#[verifier::opaque]
pub open spec fn refined(w: World, r: Row) -> bool { exists|g: Option<LeakFn>| fn_refines(w, r, g) }

#[verifier::spinoff_prover]
proof fn lemma_ok(w: World, r: Row, g: Option<LeakFn>)
    requires row_ok(w, r, g),
    ensures refined(w, r),
{
    reveal(refined);
}

#[verifier::spinoff_prover]
proof fn lemma_sound(w: World, r: Row, g: Option<LeakFn>, lab: Seq<bool>)
    requires row_sound(w, r, g, lab),
    ensures refined(w, r),
{
    lemma_ok(w, r, g);
}

/// Every row of `tab` refines.
pub fn check_refined(img: &Image, mt: &MemTab, m: &MirCrate, pol: &Policy, tab: &Vec<Row>, cs: Vec<Cert>) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < tab@.len() ==> refined(World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, #[trigger] tab@[k]),
{
    hide(row_sound);
    match check_table(img, mt, m, pol, tab, cs, Ghost(Seq::new(tab@.len(), |j: int| Seq::<bool>::empty()))) {
        Some((ct, ps)) => {
            proof {
                let (w, labs) = (World { img: *img, mem: *mt, m: *m, cp: cpol(*pol) }, Seq::new(tab@.len(), |j: int| Seq::<bool>::empty()));
                assert forall|k: int| 0 <= k < tab@.len() implies refined(w, #[trigger] tab@[k]) by { lemma_sound(w, tab@[k], leak_o(ps@, k as nat, ct@[k]), labs[k]); }
            }
            true
        },
        None => false,
    }
}

} // verus!
