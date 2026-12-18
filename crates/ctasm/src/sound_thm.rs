//! `theorem_cert_ct`: a certificate `check_cert` accepts means `ct_asm` (docs/design/ct-asm.md §10), from the operand
//! layer and the four groups' step lemmas, with no premise beyond `cert_ok`.
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::judge::{cert_ok, env};
#[cfg(verus_keep_ghost)]
use crate::seed::Seed;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::lemma_step_alu_mov;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::lemma_step_ctl;
#[cfg(verus_keep_ghost)]
use crate::sound_opnd::{lemma_cert_ct_steps, lemma_opnd_ok};
#[cfg(verus_keep_ghost)]
use crate::sound_sh_ar_fl::lemma_step_sh_ar_fl;
#[cfg(verus_keep_ghost)]
use crate::sound_sse_str::lemma_step_sse_str;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ct_asm;
use vstd::prelude::*;

verus! {

pub proof fn theorem_cert_ct(img: Image, sym: u64, seed: Seed, cert: Cert)
    requires cert_ok(img, sym, seed, cert),
    ensures ct_asm(img, sym, seed, cert.depth as nat),
{
    let e = env(img, seed, cert.depth as nat);
    lemma_opnd_ok(e);
    lemma_step_alu_mov(e);
    lemma_step_ctl(e);
    lemma_step_sh_ar_fl(e);
    lemma_step_sse_str(e);
    lemma_cert_ct_steps(img, sym, seed, cert);
    // The general domain's composition (§16.5); the cutover feeds it to the step lemma.
    assert(crate::gdom_sound::g_steps(e) && crate::gdom_sound::st_gedge(e) && crate::gdom_sound::st_gseed(e)) by {
        crate::gdom_sound_cert::lemma_st_gdom();
        crate::gdom_sound_cert::lemma_gdom(e);
    }
}

} // verus!
