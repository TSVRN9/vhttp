//! The operand layer is sound (`sound::opnd_ok`), and with it `ct_asm` follows from a certificate and the four
//! groups' step lemmas (B3b-e).
#[cfg(verus_keep_ghost)]
use crate::judge::{cert_ok, env};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed::Seed;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::{lemma_acc1, lemma_acc2};
#[cfg(verus_keep_ghost)]
use crate::sound_rd::{lemma_rd1, lemma_rd2};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_ea_lanes, lemma_ea_val};
#[cfg(verus_keep_ghost)]
use crate::sound_wr::{lemma_wr1, lemma_wr2};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::ct_asm;
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
use vstd::prelude::*;

verus! {

/// `opnd_ok`: effective addresses, the memory rule, reads and writes.
pub proof fn lemma_opnd_ok(e: Env)
    ensures opnd_ok(e),
{
    assert forall|f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64| #[trigger] ea1(e, f, a, s, m, nx) by {
        if desc(e, f, a, s) {
            lemma_ea_val(f, a, s, m, nx);
        }
    }
    assert forall|f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64| #[trigger] ea2(e, f, a, s1, s2, m, nx) by {
        if desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) {
            lemma_ea_lanes(a, s1, s2, m, nx, crate::seed::wrap(f.b + nx));
        }
    }
    assert forall|f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool| #[trigger] acc1(e, f, a, s, m, nx, n, w) by {
        lemma_acc1(e, f, a, s, m, nx, n, w);
    }
    assert forall|f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat, w: bool|
        #[trigger] acc2(e, f, a, s1, s2, m, nx, n, w) by {
        lemma_acc2(e, f, a, s1, s2, m, nx, n, w);
    }
    assert forall|f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64| #[trigger] rd1(e, f, a, s, o, w, nx) by {
        lemma_rd1(e, f, a, s, o, w, nx);
    }
    assert forall|f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64|
        #[trigger] rd2(e, f, a, s1, s2, o, w, nx) by {
        lemma_rd2(e, f, a, s1, s2, o, w, nx);
    }
    assert forall|f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64, nx: u64|
        #[trigger] wr1(e, f, a, s, o, w, v, x, nx) by {
        lemma_wr1(e, f, a, s, o, w, v, x, nx);
    }
    assert forall|f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64, x2: u64, nx: u64|
        #[trigger] wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx) by {
        lemma_wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx);
    }
}

/// `ct_asm` from a certificate, given the four groups' step lemmas (each proved from `opnd_ok`, B3b-e).
pub proof fn lemma_cert_ct_steps(img: Image, sym: u64, seed: Seed, cert: Cert)
    requires
        cert_ok(img, sym, seed, cert),
        opnd_ok(env(img, seed, cert.depth as nat)) ==> steps_all(env(img, seed, cert.depth as nat)),
    ensures ct_asm(img, sym, seed, cert.depth as nat),
{
    lemma_opnd_ok(env(img, seed, cert.depth as nat));
    lemma_cert_ct_given(img, sym, seed, cert);
}

} // verus!
