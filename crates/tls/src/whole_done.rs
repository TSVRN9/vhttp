//! The handshake is complete only once the client's Finished came, at the Handshake level.
#[cfg(verus_keep_ghost)]
use crate::config::*;
#[cfg(verus_keep_ghost)]
use crate::flight::*;
#[cfg(verus_keep_ghost)]
use crate::handshake::*;
#[cfg(verus_keep_ghost)]
use crate::server::*;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
use vstd::prelude::*;

verus! {

/// A ClientHello completes nothing.
proof fn lemma_hello_step(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        spec_rank(s.phase) >= 2,
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((n, _)) ==> !(n.phase is Complete),
{
    hide(crate::client_hello::rfc_client_hello);
    hide(crate::negotiate::rfc_negotiate);
}

proof fn lemma_hello_drain(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, rand: Seq<u8>, acc: Seq<SpecTlsEvent>)
    requires
        !(s.phase is Complete),
    ensures
        !(spec_drain(cfg, tp, s, Level::Initial, rand, acc).0.phase is Complete),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    if spec_rank(s.phase) >= 2 {
        let buf = spec_reader(s, Level::Initial);
        if let Ok(Some(n)) = rfc_next_message(buf, spec_expected(s.phase)->Some_0.1) {
            let s1 = spec_with_reader(s, Level::Initial, buf.skip(n as int));
            lemma_hello_step(cfg, tp, s1, buf.take(n as int), rand);
            lemma_drain_decreases_at(cfg, tp, s1, buf.take(n as int), rand);
            if let Ok((s2, evs)) = spec_step(cfg, tp, s1, buf.take(n as int), rand) {
                lemma_hello_drain(cfg, tp, s2, rand, acc + evs);
            }
        }
    }
}

proof fn lemma_drain_decreases_at(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, rand: Seq<u8>)
    requires
        spec_rank(s.phase) >= 1,
    ensures
        spec_step(cfg, tp, s, m, rand) matches Ok((n, _)) ==> spec_rank(n.phase) < spec_rank(s.phase),
{
    hide(crate::client_hello::rfc_client_hello);
    hide(crate::negotiate::rfc_negotiate);
}

/// A complete handshake read bytes of the client's at Handshake (its Finished).
pub proof fn lemma_done_read(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, ci: Seq<u8>, ch: Seq<u8>, rand: Seq<u8>, evs: Seq<SpecTlsEvent>)
    requires
        hs_ran(cfg, tp, s, ci, ch, rand, evs),
        s.phase is Complete,
    ensures
        ch.len() > 0,
{
    hide(spec_step);
    let s0 = spec_with_reader(hs_start(), Level::Initial, ci);
    lemma_hello_drain(cfg, tp, s0, rand, seq![]);
}

} // verus!
