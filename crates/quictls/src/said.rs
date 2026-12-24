//! The bytes of a datagram `transmit` returned, down from the application: its STREAM frames carry what h3 emitted on their
//! streams (`dgram_said`), and the packets they are in are the ones sealed into the datagram (`transmit_step`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_ensures::h3s_own_ok;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::h3s_said::{dgram_said, em_fits, frame_said, lemma_frame_said};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::streams::frame_written;

verus! {

/// `transmit`'s datagram says only what h3 emitted before the call, which emits nothing itself.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_said(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
        h3s_held_ok(old.h3s),
        h3s_own_ok(old.h3s),
        em_fits(old.h3s),
    ensures
        dgram_said(old.h3s.emitted, new.h3s.conn.v_out_log().last()),
        new.h3s.emitted == old.h3s.emitted,
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some
        && (dg matches Some(x) ==> Some(p) == Some(x.path));
    let d = dg->0;
    assert(new.h3s.conn.v_out_log().last() == d);
    assert forall|k: int, j: int| 0 <= k < d.packets.len() && 0 <= j < d.packets[k].frames.len() implies frame_said(
        old.h3s.emitted,
        #[trigger] d.packets[k].frames[j],
    ) by {
        if m == i {
            assert(frame_written(m.h3s.conn.v_streams_view(), d.packets[k].frames[j]));
            lemma_frame_said(old.h3s, d.packets[k].frames[j]);
        } else {
            // The AEAD's limit closed the connection first: only the close goes out.
            assert(m.h3s.conn.v_phase_spec() is Closing);
            assert(d.packets[k].frames[j] is ConnectionClose);
        }
    }
}

} // verus!
