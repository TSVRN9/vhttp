//! D2 for the client's unidirectional streams (RFC 9114 §6.2, RFC 9204 §4.2), over the server's own lives: an open connection has read no
//! error on its control stream, a QPACK stream or a push stream (quic `h3s_fine`), and whatever a transmit sent but closes it sent for a
//! connection that was open. So once a life has read such an error, every datagram of it is its CONNECTION_CLOSE only (`uni_ends`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::*;
use crate::credit::sends_from;
use crate::exact::*;
use crate::h3_run::*;
use crate::h3_run::bare;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::uncut::*;
use crate::why_run::*;
use crate::wrote::*;
use h3::api_spec::h3_refused::{rfc_h3_close, rfc_seen};
use h3::uni::{rfc_uni_stream, UniKind};
use quic::api_spec::h3s_closes::heard_seen;
use quic::frame::SpecFrame;
use quic::h3s_cut::{read_of, read_upto};
use quic::h3s_fine::{lemma_uni_fine, uni_fine};
use quic::h3s_rxall::h3s_read;
use quic::route::ConnId;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::qsg::got::*;

verus! {

/// What the acts `a` say was read of the client's unidirectional stream `x`, in the frames of the log `log`, is bytes that came, and is
/// no error.
pub open spec fn quiet_on(log: Seq<TlsCall>, a: Seq<Act>, x: u64) -> bool {
    let (fs, r) = (got_frames(log, 0), read_by(a));
    &&& read_upto((0nat, false), fs, r, x)
    &&& x % 4 == 2 ==> rfc_uni_stream(read_of(fs, r)(x), r(x).1, heard_seen(read_of(fs, r), x)).1 is None
}

#[verifier::opaque]
pub open spec fn quiet(log: Seq<TlsCall>, a: Seq<Act>) -> bool {
    &&& forall|x: u64| #[trigger] quiet_on(log, a, x)
    // nor was a critical stream closed by a frame
    &&& uncut(log, read_by(a))
}

/// So it is of the life that an open connection leads.
#[verifier::spinoff_prover]
pub proof fn lemma_open_quiet(s: SpecServer, w: World, c: ConnId)
    requires
        heard_ok(s, w),
        all_led(s, w),
        h3_told(s, w),
        slots_held(s),
        w.who.contains_key(c),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(w.ls[w.who[c]].acts, x) == (0nat, false),
    ensures
        quiet(s.slots[c].q.log, w.ls[w.who[c]].acts),
{
    let (q, a) = (s.slots[c].q, w.ls[w.who[c]].acts);
    let (fs, r) = (got_frames(q.log, 0), read_by(a));
    let hd = read_of(fs, r);
    assert(h3_at(a, q) && streams_took_log(q.h3s.conn, q.log)) by {
        reveal(h3_told);
        reveal(slots_logged);
    }
    assert(quic::h3_server_api::h3s_held_ok(q.h3s));
    assert forall|x: u64| x % 2 == 0 implies #[trigger] hd(x) == q.h3s.v_heard(x) && r(x) == h3s_read(q.h3s, x) && read_upto((0nat, false), fs, r, x) by {
        reveal(h3_at);
        assert(says_of(a, q, x));
        lemma_log_read(q, x);
    }
    assert forall|x: u64| #[trigger] quiet_on(q.log, a, x) by {
        if x % 2 == 1 {
            assert(h3_read(a, x) == (0nat, false));
        } else {
            assert(hd(x) == q.h3s.v_heard(x));
            if x % 4 == 2 {
                lemma_uni_fine(q.h3s, x);
                assert(uni_fine(q.h3s, x));
                lemma_seen_even(q.h3s.heard, hd, x);
            }
        }
    }
    assert(uncut(q.log, r)) by {
        assert(slot_told(s.hist, s.cfg, w.ls[w.who[c]], q)) by { reveal(heard_ok) }
        assert(led_ok(w.ls[w.who[c]], q)) by { reveal(all_led) }
        lemma_open_uncut(s.hist, s.cfg, w.ls[w.who[c]], q, r);
    }
    reveal(quiet);
}

/// It stays while the log and the reads do.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_kept(log: Seq<TlsCall>, a: Seq<Act>, b: Seq<Act>)
    requires
        quiet(log, a),
        forall|x: u64| #[trigger] h3_read(b, x) == h3_read(a, x),
    ensures
        quiet(log, b),
{
    reveal(quiet);
    assert(read_by(b) =~= read_by(a)) by {
        assert forall|x: u64| #[trigger] read_by(b)(x) == read_by(a)(x) by {
            assert(h3_read(b, x) == h3_read(a, x));
        }
    }
    assert forall|x: u64| #[trigger] quiet_on(log, b, x) by {
        assert(quiet_on(log, a, x));
    }
}

/// And as the life only sends.
pub proof fn lemma_quiet_sends(log: Seq<TlsCall>, a: Seq<Act>, b: Seq<Act>)
    requires
        quiet(log, a) || quiet(log, b),
        a.is_prefix_of(b),
        sends_from(b, a.len() as int),
    ensures
        quiet(log, a) && quiet(log, b),
{
    assert forall|x: u64| #[trigger] h3_read(b, x) == h3_read(a, x) by {
        assert(unsaid(a, b)) by {
            assert forall|m: int| a.len() <= m < b.len() implies !is_said(#[trigger] b[m]) by {
                assert(b[m] is Sent);
            }
        }
        lemma_unsaid_read(a, b, x);
    }
    if quiet(log, a) {
        lemma_quiet_kept(log, a, b);
    } else {
        lemma_quiet_kept(log, b, a);
    }
}

/// Then no unidirectional stream must end the life.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_judged(h: Seq<Ev>, l: Life, a: Seq<Act>, log: Seq<TlsCall>)
    requires
        quiet(log, a),
        norm(raw(h, a)) == norm(log),
    ensures
        !uni_ends(h, l, a),
        !critical_ends(h, a),
{
    let fs = got_frames(log, 0);
    lemma_bare_frames(h, a);
    lemma_norm_frames(raw(h, a));
    lemma_norm_frames(log);
    assert(fs == bare(frames_in(h, a)));
    let hd = read_of(fs, read_by(a));
    assert forall|y: u64| #[trigger] hd(y) == read_bytes(h, a, y) by {
        reveal(quiet);
        assert(quiet_on(log, a, y));
        lemma_read_same(h, a, fs, y);
    }
    assert(uncut(log, read_by(a))) by { reveal(quiet) }
    lemma_uncut_judged(h, a, log, read_by(a));
    if uni_ends(h, l, a) {
        let (x, c) = choose|x: u64, c: u64| x % 4 == 2 && h3_read(a, x).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), x, h3_read(a, x).1, c);
        reveal(quiet);
        assert(quiet_on(log, a, x));
        lemma_read_id(a, x);
        assert(hd(x) == read_bytes(h, a, x));
        lemma_opened_same(h, l, a, hd, x, UniKind::Control);
        lemma_opened_same(h, l, a, hd, x, UniKind::QpackEncoder);
        lemma_opened_same(h, l, a, hd, x, UniKind::QpackDecoder);
        assert(heard_seen(hd, x) == rfc_seen(h3_seen(h, l, a), x));
        assert(false);
    }
}

} // verus!
