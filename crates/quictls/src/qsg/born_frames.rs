//! A first datagram's packets are Initial packets: the server has no other keys when it takes them (RFC 9001 §5.2), and
//! TLS has given none. So none has a PATH_RESPONSE or a frame that has us retire a connection ID (RFC 9000 §12.4).
use vstd::prelude::*;

use super::born_rtt::{lemma_born_mid, lemma_born_same, unprobed_log};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_held::{installs, log_ext};
use crate::api_spec::qs_kp::*;
use quic::aead::SpecKeyPair;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, rx_ext, rx_from};
use crate::api_spec::qs_view::*;
use crate::glue::TlsCall;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::{frame_permitted, frames_received, PacketKind};
use quic::permitted::lemma_unprotected_permitted;
use quic::tp::TransportParams;
use tls::config::SpecCertChain;
use tls::flight::Level;
use crate::api_spec::qs_tls::tls_fold;

verus! {

/// No PATH_RESPONSE and no frame that has us retire.
pub open spec fn plain_frames(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is PathResponse) && !quic::conn::retires(fs[j])
}

/// Without keys installed the only keys are the Initial ones.
proof fn lemma_only_initial(a: Seq<TlsCall>, k: PacketKind, g: nat, key: SpecKeyPair)
    requires
        key_is(a, k, g, key),
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Installed),
    ensures
        k is Initial,
{
    reveal(key_is);
    assert(forall|l: Level, i: int| !#[trigger] installs(a, i, l));
}

/// ... whose packets have neither frame.
proof fn lemma_initial_plain(fs: Seq<SpecFrame>)
    requires
        frames_received(fs, PacketKind::Initial),
    ensures
        plain_frames(fs),
{
    assert forall|j: int| 0 <= j < fs.len() implies !((#[trigger] fs[j]) is PathResponse) && !quic::conn::retires(fs[j]) by {
        assert(frame_permitted(quic::frame::spec_frame_type(fs[j]), PacketKind::Initial));
    }
}

/// A packet taken after entries none of which installed keys has an Initial packet's frames.
#[verifier::spinoff_prover]
proof fn lemma_got_initial(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, n: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= n < log.len(),
        log[n] is Got,
        forall|i: int| 0 <= i < n ==> !(#[trigger] log[i] is Installed),
    ensures
        plain_frames(log[n]->Got_p.frames),
{
    hide(tls_fold);
    hide(key_is);
    hide(gone);
    hide(done_at);
    hide(frames_received);
    reveal(acts_ok);
    let a = log.take(n);
    assert(may_follow(cfg, tp, a, log[n]));
    if let TlsCall::Got { d, off, gen, seen, p } = log[n] {
        reveal(got_ok);
        let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && (removed(a, d, off, seen, p.kind, key)
            matches Ok((Some(q), _)) && q == p);
        assert(key_is(a, p.kind, gen, key)) by {
            reveal(may_take);
        }
        assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Installed) by {
            assert(a[i] == log[i]);
        }
        lemma_only_initial(a, p.kind, gen, key);
        lemma_unprotected_permitted(d, off, p.kind, key, largest_got(a.take(seen as int), p.kind));
        lemma_initial_plain(p.frames);
    }
}

/// Each packet the log `b` says was taken is one of its entries.
proof fn lemma_pkts_got(b: Seq<TlsCall>, j: int) -> (i: int)
    requires
        0 <= j < got_pkts(b).len(),
    ensures
        0 <= i < b.len(),
        b[i] matches TlsCall::Got { p, .. } && p == got_pkts(b)[j],
    decreases b.len(),
{
    let x = b.drop_last();
    if b.last() is Got && j == got_pkts(x).len() {
        b.len() - 1
    } else {
        let i = lemma_pkts_got(x, j);
        assert(x[i] == b[i]);
        i
    }
}

/// The connection a first datagram made took no PATH_RESPONSE and nothing that has us retire.
#[verifier::spinoff_prover]
pub proof fn lemma_born_frames(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        unprobed_log(q.log),
        q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(q.h3s.conn.rx_log.last()),
{
    assert(acts_ok(q.tls.cfg, q.tls.tp, q.log)) by {
        reveal(accepted_ok);
    }
    let (k, c, s1, s2) = lemma_born_mid(d, path, now, r, tp, q, ev);
    assert(born_logged(s1, d) && crate::api_spec::qs_kp::born_told(d, path, now, r, tp, q, ev, k, c, s1, s2)) by {
        reveal(accept_mid_kp);
    }
    lemma_born_same(d, path, now, r, tp, q, ev, k, c, s1, s2);
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    let n = s1.log.len() as int;
    assert(rx_ext(a, s1.log, d) && crate::api_spec::qs_link::pkts_told(s1)) by {
        reveal(born_logged);
    }
    reveal(rx_ext);
    assert(log_ext(s1.log, q.log) && forall|i: int| n <= i < q.log.len() ==> !((#[trigger] q.log[i]) is Got)) by {
        reveal(crate::api_spec::qs_heard::log_by);
    }
    assert(n <= q.log.len() && s1.log =~= q.log.take(n)) by {
        reveal(log_ext);
    }
    assert forall|i: int| 0 <= i < n implies !((#[trigger] q.log[i]) is Installed) by {
        assert(q.log[i] == s1.log[i]);
        if i >= 1 {
            assert(rx_from(s1.log[i], d));
        } else {
            reveal(log_ext);
            assert(s1.log[0] == a[0]);
        }
    }
    assert forall|i: int| 0 <= i < q.log.len() && (#[trigger] q.log[i]) is Got implies plain_frames(q.log[i]->Got_p.frames) by {
        lemma_got_initial(q.tls.cfg, q.tls.tp, q.log, i);
    }
    assert(unprobed_log(q.log)) by {
        assert forall|i: int| 0 <= i < q.log.len() implies (#[trigger] q.log[i] matches TlsCall::Got { p, .. }
            ==> super::born_rtt::unprobed(p.frames)) by {
            if q.log[i] is Got {
                assert(plain_frames(q.log[i]->Got_p.frames));
            }
        }
    }
    let rx = q.h3s.conn.rx_log;
    if rx.len() > 0 {
        assert(rx == s1.h3s.conn.rx_log);
        let j = rx.len() - 1;
        assert(got_pkts(s1.log).len() == rx.len() && got_pkts(s1.log)[j] == rx[j].p) by {
            reveal(crate::api_spec::qs_link::pkts_told);
            assert(crate::api_spec::qs_link::rx_pkts(s1.h3s.conn)[j] == rx[j].p);
        }
        let i = lemma_pkts_got(s1.log, j);
        assert(q.log[i] == s1.log[i]);
        assert(plain_frames(q.log[i]->Got_p.frames));
        assert(!quic::rfc_conn::pkt_retires(rx.last()));
    }
}

} // verus!
