//! The PATH_CHALLENGE and PATH_RESPONSE frames of packets, datagrams and logs, counted alike by quic's specs and by the acts (RFC 9000 §8.2.2).
//! What a life owes by address is in `echo_from.rs`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::v_count_ch;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frame, path_frames, paths_sent};
#[cfg(verus_keep_ghost)]
use quic::conn::owed_ch;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::marked_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;

verus! {

proof fn lemma_resp_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        resp_n(a + b) == resp_n(a) + resp_n(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_resp_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

proof fn lemma_resp_zero(fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !(#[trigger] fs[i] is PathResponse),
    ensures
        resp_n(fs) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !(#[trigger] fs.drop_last()[i] is PathResponse) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_resp_zero(fs.drop_last());
    }
}

proof fn lemma_resp_packets(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> !path_frame(#[trigger] ps[i].frames[j]),
    ensures
        resp_n(bare(frames_of(now, to, ps))) == 0,
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(bare(frames_of(now, to, ps)) =~= Seq::empty());
    } else {
        let (qs, p) = (ps.drop_last(), ps.last());
        assert forall|i: int, j: int| 0 <= i < qs.len() && 0 <= j < qs[i].frames.len() implies !path_frame(#[trigger] qs[i].frames[j]) by {
            assert(qs[i] == ps[i]);
        }
        lemma_resp_packets(now, to, qs);
        let f = frs(p.kind, p.pn, now, to, p.frames);
        assert(bare(f) =~= p.frames);
        assert forall|j: int| 0 <= j < p.frames.len() implies !(#[trigger] p.frames[j] is PathResponse) by {
            assert(!path_frame(ps[ps.len() - 1].frames[j]));
        }
        lemma_resp_zero(p.frames);
        lemma_bare_cat(frames_of(now, to, qs), f);
        lemma_resp_cat(bare(frames_of(now, to, qs)), bare(f));
    }
}

/// The PATH_RESPONSEs of a datagram's packets are those of `path_frames`.
pub proof fn lemma_resp_dgram(now: u64, to: Addr, d: SpecOutDatagram)
    requires
        path_frames(d).len() > 0 || forall|i: int, j: int|
            0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j]),
    ensures
        resp_n(bare(frames_of(now, to, d.packets))) == resp_n(path_frames(d)),
{
    let ps = d.packets;
    if path_frames(d).len() > 0 {
        let p = ps.last();
        assert(p == ps[0]);
        assert(frames_of(now, to, ps.drop_last()) =~= Seq::empty());
        assert(bare(frames_of(now, to, ps)) =~= p.frames);
    } else {
        lemma_resp_packets(now, to, ps);
        assert(path_frames(d) =~= Seq::empty());
    }
}

/// A connection that nothing came to.
// ---- Read off the acts.

pub proof fn lemma_count_app(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        v_count_ch(a + b) == v_count_ch(a) + v_count_ch(b),
    decreases b.len(),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(a + b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(b);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_count_app(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

pub proof fn lemma_count_log(l: Seq<RxPkt>)
    ensures
        v_count_ch(plain_frames(l.map_values(|x: RxPkt| x.p))) == ch_all(l),
    decreases l.len(),
{
    let ps = l.map_values(|x: RxPkt| x.p);
    if l.len() == 0 {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(plain_frames(ps));
    } else {
        lemma_count_log(l.drop_last());
        assert(ps.drop_last() =~= l.drop_last().map_values(|x: RxPkt| x.p));
        lemma_count_app(plain_frames(ps.drop_last()), ps.last().frames);
    }
}

/// The PATH_CHALLENGE frames of a packet, as the master counts them.
pub proof fn lemma_count_ch(fs: Seq<SpecFrame>)
    ensures
        fs.filter(|f: SpecFrame| f is PathChallenge).len() == v_count_ch(fs),
    decreases fs.len(),
{
    reveal(Seq::filter);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(fs);
    if fs.len() > 0 {
        lemma_count_ch(fs.drop_last());
    }
}

pub proof fn lemma_ch_app(l: Seq<RxPkt>, path: PathId, t: u64, s: nat, ps: Seq<quic::datagram::SpecPlain>, u: Seq<bool>)
    ensures
        ch_all(l + marked_pkts(path, t, s, ps, u)) == ch_all(l) + quic::api_spec::refusals::took_ch(ps, u),
    decreases u.len(),
{
    let m = marked_pkts(path, t, s, ps, u);
    if u.len() == 0 {
        assert(l + m =~= l);
    } else {
        lemma_ch_app(l, path, t, s, ps, u.drop_last());
        let r = marked_pkts(path, t, s, ps, u.drop_last());
        if u.last() {
            assert((l + m).drop_last() =~= l + r);
            assert((l + m).last().p == ps[u.len() - 1]);
        }
    }
}

} // verus!
