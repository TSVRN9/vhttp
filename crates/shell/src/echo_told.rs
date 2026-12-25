//! RFC 9000 §8.2.2 over the lives: a connection that is open owes no more PATH_RESPONSEs than its life opened PATH_CHALLENGEs and has
//! not answered. quic says it of each call (`echoes_fed`, `echoes_out`); summed over the paths it is a count of frames, which the acts
//! hold (`echoes_all`). With it `whys` says from the acts why a packet's challenges found no room.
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

/// The PATH_CHALLENGE frames that `a` opened and has not answered, of all addresses together.
pub open spec fn echoes_all(h: Seq<Ev>, a: Seq<Act>) -> int {
    frames_in(h, a).filter(|y: Fr| y.f is PathChallenge).len() - frames_out(h, a).filter(|y: Fr| y.f is PathResponse).len()
}

/// Connection `c`, if it is open, owes at most what came to it less what the acts `a` answered.
#[verifier::opaque]
pub open spec fn echoes_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> owes_all(c) + resp_n(bare(frames_out(h, a))) <= ch_all(c.rx_log)
}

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
proof fn lemma_resp_dgram(now: u64, to: Addr, d: SpecOutDatagram)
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
pub proof fn lemma_echo_none(h: Seq<Ev>, c: SpecConn)
    requires
        forall|q: PathId| #[trigger] owed_ch(c, q) == 0,
        c.rx_log.len() == 0,
    ensures
        echoes_told(h, Seq::empty(), c),
{
    reveal(echoes_told);
    lemma_owes_none(c);
    assert(bare(frames_out(h, Seq::<Act>::empty())) =~= Seq::empty());
}

/// A step that sends nothing.
pub proof fn lemma_echo_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn)
    requires
        echoes_told(h, a, c),
        echoes_fed(c, c2),
        frames_out(h, b) == frames_out(h, a),
    ensures
        echoes_told(h, b, c2),
{
    reveal(echoes_told);
    if c2.v_phase_spec() is Open {
        lemma_owes_fed(c, c2);
    }
}

/// One datagram sent.
pub proof fn lemma_echo_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, d: SpecOutDatagram)
    requires
        echoes_told(h, a, c),
        conn_polled(c, c2, Some(d), c2.now),
        x is Sent,
        x->Sent_ps == d.packets,
    ensures
        echoes_told(h, a.push(x), c2),
{
    reveal(echoes_told);
    let e = h[x->Sent_at];
    let (f, g) = (frames_out(h, a), frames_of(ev_now(e), ev_peer(e), d.packets));
    assert(a.push(x).drop_last() =~= a);
    assert(frames_out(h, a.push(x)) == f + g);
    lemma_bare_cat(f, g);
    lemma_resp_cat(bare(f), bare(g));
    assert(path_frames(d).len() > 0 || forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j])) by {
        reveal(paths_sent);
    }
    lemma_resp_dgram(ev_now(e), ev_peer(e), d);
    lemma_owes_out(c, c2, Some(d));
}

// ---- Read off the acts.

proof fn lemma_count_app(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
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

proof fn lemma_count_log(l: Seq<RxPkt>)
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

proof fn lemma_count_in(fs: Seq<Fr>)
    ensures
        fs.filter(|y: Fr| y.f is PathChallenge).len() == v_count_ch(bare(fs)),
    decreases fs.len(),
{
    reveal(Seq::filter);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(bare(fs));
    if fs.len() > 0 {
        lemma_count_in(fs.drop_last());
        assert(bare(fs).drop_last() =~= bare(fs.drop_last()));
    }
}

proof fn lemma_count_out(fs: Seq<Fr>)
    ensures
        fs.filter(|y: Fr| y.f is PathResponse).len() == resp_n(bare(fs)),
    decreases fs.len(),
{
    reveal(Seq::filter);
    if fs.len() > 0 {
        lemma_count_out(fs.drop_last());
        assert(bare(fs).drop_last() =~= bare(fs.drop_last()));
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

/// What an open connection owes on a path is no more than the acts have unanswered.
pub proof fn lemma_echo_acts(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, q: PathId)
    requires
        echoes_told(h, a, c),
        c.v_phase_spec() is Open,
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
    ensures
        owed_ch(c, q) <= echoes_all(h, a),
{
    reveal(echoes_told);
    lemma_owes_one(c, q);
    lemma_count_log(c.rx_log);
    lemma_count_in(frames_in(h, a));
    lemma_count_out(frames_out(h, a));
}

proof fn lemma_ch_app(l: Seq<RxPkt>, path: PathId, t: u64, s: nat, ps: Seq<quic::datagram::SpecPlain>, u: Seq<bool>)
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

/// In the midst of a datagram: `b` goes on from `a`, sent nothing, and opened the packets that `u` marks. What the connection owes on a path, and
/// what those packets brought, is no more than `b` has unanswered.
#[verifier::spinoff_prover]
pub proof fn lemma_echo_at(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, path: PathId, t: u64, ps: Seq<quic::datagram::SpecPlain>, u: Seq<bool>)
    requires
        echoes_told(h, a, c),
        c.v_phase_spec() is Open,
        crate::record::sent_as(a, c.out_log),
        crate::record::sent_as(b, c.out_log),
        crate::closing_frame::took(h, b, c.rx_log + marked_pkts(path, t, c.out_log.len(), ps, u)),
    ensures
        owed_ch(c, path) + quic::api_spec::refusals::took_ch(ps, u) <= echoes_all(h, b),
{
    reveal(echoes_told);
    let rx = c.rx_log + marked_pkts(path, t, c.out_log.len(), ps, u);
    lemma_owes_one(c, path);
    lemma_ch_app(c.rx_log, path, t, c.out_log.len(), ps, u);
    lemma_count_log(rx);
    lemma_out_log(h, a, c.out_log);
    lemma_out_log(h, b, c.out_log);
    lemma_in_raw(h, b);
    lemma_count_in(frames_in(h, b));
    lemma_count_out(frames_out(h, b));
}

} // verus!
