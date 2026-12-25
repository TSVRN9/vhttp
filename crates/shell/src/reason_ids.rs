//! A packet left out as not the connection's (`quic::api_spec::refusals::not_ours`), in the words of the life's acts when the packet's turn came: its connection
//! ID is out of use, its keys are gone, or it came where or as no client sends it (master clause E4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::{lemma_took_alike, took};
use crate::credit::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::slot_told;
use crate::left::*;
use crate::master::errors::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::sent::*;
use crate::master::*;
use crate::outs::*;
use crate::record::*;
use crate::sourced::from_source;
use crate::theorem::*;
use crate::whys::*;
use crate::why_run::first_rx;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::refusals::{id_out, lemma_got_pns, not_ours, took_kind};
use quic::api_spec::acks::rx_has;
use quic::api_spec::turn_why::*;
use quic::conn::ids_of;
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::rfc_conn::{conn_tied, ends_of, frames_of, id_given, log_frames, marked_pkts, rx_of, RxFr};
use quictls::api_spec::qs_acts::{done_at, got_pkts};
use quictls::api_spec::qs_acts::gone;
use quictls::api_spec::qs_link::ends_told;
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_tp::tp_source;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// ---- the frames ------------------------------------------------------------------------------------------------------------

proof fn lemma_times_none(fs: Seq<Fr>, f: SpecFrame, g: Seq<RxFr>)
    requires
        crate::judged::alike(g, fs),
        times_in(fs, f) > 0,
    ensures
        frames_of(g).contains(f),
    decreases fs.len(),
{
    let n = fs.len() - 1;
    if fs.last().f == f {
        assert(frames_of(g)[n] == g[n].f);
    } else {
        let u = g.drop_last();
        assert forall|i: int| 0 <= i < u.len() implies (#[trigger] u[i]).k == fs.drop_last()[i].k && u[i].f == fs.drop_last()[i].f by {
            assert(u[i] == g[i]);
        }
        lemma_times_none(fs.drop_last(), f, u);
        let i = choose|i: int| 0 <= i < frames_of(u).len() && frames_of(u)[i] == f;
        assert(frames_of(g)[i] == f);
    }
}

proof fn lemma_times_some(fs: Seq<Fr>, f: SpecFrame, i: int)
    requires
        0 <= i < fs.len(),
        fs[i].f == f,
    ensures
        times_in(fs, f) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        lemma_times_some(fs.drop_last(), f, i);
    }
}

/// A frame of the record is one the acts took in.
proof fn lemma_taken_in(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, f: SpecFrame)
    requires
        took(h, a, rx),
        frames_of(rx_of(rx)).contains(f),
    ensures
        times_in(frames_in(h, a), f) > 0,
{
    lemma_took_alike(h, a, rx);
    let i = choose|i: int| 0 <= i < frames_of(rx_of(rx)).len() && frames_of(rx_of(rx))[i] == f;
    assert(rx_of(rx)[i].f == f);
    lemma_times_some(frames_in(h, a), f, i);
}

proof fn lemma_id_listed(s: Seq<SpecFrame>, i: int)
    requires
        0 <= i < s.len(),
        s[i] is NewConnectionId,
    ensures
        ids_of(s).contains((s[i]->NewConnectionId_seq, s[i]->NewConnectionId_cid)),
    decreases s.len(),
{
    let u = s.drop_last();
    let x = (s[i]->NewConnectionId_seq, s[i]->NewConnectionId_cid);
    if i < s.len() - 1 {
        lemma_id_listed(u, i);
        let j = choose|j: int| 0 <= j < ids_of(u).len() && ids_of(u)[j] == x;
        assert(ids_of(s)[j] == x);
    } else {
        assert(ids_of(s)[ids_of(u).len() as int] == x);
    }
}

// ---- an ID given ------------------------------------------------------------------------------------------------------------

/// The long headers of `b` carry the ID that the transport parameters `tp` name.
#[verifier::opaque]
pub open spec fn heads_from(tp: Seq<u8>, b: Seq<Act>) -> bool {
    forall|i: int, k: int| #![trigger b[i]->Sent_ps[k]]
        0 <= i < b.len() && b[i] is Sent && 0 <= k < b[i]->Sent_ps.len() ==> b[i]->Sent_ps[k].kind is OneRtt || tp_source(tp, b[i]->Sent_ps[k].scid)
}

pub proof fn lemma_heads(z: Life, b: Seq<Act>, x: int)
    requires
        from_source(z),
        b.is_prefix_of(z.acts),
        0 <= x <= b.len(),
    ensures
        heads_from(z.tp, b.take(x)),
{
    reveal(from_source);
    reveal(heads_from);
    let a = b.take(x);
    assert forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]]
        0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() implies a[i]->Sent_ps[k].kind is OneRtt || tp_source(z.tp, a[i]->Sent_ps[k].scid) by {
        assert(z.acts[i] == a[i]);
        assert(z.acts[i]->Sent_ps[k] == a[i]->Sent_ps[k]);
    }
}

/// An ID the client was given in `a`, and had not retired, is one of the connection's by its number, and its record holds no RETIRE_CONNECTION_ID for that.
#[verifier::spinoff_prover]
proof fn lemma_given_numbered(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, c: Seq<u8>) -> (s: u64)
    requires
        given_in_use(h, a, c),
        heads_from(q.tls.tp, a),
        ends_told(q),
        sent_as(a, q.h3s.conn.out_log),
    ensures
        id_given(q.h3s.conn, s, c),
        times_in(frames_in(h, a), SpecFrame::RetireConnectionId(s)) == 0,
{
    let g = frames_in(h, a);
    let fs = frames_out(h, a);
    if times_in(g, SpecFrame::RetireConnectionId(0)) == 0 && exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        reveal(ends_told);
        reveal(heads_from);
        0
    } else {
        let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. } && cid == c && times_in(
            g,
            SpecFrame::RetireConnectionId(seq),
        ) == 0);
        lemma_out_log(h, a, q.h3s.conn.out_log);
        assert(bare(fs)[i] == fs[i].f);
        lemma_id_listed(bare(fs), i);
        fs[i].f->NewConnectionId_seq
    }
}

/// So one that is out of use at the packet's turn is not in use after the acts by then.
#[verifier::spinoff_prover]
proof fn lemma_id_gone(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int, c: Seq<u8>)
    requires
        took(h, a, rx_then(q, path, t, ps, taken, i)),
        sent_as(a, q.h3s.conn.out_log),
        heads_from(q.tls.tp, a),
        ends_told(q),
        conn_tied(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        0 <= i <= taken.len(),
        id_out(q.h3s.conn, ps, taken, i, c),
    ensures
        !given_in_use(h, a, c),
{
    if given_in_use(h, a, c) {
        let s = lemma_given_numbered(h, a, q, c);
        lemma_id_out_told(q.h3s.conn, path, t, ps, taken, i, s, c);
        lemma_taken_in(h, a, rx_then(q, path, t, ps, taken, i), SpecFrame::RetireConnectionId(s));
    }
}

// ---- the reasons ------------------------------------------------------------------------------------------------------------

/// A packet `p` that no client which keeps to RFC 9000 sends after `a`: to an ID that is not in use, or with keys that are gone (`misplaced`, without
/// the datagram's first ID).
pub open spec fn astray(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain) -> bool {
    ||| !(if p.kind is Initial { in_use(h, cfg, l, a, p.dcid) } else { given_in_use(h, a, p.dcid) })
    ||| discarded(h, cfg, l, a, p.kind)
}

/// An Initial in too short a datagram (RFC 9000 §14.1), or with another Source Connection ID than the client's first (§7.2).
pub open spec fn odd_initial(a: Seq<Act>, d: Seq<u8>, p: SpecPlain) -> bool {
    p.kind is Initial && (d.len() < quic::codes::MIN_INITIAL_DATAGRAM || p.scid != first_scid(a))
}

/// What the slot's connection and its life are by.
#[verifier::opaque]
pub open spec fn slot_facts(h: Seq<Ev>, l: Life, q: SpecQuicServer) -> bool {
    &&& ends_told(q)
    &&& conn_tied(q.h3s.conn)
    &&& q.h3s.conn.hs.ids@.client_scid == first_scid(l.acts)
    &&& q.h3s.conn.hs.ids@.odcid == l.odcid
    &&& q.tls.tp == l.tp
}

/// A Handshake packet among those processed is one among the acts.
#[verifier::spinoff_prover]
proof fn lemma_kind_taken(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, path: PathId, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int, k: PacketKind)
    requires
        took(h, a, rx_then(q, path, t, ps, taken, i)),
        0 <= i <= taken.len(),
        took_kind(ps, taken, i, k),
    ensures
        exists|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) matches Act::Opened { p, .. } && p.kind == k),
{
    let j = choose|j: int| 0 <= j < i && #[trigger] taken[j] && ps[j].kind == k;
    let u = taken.take(i);
    assert(u[j]);
    let rx = rx_then(q, path, t, ps, taken, i);
    let x = lemma_marked_at(path, t, q.h3s.conn.out_log.len(), ps, u, j);
    let r = q.h3s.conn.rx_log.len() + x;
    assert(rx[r] == marked_pkts(path, t, q.h3s.conn.out_log.len(), ps, u)[x]);
    assert(rx[r].p == ps[j]);
    lemma_got_pns(rx, k, ps[j].pn);
    assert(rx_has(rx, k, ps[j].pn));
    lemma_got_opened(h, a, rx, k, ps[j].pn);
}

proof fn lemma_marked_at(path: PathId, t: u64, s: nat, ps: Seq<SpecPlain>, u: Seq<bool>, j: int) -> (x: int)
    requires
        0 <= j < u.len(),
        u[j],
    ensures
        0 <= x < marked_pkts(path, t, s, ps, u).len(),
        marked_pkts(path, t, s, ps, u)[x].p == ps[j],
    decreases u.len(),
{
    let m = marked_pkts(path, t, s, ps, u.drop_last());
    if j == u.len() - 1 {
        m.len() as int
    } else {
        lemma_marked_at(path, t, s, ps, u.drop_last(), j)
    }
}

/// Of a packet to the first packet's ID.
#[verifier::spinoff_prover]
pub proof fn lemma_not_ours(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, path: PathId, d: Seq<u8>, t: u64, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int)
    requires
        slot_facts(h, l, q),
        opens_ready(q),
        q.h3s.conn.v_phase_spec() is Open,
        took(h, a, rx_then(q, path, t, ps, taken, i)),
        sent_as(a, q.h3s.conn.out_log),
        heads_from(l.tp, a),
        0 <= i < taken.len() == ps.len(),
        d.len() <= usize::MAX,
        !gone(q.tls.cfg, q.tls.tp, q.log, ps[i].kind),
        ps[i].kind is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log),
        not_ours(q.h3s.conn, path, d.len() as usize, ps, taken, i),
        ps[i].dcid == ps[0].dcid,
    ensures
        astray(h, cfg, l, a, ps[i]) || odd_initial(l.acts, d, ps[i]) || !(ps[i].kind is OneRtt) && path != q.h3s.conn.hs.hs_path,
{
    reveal(slot_facts);
    let p = ps[i];
    let c = q.h3s.conn;
    lemma_kept_live(q, p.kind);
    quictls::api_spec::qs_keyed::lemma_live3(c);
    if p.kind is Initial && took_kind(ps, taken, i, PacketKind::Handshake) {
        lemma_kind_taken(h, a, q, path, t, ps, taken, i, PacketKind::Handshake);
        assert(discarded(h, cfg, l, a, PacketKind::Initial));
    } else if id_out(c, ps, taken, i, p.dcid) {
        lemma_id_gone(h, a, q, path, t, ps, taken, i, p.dcid);
    }
}

} // verus!
