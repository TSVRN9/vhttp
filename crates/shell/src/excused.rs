//! `master::received_ok` over the lives, the other half of `met_run.rs`: where a packet that opens under keys of its life is no act of it, the
//! reason in the words of the history and the life's own acts (`excused`), none of the server's state.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closing_frame::took;
use crate::credit::*;
#[cfg(verus_keep_ghost)]
use crate::echo_from::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::slot_told;
use crate::left::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::opens_here::*;
use crate::over::over_since;
use crate::reason_ids::*;
use crate::record::*;
use crate::theorem::*;
use crate::second_out::to_another;
use crate::whys::*;
use quic::api_spec::refusals::*;
#[cfg(verus_keep_ghost)]
use quic::walk_own::first_id;
use quic::conn::{no_room, owed_ch};
use quic::datagram::{PathId, SpecPlain};
use quic::path::MAX_RESPONSES;
use quic::payload::PacketKind;
use quic::rfc_conn::{marked_pkts, rx_time};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_tp::tp_source;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_where::*;

verus! {

/// After the acts `a` of life `l` the packet `p` is not to be processed: its ID or its keys are out of use (`astray`), its number was opened
/// before or is one the record of numbers cannot take (RFC 9000 §12.3, §13.2.3), or its PATH_CHALLENGEs are more than are kept to answer (§8.2.2;
/// with those its address `from` waits to have answered).
pub open spec fn turned_away(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, from: Addr, p: SpecPlain) -> bool {
    ||| astray(h, cfg, l, a, p)
    ||| was_opened(a, p.kind, p.pn)
    ||| full_record(h, a, p.kind, p.pn)
    ||| echoes_due(h, a, from) + quic::api_spec::conn_vocab::v_count_ch(p.frames) > MAX_RESPONSES
}

/// At its turn, `x` acts into `b`: only packets in front of it were opened since `a`.
pub open spec fn turned_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain, x: int) -> bool {
    came_to(h, cfg, l, a, b, d, off, x) && turned_away(h, cfg, l, b.take(x), from, p)
}

/// Why the packet `p` at `off` of the datagram `d`, that came from `from` when life `l` had done `a`, is none of the acts up to `b`:
/// it is to another ID than the datagram's first packet (§12.2); it is an Initial as no client sends it; it is of the handshake and came from elsewhere than the life's
/// first datagram (§9); or it was turned away when its turn came, which for one in error (`bad`) is after all others of the datagram; or it is in error
/// and another is behind it. A packet that opens has no excuse in one that does not (§12.2: each is processed individually).
pub open spec fn excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, from: Addr, off: nat, p: SpecPlain, bad: bool) -> bool {
    ||| to_another(d, p.dcid)
    ||| bad && before_error(h, cfg, l, a, d, off)
    ||| odd_initial(l.acts, d, p)
    ||| !(p.kind is OneRtt) && from != ev_peer(h[born(l)])
    ||| exists|x: int| #[trigger] turned_at(h, cfg, l, a, b, d, from, judged_after(d, off, bad), p, x)
}

/// What is known of the connection and its life when the datagram came.
#[verifier::opaque]
pub open spec fn turn_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, b: Seq<Act>, path: PathId, from: Addr) -> bool {
    let c = q.h3s.conn;
    &&& stands(h, cfg, l, q) && n.h3s.conn.v_phase_spec() is Open
    &&& heard_on(h, q, n, l.acts, b) && rx_same_pkts(q) && rx_same_pkts(n)
    &&& slot_facts(h, l, q) && opens_ready(q)
    &&& heads_from(l.tp, b)
    &&& echoes_at(h, l.acts, c, path, from) && only_from(h, b, l.acts.len() as int, from)
    &&& !no_room(c, path)
    &&& path != c.hs.hs_path ==> from != ev_peer(h[born(l)])
}

proof fn lemma_heads_take(tp: Seq<u8>, b: Seq<Act>, x: int)
    requires
        heads_from(tp, b),
        0 <= x <= b.len(),
    ensures
        heads_from(tp, b.take(x)),
{
    reveal(heads_from);
    let a = b.take(x);
    assert forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]]
        0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() implies a[i]->Sent_ps[k].kind is OneRtt || tp_source(tp, a[i]->Sent_ps[k].scid) by {
        assert(b[i] == a[i]);
        assert(b[i]->Sent_ps[k] == a[i]->Sent_ps[k]);
    }
}

/// Keys that the life has not discarded, its connection has not.
proof fn lemma_held_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        stands(h, cfg, l, q),
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
    ensures
        !gone(q.tls.cfg, q.tls.tp, q.log, p.kind),
        p.kind is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log),
{
    reveal(stands);
    reveal(opens_under);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    lemma_not_gone(h, cfg, l, l.acts, q.log, p.kind);
}

/// The turn's own reason, by the arms of `dropped_for`.
proof fn lemma_turn_away(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, a: Seq<Act>, path: PathId, from: Addr, d: Seq<u8>, t: u64, ps: Seq<SpecPlain>,
    taken: Seq<bool>, i: int)
    requires
        stands(h, cfg, l, q),
        slot_facts(h, l, q),
        opens_ready(q),
        n.h3s.conn.v_phase_spec() is Open,
        echoes_at(h, l.acts, q.h3s.conn, path, from),
        l.acts.is_prefix_of(a),
        only_from(h, a, l.acts.len() as int, from),
        took(h, l.acts, q.h3s.conn.rx_log),
        !no_room(q.h3s.conn, path),
        took(h, a, rx_then(q, path, t, ps, taken, i)),
        sent_as(l.acts, q.h3s.conn.out_log),
        sent_as(a, q.h3s.conn.out_log),
        heads_from(l.tp, a),
        0 <= i < taken.len() == ps.len(),
        d.len() <= usize::MAX,
        !gone(q.tls.cfg, q.tls.tp, q.log, ps[i].kind),
        ps[i].kind is OneRtt ==> done_at(q.tls.cfg, q.tls.tp, q.log),
        ps[i].dcid == ps[0].dcid,
        dropped_for(q.h3s.conn, n.h3s.conn, path, d.len() as usize, t, ps, taken, i),
    ensures
        turned_away(h, cfg, l, a, from, ps[i]) || odd_initial(l.acts, d, ps[i]) || !(ps[i].kind is OneRtt) && path != q.h3s.conn.hs.hs_path,
{
    let c = q.h3s.conn;
    assert(c.v_phase_spec() is Open) by {
        reveal(stands);
    }
    let u = taken.take(i);
    if not_ours(c, path, d.len() as usize, ps, taken, i) {
        lemma_not_ours(h, cfg, l, a, q, path, d, t, ps, taken, i);
    } else if refused_for(rx_then(q, path, t, ps, taken, i), c.out_log, ps[i].kind, ps[i].pn) {
        lemma_refused_acts(h, a, rx_then(q, path, t, ps, taken, i), c.out_log, ps[i].kind, ps[i].pn);
    } else {
        reveal(dropped_for);
        assert(owed_ch(c, path) + took_ch(ps, u) + quic::api_spec::conn_vocab::v_count_ch(ps[i].frames) > MAX_RESPONSES);
        lemma_echo_at(h, l.acts, a, c, path, from, t, c.out_log.len(), ps, u);
    }
}

/// The header of a packet in error asks for no more than the packet.
proof fn lemma_head_away(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, from: Addr, p: SpecPlain, y: SpecPlain)
    requires
        same_head(p, y),
    ensures
        turned_away(h, cfg, l, a, from, y) ==> turned_away(h, cfg, l, a, from, p),
        odd_initial(l.acts, d, y) == odd_initial(l.acts, d, p),
        y.kind == p.kind && y.dcid == p.dcid,
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(Seq::empty());
}

/// A packet whose turn came and that the log did not take.
#[verifier::spinoff_prover]
proof fn lemma_turn_excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, path: PathId, now: u64, from: Addr, off: nat, g: nat,
    p: SpecPlain, bad: bool, y: SpecPlain, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int)
    requires
        turn_known(h, cfg, l, q, n, b, path, from),
        d.len() <= usize::MAX,
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        turn_lost(q, n, d, path, now, judged_after(d, off, bad), y, ps, taken, i),
        same_head(p, y),
    ensures
        excused(h, cfg, l, l.acts, b, d, from, off, p, bad),
{
    reveal(turn_known);
    let z = judged_after(d, off, bad);
    let x = lemma_turn_cut(h, cfg, l, q, n, b, d, path, now, z, y, ps, taken, i);
    let t = rx_time(q.h3s.conn, now);
    assert(0 <= x <= b.len()) by {
        reveal(came_to);
    }
    assert(l.acts.is_prefix_of(b.take(x)) && took(h, l.acts, q.h3s.conn.rx_log)) by {
        reveal(came_to);
        reveal(heard_on);
        assert(b.take(x).take(l.acts.len() as int) =~= b.take(l.acts.len() as int));
    }
    lemma_heads_take(l.tp, b, x);
    lemma_only_take(h, b, l.acts.len() as int, from, x);
    assert(sent_as(l.acts, q.h3s.conn.out_log)) by {
        reveal(heard_on);
    }
    lemma_held_still(h, cfg, l, q, d, off, g, p, bad);
    lemma_head_away(h, cfg, l, b.take(x), d, from, p, y);
    reveal(turn_lost);
    assert(ps[i] == y);
    if y.dcid != ps[0].dcid {
        // All that the walk hands on is to one ID, unless the datagram's first packet has no header.
        assert(first_id(d, ps[0].dcid) && first_id(d, y.dcid));
        reveal(first_id);
        assert(to_another(d, p.dcid));
    } else {
        lemma_turn_away(h, cfg, l, q, n, b.take(x), path, from, d, t, ps, taken, i);
        if turned_away(h, cfg, l, b.take(x), from, y) {
            assert(turned_at(h, cfg, l, l.acts, b, d, from, z, p, x));
        }
    }
}

/// A packet that the walk passes by is to another ID than the datagram's first.
#[verifier::spinoff_prover]
proof fn lemma_passed_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        quic::api_spec::opened::passed_by(d, off),
    ensures
        to_another(d, p.dcid),
{
    hide(unprotected);
    reveal(opens_under);
    let (k, lg) = (p.kind, largest_opened(l.acts, p.kind));
    let key = keys_of(h, cfg, l, l.acts, k, g)->0;
    lemma_unprotect_same(h, cfg, l, l.acts, d, off, k, g, lg, key);
    quic::api_spec::opened::lemma_dcid_at(d, off, k, key, lg);
    reveal(first_id);
}

/// A packet that the connection has a reason to leave out, while it stays open and within its keys' limit, is excused.
pub proof fn lemma_excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, path: PathId, now: u64, from: Addr, off: nat, g: nat,
    p: SpecPlain, bad: bool)
    requires
        turn_known(h, cfg, l, q, n, b, path, from),
        d.len() <= usize::MAX,
        opens_under(h, cfg, l, l.acts, d, off, g, p, bad),
        why_unmet(q, n, d, path, now, off, p, bad),
        !quictls::api_spec::qs_met::past_limit(q, d, now),
    ensures
        excused(h, cfg, l, l.acts, b, d, from, off, p, bad),
{
    assert(stands(h, cfg, l, q) && n.h3s.conn.v_phase_spec() is Open) by {
        reveal(turn_known);
    }
    reveal(why_unmet);
    if quic::api_spec::opened::passed_by(d, off) {
        lemma_passed_other(h, cfg, l, d, off, g, p, bad);
    } else if bad && exists|y: nat| off < y && #[trigger] errs_at(q, d, y) {
        let y = choose|y: nat| off < y && #[trigger] errs_at(q, d, y);
        assert(opens_ready(q)) by {
            reveal(turn_known);
        }
        lemma_errs_front(h, cfg, l, q, d, y, off, g, p, bad);
    } else {
        let (r, ps, taken, i) = choose|r: SpecPlain, ps: Seq<SpecPlain>, taken: Seq<bool>, i: int| #[trigger]
            turn_lost(q, n, d, path, now, judged_after(d, off, bad), r, ps, taken, i) && same_head(p, r);
        lemma_turn_excused(h, cfg, l, q, n, b, d, path, now, from, off, g, p, bad, r, ps, taken, i);
    }
}

} // verus!
