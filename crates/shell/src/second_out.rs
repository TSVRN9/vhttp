//! `master::received_ok` over the lives, of the datagram that completes the handshake. The 1-RTT packet behind the client's Finished (RFC 9000 §12.2) cannot
//! be opened when the datagram comes: RFC 9001 §5.7 forbids it until the handshake is complete. The connection walks the datagram a second time then
//! (`quictls::api_spec::qs_second`), and this says it of the history alone, as `heard_out.rs` does of the packets whose keys were there: at some act of that
//! datagram the life had completed the handshake and opened no 1-RTT packet yet, and each one there under its keys is a later act of the datagram, or
//! the acts and the datagram show why not.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::amps::{lemma_amps_upto, lemma_out_idle, unsent_from};
use crate::birthplace::*;
use crate::closing_frame::took;
use crate::credit::*;
use crate::dropped::*;
#[cfg(verus_keep_ghost)]
use crate::echo_from::{echoes_at, lemma_at_fed, only_from};
use crate::exact::*;
use crate::excused::*;
use crate::excused_run::*;
use crate::gens::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_out::*;
use crate::heard_step::*;
use crate::key_early::{all_rx_came, came_in, early_told, opened_rx};
use crate::left::heard_on;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::met_run::*;
use crate::opened_from::*;
use crate::opens_here::*;
use crate::outs::*;
use crate::reaches::{lemma_reaches, reached};
use crate::reason_ids::*;
use crate::record::sent_as;
use crate::slot_paths::*;
use crate::taken::lemma_added;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::gen_held::held_kp;
use crate::why_run::first_rx;
use crate::whys::*;
use crate::wrote::*;
use quic::api_spec::conn_fed::conn_fed;
use quic::api_spec::pipe_step::header_dcid;
use quic::cid::LOCAL_CID_LEN;
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quic::conn::no_room;
use quic::datagram::{PathId, SpecPlain};
use quic::header::{rfc_header, SpecHeader};
use quic::path::MAX_PATHS;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_drops::drops_told;
use quictls::api_spec::qs_heard::log_by;
use quictls::api_spec::qs_held::*;
use quictls::api_spec::qs_link::*;
use quictls::api_spec::qs_met::{met, past_limit, unmet};
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_second::*;
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_taken::{came_as, lemma_began_ext, lemma_came_ext};
use quictls::api_spec::qs_tls::*;
use quictls::api_spec::qs_view::{qs_keys_discarded, SpecQuicServer};
use quictls::api_spec::qs_where::*;
use quictls::glue::TlsCall;
use quictls::updates::{kp_rx, kp_sum};
use tls::config::SpecCertChain;
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::received::at_read;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers SHOULD ignore any subsequent packets with a different
//# Destination Connection ID than the first packet in the datagram.
/// The first packet of `d` is to another connection ID than `c` (with no header there, no packet of `d` opens).
pub open spec fn to_another(d: Seq<u8>, c: Seq<u8>) -> bool {
    rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) ==> c != header_dcid(h)
}

/// None of `a` opened a 1-RTT packet.
pub open spec fn none_app(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !(p.kind is OneRtt))
}

/// `x` acts into life `l`, which are among those of the datagram `h[at]`, `m`..`e`, the handshake was complete and no 1-RTT packet was opened yet; and each
/// one there that a server has to try (`must_try`) is an act of the datagram from then on, or is excused, or the life was over (`packet_answered`), or it
/// is to another connection ID than the first packet of the datagram.
pub open spec fn pass_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int, m: int, x: int, e: int) -> bool {
    let a = l.acts.take(x);
    let d = ev_data(h[at]);
    &&& m <= x <= e
    &&& hs_complete(h, cfg, l, a) && none_app(a)
    &&& forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, l, a, d, off, g, p, bad) && p.kind is OneRtt && must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
        ==> packet_answered(h, cfg, l, y, a, e as nat, at, d, ev_peer(h[at]), off, p, bad) || to_another(d, p.dcid)
}

/// The datagram `h[at]`, if it names life `l`, did not complete its handshake, or its 1-RTT packets were taken up once it had (`pass_from`), or the life was
/// over with it.
#[verifier::opaque]
pub open spec fn second_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && (dcid_of(ev_data(h[at])) matches Some(x) && names(h, cfg, l, at, x)) ==> exists|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && {
            ||| over_moved(h, cfg, l, y, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at]))
            ||| hs_complete(h, cfg, l, l.acts.take(m)) || !hs_complete(h, cfg, l, l.acts.take(e))
            ||| over_moved(h, cfg, l, y, e, at + 1)
            ||| exists|x: int| #[trigger] pass_from(h, cfg, l, y, at, m, x, e)
        }
}

/// Every datagram of the history, by every life there.
#[verifier::opaque]
pub open spec fn all_second_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() ==> unlucky_turn(h, ls, at) || second_heard(h, cfg, ls[j], ms[j], at)
}

// ---- the acts of the two passes ------------------------------------------------------------------------------------------

/// Two logs of which `b` goes on from `a` count the same up to `s`.
proof fn lemma_take_same(a: Seq<TlsCall>, b: Seq<TlsCall>, s: int)
    requires
        a.is_prefix_of(b),
        0 <= s <= a.len(),
    ensures
        a.take(s) == b.take(s),
{
    assert(a.take(s) =~= b.take(s));
}

/// The entries up to `k`, which `a` has already.
proof fn lemma_acts_same(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        acts_ok(cfg, tp, b),
        a.is_prefix_of(b),
        0 <= n <= k <= a.len(),
    ensures
        log_acts(b, n, k, at, r, m) == log_acts(a, n, k, at, r, m),
    decreases k,
{
    if n < k {
        lemma_acts_same(cfg, tp, a, b, n, k - 1, at, r, m);
        lemma_seen_le(cfg, tp, b, k - 1);
        assert(a[k - 1] == b[k - 1]);
        match a[k - 1] {
            TlsCall::Got { seen, .. } => lemma_take_same(a, b, seen as int),
            TlsCall::Bad { seen, .. } => lemma_take_same(a, b, seen as int),
            _ => {},
        }
        lemma_take_same(a, b, n);
    }
}

proof fn lemma_acts_count(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n <= k <= log.len(),
    ensures
        log_acts(log, n, k, at, r, m).len() == count(log.take(k)) - count(log.take(n)),
    decreases k,
{
    if n < k {
        lemma_acts_count(log, n, k - 1, at, r, m);
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        assert(log.take(k).last() == log[k - 1]);
    }
}

/// The entries from `y` on, counted from there.
proof fn lemma_acts_on(log: Seq<TlsCall>, n: int, y: int, k: int, at: int, r: int, m: nat, m1: nat)
    requires
        0 <= n <= y <= k <= log.len(),
        m1 == m + count(log.take(y)) - count(log.take(n)),
    ensures
        log_acts(log, n, k, at, r, m) == log_acts(log, n, y, at, r, m) + log_acts(log, y, k, at, r, m1),
    decreases k,
{
    let a = log_acts(log, n, y, at, r, m);
    if y == k {
        assert(a + log_acts(log, y, k, at, r, m1) =~= a);
    } else {
        lemma_acts_on(log, n, y, k - 1, at, r, m, m1);
        let b = log_acts(log, y, k - 1, at, r, m1);
        let e = log[k - 1];
        assert(seen_acts(log, n, e, m) == seen_acts(log, y, e, m1));
        if kept(e) {
            let x = act_of(e, at, r, seen_acts(log, n, e, m));
            assert((a + b).push(x) =~= a + b.push(x));
        }
    }
}

/// The life between the passes.
pub open spec fn mid_life(l: Life, a: Seq<TlsCall>, v: Seq<TlsCall>, at: int, r: int) -> Life {
    more(l, heard_more(l, a, v, at, r))
}

proof fn lemma_split_acts(cfg: Seq<SpecCertChain>, tp: Seq<u8>, l: Life, a: Seq<TlsCall>, v: Seq<TlsCall>, b: Seq<TlsCall>, at: int, r: int)
    requires
        acts_ok(cfg, tp, b),
        a.is_prefix_of(v),
        v.is_prefix_of(b),
    ensures
        ({
            let l1 = mid_life(l, a, v, at, r);
            l1.acts + heard_more(l1, v, b, at, r) == l.acts + heard_more(l, a, b, at, r)
        }),
{
    let (n, y, k) = (a.len() as int, v.len() as int, b.len() as int);
    let m = l.acts.len();
    let xs = heard_more(l, a, v, at, r);
    lemma_acts_same(cfg, tp, v, b, n, y, at, r, m);
    lemma_acts_count(v, n, y, at, r, m);
    lemma_take_same(v, b, n);
    lemma_take_same(v, b, y);
    lemma_acts_on(b, n, y, k, at, r, m, m + xs.len());
    assert((l.acts + xs) + log_acts(b, y, k, at, r, m + xs.len()) =~= l.acts + (xs + log_acts(b, y, k, at, r, m + xs.len())));
}

proof fn lemma_ext_prefix(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        a.is_prefix_of(b),
{
    reveal(log_ext);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {}
}

// ---- the connection between the passes -----------------------------------------------------------------------------------

/// Its life is the mid one.
proof fn lemma_mid_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, v: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>, at: int, r: int)
    requires
        slot_told(h, cfg, l, q),
        second_told(q, v, n, d, path, now, rt),
        0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == d,
        drew_tls(h, r, rt),
    ensures
        slot_told(h, cfg, mid_life(l, q.log, v.log, at, r), v),
        rx_acts(heard_more(l, q.log, v.log, at, r), at),
        q.log.is_prefix_of(v.log) && v.log.is_prefix_of(n.log),
        slot_fit(v) && opens_ready(v) && qs_keys_discarded(v) && pkts_told(v),
        v.h3s.conn.v_phase_spec() is Open,
{
    reveal(second_told);
    assert(log_ext(q.log, v.log)) by {
        reveal(log_by);
    }
    lemma_ext_prefix(q.log, v.log);
    lemma_ext_prefix(v.log, n.log);
    lemma_sound_ready(v);
    assert(slot_fit(v) && pkts_told(v) && ran_ok(v.log, v.tls)) by {
        reveal(sound_here);
        reveal(slot_fit);
        reveal(pkts_told);
    }
    assert(acts_ok(cfg.chains, l.tp, v.log)) by {
        reveal(opens_ready);
        reveal(rx_ready);
        reveal(link_ok);
    }
    let xs = lemma_told_more(h, h, cfg.chains, l, q.log, v.log, Some(d), rt, at, r);
}

/// Acts that received sent nothing.
proof fn lemma_mid_sent(h: Seq<Ev>, l: Life, xs: Seq<Act>, at: int)
    requires
        rx_acts(xs, at),
    ensures
        sents(more(l, xs).acts) == sents(l.acts),
        frames_out(h, more(l, xs).acts) == frames_out(h, l.acts),
        gen_sent(more(l, xs).acts) == gen_sent(l.acts),
{
    lemma_sents_more(l.acts, xs);
    lemma_sents_none(xs);
    assert(sents(l.acts) + sents(xs) =~= sents(l.acts));
    let b = l.acts + xs;
    assert(l.acts.is_prefix_of(b));
    assert(unsent_from(b, l.acts.len() as int));
    lemma_out_idle(h, l.acts, b);
    lemma_gen_kept(l.acts, xs);
}

proof fn lemma_gen_kept(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Sent),
    ensures
        gen_sent(a + xs) == gen_sent(a),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
    } else {
        lemma_gen_kept(a, xs.drop_last());
        assert((a + xs).drop_last() =~= a + xs.drop_last());
        assert((a + xs).last() == xs[xs.len() - 1]);
    }
}

/// The path table between the passes has room for the datagram's path, if it had before.
proof fn lemma_mid_room(s: SpecSlot, v: SpecQuicServer, path: PathId, n: nat)
    requires
        slot_on_paths(s) && addrs_apart(s.addrs),
        slot_fit(v),
        forall|p: PathId| #[trigger] s.q.h3s.conn.paths.paths.ever(p) ==> s.addrs.contains_key(p),
        conn_fed(s.q.h3s.conn, v.h3s.conn, Some(path), n),
        path < MAX_PATHS,
    ensures
        !no_room(v.h3s.conn, path),
{
    let (c, w) = (s.q.h3s.conn, v.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(w, path);
    if !w.paths.paths.has(path) {
        reveal(conn_fed);
        lemma_conn_paths(c);
        lemma_conn_paths(w);
        assert forall|p: PathId| #[trigger] w.paths.paths.has(p) == c.paths.paths.has(p) by {
            if w.paths.paths.has(p) {}
            if c.paths.paths.has(p) {}
        }
        assert(conn_paths(w) =~= conn_paths(c)) by {
            assert forall|p: PathId| #[trigger] conn_paths(w).contains(p) == conn_paths(c).contains(p) by {
                assert(w.paths.paths.has(p) == c.paths.paths.has(p));
            }
        }
        lemma_room_for(v, s.addrs, path);
    }
}

/// What is known of it when the second pass begins (`excused::turn_known`), from what was when the datagram came.
#[verifier::spinoff_prover]
proof fn lemma_mid_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, l1: Life, s: SpecSlot, v: SpecQuicServer, n: SpecQuicServer, b: Seq<Act>, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>,
    at: int, r: int, from: Addr)
    requires
        turn_known(h, cfg, l, s.q, n, b, path, from),
        slot_ready(h, l, s),
        first_rx(s.q.log),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        second_told(s.q, v, n, d, path, now, rt),
        0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == d,
        drew_tls(h, r, rt),
        l1 == mid_life(l, s.q.log, v.log, at, r),
        l1.acts.is_prefix_of(b),
        path < MAX_PATHS,
    ensures
        turn_known(h, cfg, l1, v, n, b, path, from),
{
    let q = s.q;
    let xs = heard_more(l, q.log, v.log, at, r);
    assert(slot_told(h, cfg, l, q) && heard_on(h, q, n, l.acts, b) && echoes_at(h, l.acts, q.h3s.conn, path, from) && only_from(h, b, l.acts.len() as int, from)) by {
        reveal(turn_known);
        reveal(stands);
    }
    lemma_mid_told(h, cfg, l, q, v, n, d, path, now, rt, at, r);
    lemma_mid_sent(h, l, xs, at);
    assert(stands(h, cfg, l1, v)) by {
        reveal(stands);
    }
    assert(v.h3s.conn.out_log == q.h3s.conn.out_log && v.h3s.conn.hs.hs_path == q.h3s.conn.hs.hs_path && ends_told(v) && conn_fed(q.h3s.conn, v.h3s.conn, Some(path), d.len())) by {
        reveal(second_told);
    }
    assert(l1.acts[0] == l.acts[0]);
    lemma_first_ext(q.log, v.log);
    lemma_slot_facts(h, cfg, l1, v);
    lemma_took_told(h, cfg, l1, v);
    assert(heard_on(h, v, n, l1.acts, b)) by {
        reveal(heard_on);
    }
    assert(only_from(h, b, l1.acts.len() as int, from) && only_from(h, l1.acts, l.acts.len() as int, from)) by {
        reveal(only_from);
        assert forall|i: int| l.acts.len() <= i < l1.acts.len() implies !((#[trigger] l1.acts[i]) is Sent) && (l1.acts[i] is Opened ==> ev_peer(h[l1.acts[i]->Opened_at]) == from) by {
            assert(l1.acts[i] == b[i]);
        }
    }
    assert(echoes_at(h, l1.acts, v.h3s.conn, path, from)) by {
        lemma_in_raw(h, l.acts);
        lemma_in_raw(h, l1.acts);
        assert(took(h, l.acts, q.h3s.conn.rx_log) && took(h, l1.acts, v.h3s.conn.rx_log)) by {
            reveal(heard_on);
        }
        assert(v.h3s.conn.v_phase_spec() is Open) by {
            reveal(stands);
        }
        assert(quic::api_spec::echoes::echoes_fed(q.h3s.conn, v.h3s.conn)) by {
            reveal(conn_fed);
        }
        assert(q.h3s.conn.rx_log.is_prefix_of(v.h3s.conn.rx_log)) by {
            reveal(conn_fed);
        }
        lemma_at_fed(h, l.acts, l1.acts, q.h3s.conn, v.h3s.conn, path, from);
    }
    assert(!no_room(v.h3s.conn, path)) by {
        reveal(slot_ready);
        lemma_mid_room(s, v, path, d.len());
    }
    assert(born(l1) == born(l));
    reveal(turn_known);
}

proof fn lemma_first_ext(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        first_rx(a),
        a.is_prefix_of(b),
    ensures
        first_rx(b),
{
    reveal(first_rx);
    assert(a[0] == b[0] && a[1] == b[1]);
}

// ---- its keys ------------------------------------------------------------------------------------------------------------

/// A log without a 1-RTT packet is that of acts without one.
proof fn lemma_none_acts(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, chains, l, log),
        no_app(log),
    ensures
        none_app(l.acts),
{
    let a = l.acts;
    assert(got_pkts(raw(h, a)) == got_pkts(log)) by {
        reveal(told_by);
        lemma_pkts_norm(raw(h, a));
        lemma_pkts_norm(log);
    }
    assert(a.take(a.len() as int) =~= a);
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !(p.kind is OneRtt)) by {
        if a[i] is Opened {
            lemma_act_got(h, a, i, a.len() as int);
        }
    }
}

proof fn lemma_gen_none(a: Seq<Act>)
    requires
        none_app(a),
    ensures
        gen_got(a) == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { p, .. } ==> !(p.kind is OneRtt)) by {
            assert(b[i] == a[i]);
        }
        lemma_gen_none(b);
        assert(a.last() == a[a.len() - 1]);
    }
}

/// `second_had`, without its keys.
proof fn lemma_had_gen(q: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, now: u64)
    requires
        second_had(q, v, d, now),
    ensures
        no_app(v.log),
        v.kp is Some ==> kp_sum(v.kp).0 == kp_sum(q.kp).0 && kp_rx(v.kp) == kp_rx(q.kp) && unforgot(q),
        !past_limit(v, d, now),
{
    reveal(second_had);
}

/// The client showed the generation `g` before the datagram.
proof fn lemma_mid_shown(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l1: Life, a: Seq<TlsCall>, b: Seq<TlsCall>, g: nat)
    requires
        begun_in(h0, a, g),
        h0.is_prefix_of(h),
        told_by(h, cfg.chains, l1, b),
        a.is_prefix_of(b) && b.len() > 0,
    ensures
        shown_before(h, cfg, l1, l1.acts, h0.len() as int, g),
{
    let i = choose|i: int| 0 <= i < h0.len() && (#[trigger] h0[i]) is Recv && quictls::api_spec::qs_taken::began(a, ev_data(h0[i]), g);
    assert(h[i] == h0[i]);
    assert(log_ext(a, b)) by {
        reveal(log_ext);
    }
    lemma_began_ext(a, b, ev_data(h[i]), g);
    let r = lemma_shown(h, cfg, l1, b, ev_data(h[i]), g);
    assert(shows_gen(h, cfg, l1, l1.acts, ev_data(h[i]), g, r.0, crate::master::opened::largest_opened(l1.acts.take(r.1), PacketKind::OneRtt)));
}

/// The key phase it has is the last generation used, or the next, begun by the client before.
proof fn lemma_mid_gen(h0: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, l1: Life, q: SpecQuicServer, v: SpecQuicServer, d: Seq<u8>, now: u64, u: nat)
    requires
        gens_told(h0, l.acts, q) && early_told(h0, l.acts, q),
        h0.is_prefix_of(h),
        slot_told(h, cfg, l1, v),
        q.log.is_prefix_of(v.log) && q.log.len() > 0,
        second_had(q, v, d, now),
        l.acts.is_prefix_of(l1.acts),
        gen_sent(l1.acts) == gen_sent(l.acts),
        held_kp(u, l.acts, q.kp),
    ensures
        held_kp(u, l1.acts, v.kp),
        none_app(l1.acts),
        opened_rx(l1.acts, v.kp),
        v.kp matches Some(x) ==> gen_used(l1.acts) <= x.gen <= gen_used(l1.acts) + 1 && (x.gen == gen_used(l1.acts) + 1 ==> shown_before(h, cfg, l1, l1.acts, h0.len() as int, x.gen)),
        old_held(h, cfg, l1, h0.len() as int, v.kp),
{
    lemma_had_gen(q, v, d, now);
    lemma_none_acts(h, cfg.chains, l1, v.log);
    assert(none_app(l.acts)) by {
        assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Opened { p, .. } ==> !(p.kind is OneRtt)) by {
            assert(l.acts[i] == l1.acts[i]);
        }
    }
    lemma_gen_none(l.acts);
    lemma_gen_none(l1.acts);
    if let Some(x) = v.kp {
        let g = kp_sum(q.kp).0;
        assert(led_by(h0, l.acts, q.log, kp_sum(q.kp), gen_used(l.acts))) by {
            reveal(gens_told);
        }
        assert(x.gen == g);
        if g == gen_used(l.acts) + 1 {
            lemma_mid_shown(h0, h, cfg, l1, q.log, v.log, g);
        }
        assert forall|n: nat| n >= 1 && !#[trigger] shown_before(h, cfg, l1, l1.acts, h0.len() as int, n) implies forall|j: int| 0 <= j < x.rx.len() ==> (
        #[trigger] x.rx[j]).1 != n by {
            assert(all_rx_came(h0, q.log, x.rx)) by {
                reveal(early_told);
            }
            assert(log_ext(q.log, v.log)) by {
                reveal(log_ext);
            }
            assert forall|z: (u64, nat)| #[trigger] x.rx.contains(z) implies came_in(h0, v.log, z.1, z.0) by {
                assert(came_in(h0, q.log, z.1, z.0));
                let i = choose|i: int| 0 <= i < h0.len() && (#[trigger] h0[i]) is Recv && came_as(q.log, ev_data(h0[i]), z.1, z.0);
                lemma_came_ext(q.log, v.log, ev_data(h0[i]), z.1, z.0);
            }
            crate::heard_out::lemma_old_kept(h, cfg, l1, h0, v.log, x, h0.len() as int, n);
        }
    }
}

// ---- one packet ----------------------------------------------------------------------------------------------------------

/// A packet that the second pass had the keys for.
proof fn lemma_mid_packet(h: Seq<Ev>, cfg: SpecConfig, l1: Life, m: Life, z: Life, y: Life, v: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, from: Addr, at: int, r: int,
    off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        turn_known(h, cfg, l1, v, n, m.acts, path, from),
        slot_fit(v) && opens_ready(v) && qs_keys_discarded(v),
        drops_told(v, n, d, path, now),
        !past_limit(v, d, now),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        opens_under(h, cfg, l1, l1.acts, d, off, g, p, bad),
        tries_it_here(h, cfg, v, l1, l1.acts, d, off, g, p.kind),
        v.log.is_prefix_of(n.log),
        (l1.acts + heard_more(l1, v.log, n.log, at, r)).is_prefix_of(m.acts),
        m.acts.is_prefix_of(z.acts),
        l1.odcid == z.odcid && l1.tp == z.tp,
        l1.acts.len() > 0,
    ensures
        packet_answered(h, cfg, z, y, l1.acts, m.acts.len(), at, d, from, off, p, bad),
{
    assert(slot_told(h, cfg, l1, v) && v.h3s.conn.v_phase_spec() is Open) by {
        reveal(turn_known);
        reveal(stands);
    }
    assert(p.kind is OneRtt ==> tries_here(v, d, off, g, keys_of(h, cfg, l1, l1.acts, p.kind, g)->0, largest_opened(l1.acts, p.kind))) by {
        reveal(tries_it_here);
    }
    lemma_life_met(h, cfg, l1, v, n, d, path, now, off, g, p, bad);
    if !unmet(v, n, d, path, now, off, p, bad) {
        lemma_met_act(v, n, d, path, now, l1, m, z, at, r, off, p, bad);
    } else {
        lemma_why_unmet(v, n, d, path, now, off, p, bad);
        lemma_excused(h, cfg, l1, v, n, m.acts, d, path, now, from, off, g, p, bad);
        lemma_first_acts(l1.acts, heard_more(l1, v.log, n.log, at, r), m.acts, z.acts);
        lemma_excused_life(h, cfg, l1, z, m.acts, d, from, off, p, bad);
        assert(z.acts.take(m.acts.len() as int) =~= m.acts);
    }
}

// ---- the datagram's 1-RTT packet is one ------------------------------------------------------------------------------------

/// Behind the last packet there is none.
proof fn lemma_end_stays(d: Seq<u8>, i: nat, j: nat)
    requires
        i < j,
        packet_after(d, nth_off(d, i)) >= d.len(),
    ensures
        nth_off(d, j) >= d.len(),
    decreases j,
{
    let y = (j - 1) as nat;
    if i < y {
        lemma_end_stays(d, i, y);
        quic::protect::lemma_header_bounds(d.skip(nth_off(d, y) as int));
    }
}

/// Two packets with a short header are one: it ends its datagram (RFC 9000 §12.2).
proof fn lemma_one_short(d: Seq<u8>, x: nat, y: nat)
    requires
        packet_at(d, x) && packet_at(d, y),
        rfc_header(d.skip(x as int), LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { .. }),
        rfc_header(d.skip(y as int), LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { .. }),
    ensures
        x == y,
{
    let i = choose|i: nat| #[trigger] nth_off(d, i) == x;
    let j = choose|j: nat| #[trigger] nth_off(d, j) == y;
    if i < j {
        lemma_end_stays(d, i, j);
    } else if j < i {
        lemma_end_stays(d, j, i);
    }
}

/// A packet that opens as a 1-RTT packet has a short header, and its Destination Connection ID is that header's.
#[verifier::spinoff_prover]
proof fn lemma_opens_short(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        opens_under(h, cfg, l, a, d, off, g, p, bad),
        p.kind is OneRtt,
    ensures
        packet_at(d, off),
        rfc_header(d.skip(off as int), LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { dcid, .. }) && dcid == p.dcid,
{
    hide(keys_of);
    reveal(opens_under);
    let ks = keys_of(h, cfg, l, a, p.kind, g);
    let lg = largest_opened(a, p.kind);
    lemma_head_short(d.skip(off as int), Seq::new(3, |i: int| if i == quic::conn::space_idx(p.kind) { ks } else { None }), Seq::new(3, |i: int| lg), p);
}

proof fn lemma_head_short(b: Seq<u8>, ks: Seq<Option<quic::aead::SpecKeyPair>>, lg: Seq<Option<u64>>, p: SpecPlain)
    requires
        p.kind is OneRtt,
        match quic::protect::rfc_unprotect(b, ks, lg) {
            Ok((x, _)) => x == Some(p),
            Err((_, x)) => x == p,
        },
    ensures
        rfc_header(b, LOCAL_CID_LEN as nat) matches Some(SpecHeader::Short { dcid, .. }) && dcid == p.dcid,
{
    hide(quic::protect::rfc_open);
}

/// So if the connection found it to be to another connection ID than the datagram's first, it is.
proof fn lemma_other(h: Seq<Ev>, cfg: SpecConfig, l1: Life, v: SpecQuicServer, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        stands(h, cfg, l1, v),
        other_dcid(v, d),
        opens_under(h, cfg, l1, l1.acts, d, off, g, p, bad),
        p.kind is OneRtt,
    ensures
        to_another(d, p.dcid),
{
    reveal(other_dcid);
    let (x, q, b) = choose|x: nat, q: SpecPlain, b: bool| #[trigger] lies_at(v, d, x, q, b) && q.kind is OneRtt && (rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) ==> q.dcid
        != header_dcid(h));
    lemma_lies_there(h, cfg, l1, v, d, x, q, b);
    let g2 = choose|g2: nat| #[trigger] opens_under(h, cfg, l1, l1.acts, d, x, g2, q, b);
    lemma_opens_short(h, cfg, l1, l1.acts, d, off, g, p, bad);
    lemma_opens_short(h, cfg, l1, l1.acts, d, x, g2, q, b);
    lemma_one_short(d, x, off);
}

// ---- the second pass -----------------------------------------------------------------------------------------------------

/// The handshake was complete by the acts when TLS says so.
proof fn lemma_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
    ensures
        hs_complete(h, cfg, l, l.acts) == (q.tls.hs.phase is Complete),
{
    assert(norm(raw(h, l.acts)) == norm(q.log)) by {
        reveal(told_by);
    }
    lemma_tls_raw(h, cfg, l, l.acts);
    lemma_fold_same(cfg.chains, l.tp, raw(h, l.acts), q.log);
    lemma_ran_done(q);
}

/// An open connection reads 1-RTT packets once TLS is done, and not before.
pub proof fn lemma_live(q: SpecQuicServer)
    requires
        opens_ready(q),
    ensures
        q.h3s.conn.v_live(PacketKind::OneRtt) == (q.tls.hs.phase is Complete),
{
    reveal(opens_ready);
    reveal(rx_ready);
}

/// Each 1-RTT packet to be tried is answered, or is to another ID than the datagram's first.
proof fn lemma_each_mid(h: Seq<Ev>, cfg: SpecConfig, l1: Life, m: Life, z: Life, y: Life, q: SpecQuicServer, v: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>,
    from: Addr, at: int, r: int)
    requires
        turn_known(h, cfg, l1, v, n, m.acts, path, from),
        second_told(q, v, n, d, path, now, rt),
        !past_limit(v, d, now),
        slot_fit(v) && opens_ready(v) && qs_keys_discarded(v),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        0 <= at < h.len() && ev_data(h[at]) == d && ev_peer(h[at]) == from,
        v.log.is_prefix_of(n.log),
        (l1.acts + heard_more(l1, v.log, n.log, at, r)).is_prefix_of(m.acts),
        m.acts.is_prefix_of(z.acts),
        l1.odcid == z.odcid && l1.tp == z.tp,
        l1.acts.len() > 0,
        z.acts.take(l1.acts.len() as int) == l1.acts,
        hs_complete(h, cfg, l1, l1.acts) && none_app(l1.acts),
        opened_rx(l1.acts, v.kp),
        v.kp matches Some(x) ==> gen_used(l1.acts) <= x.gen <= gen_used(l1.acts) + 1 && (x.gen == gen_used(l1.acts) + 1 ==> shown_before(h, cfg, l1, l1.acts, at, x.gen)),
        old_held(h, cfg, l1, at, v.kp),
        held_kp(gen_used(at_read(h, z, at)), l1.acts, v.kp),
    ensures
        forall|w: int| w <= l1.acts.len() ==> #[trigger] pass_from(h, cfg, z, y, at, w, l1.acts.len() as int, m.acts.len() as int),
{
    let a = l1.acts;
    crate::sealed::lemma_tls_life(h, cfg, l1, z, a);
    assert forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, z, a, d, off, g, p, bad) && p.kind is OneRtt && must_try(h, cfg, z, a, at, off, g, p.kind, p.pn)
        implies packet_answered(h, cfg, z, y, a, m.acts.len(), at, d, from, off, p, bad) || to_another(d, p.dcid) by {
        lemma_must_tries(h, cfg, l1, z, v, at, off, g, p, bad);
        lemma_life_same(h, cfg, l1, z, a, d, off, g, p, bad);
        assert(tries_it_here(h, cfg, v, l1, a, d, off, g, p.kind)) by {
            crate::sealed::lemma_keys_life(h, cfg, l1, z, a);
            reveal(tries_it_here);
        }
        if other_dcid(v, d) {
            assert(stands(h, cfg, l1, v)) by {
                reveal(turn_known);
            }
            lemma_other(h, cfg, l1, v, d, off, g, p, bad);
        } else {
            assert(drops_told(v, n, d, path, now)) by {
                reveal(second_told);
            }
            lemma_mid_packet(h, cfg, l1, m, z, y, v, n, d, path, now, from, at, r, off, g, p, bad);
        }
    }
    let b = m.acts + heard_more(l1, v.log, n.log, at, r);
    assert(a.len() <= m.acts.len()) by {
        assert((a + heard_more(l1, v.log, n.log, at, r)).len() <= m.acts.len());
    }
}

/// The unit that took the datagram in which the handshake completed.
#[verifier::opaque]
pub open spec fn done_here(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, r: int) -> bool {
    let (s, t) = (old.slots[c], new.slots[c]);
    &&& turn_said(h, cfg, old, u, new, c, l, m, z, y)
    &&& t.q.h3s.conn.v_phase_spec() is Open
    &&& !hs_complete(h, cfg, l, l.acts) && hs_complete(h, cfg, m, m.acts)
    &&& (l.acts + heard_more(l, s.q.log, t.q.log, old.hist.len() as int, r)).is_prefix_of(m.acts)
    &&& gens_told(old.hist, l.acts, s.q) && early_told(old.hist, l.acts, s.q)
    &&& held_kp(gen_used(at_read(h, z, old.hist.len() as int)), l.acts, s.q.kp)
    &&& old.hist.is_prefix_of(h) && old.hist.len() < h.len()
    &&& h[old.hist.len() as int] is Recv && ev_data(h[old.hist.len() as int]) == u->Datagram_d && ev_peer(h[old.hist.len() as int]) == u->Datagram_from
    &&& drew_tls(h, r, u->Datagram_rnd.tls)
}

/// The connection between the passes, of that unit.
#[verifier::spinoff_prover]
proof fn lemma_mid_there(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, r: int) -> (res: (SpecQuicServer, PathId))
    requires
        done_here(h, cfg, old, u, new, c, l, m, z, y, r),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        second_told(old.slots[c].q, res.0, new.slots[c].q, u->Datagram_d, res.1, u->Datagram_now, u->Datagram_rnd.tls),
        second_had(old.slots[c].q, res.0, u->Datagram_d, u->Datagram_now),
        path_of(old.slots[c], u->Datagram_from, res.1, new.slots[c]),
        acts_ok(new.slots[c].q.tls.cfg, new.slots[c].q.tls.tp, new.slots[c].q.log),
{
    reveal(done_here);
    reveal(turn_said);
    let (s, t) = (old.slots[c], new.slots[c]);
    let (q, n) = (s.q, t.q);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>| path_of(s, from, path, t) && #[trigger] receive_step(q, d, path, now, rnd, n, ev);
    lemma_view_open(h, cfg, l, s);
    assert(slot_told(h, cfg, m, n)) by {
        reveal(view_known);
    }
    lemma_done(h, cfg, l, q);
    lemma_done(h, cfg, m, n);
    lemma_live(q);
    lemma_received_live(q, d, path, now, rnd, n, ev);
    let v = lemma_second(q, d, path, now, rnd, n, ev);
    (v, path)
}

/// What a step that took a datagram says of where it ends.
proof fn lemma_received_live(q: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: quictls::api_spec::qs_view::SpecRand, n: SpecQuicServer, ev: Seq<quic::h3s_event::AppEvent>)
    requires
        receive_step(q, d, path, now, r, n, ev),
    ensures
        quictls::api_spec::qs_keyed::keyed(n),
        acts_ok(n.tls.cfg, n.tls.tp, n.log),
        n.h3s.conn.v_phase_spec() is Open && n.tls.hs.phase is Complete ==> n.h3s.conn.v_live(PacketKind::OneRtt),
{
    reveal(receive_step);
}

/// An open slot's connection.
proof fn lemma_view_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        slot_ready(h, l, s),
    ensures
        slot_told(h, cfg, l, s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        opens_ready(s.q) && pkts_told(s.q) && ends_told(s.q) && quictls::qsg::worn::kept_of(s.q),
        s.q.h3s.conn.rs is Some,
        !(s.q.tls.hs.phase is Failed),
        first_rx(s.q.log),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
{
    reveal(view_known);
    reveal(slot_ready);
    assert(ends_told(s.q)) by {
        reveal(quictls::why_known::why_told);
    }
    assert(opens_ready(s.q) && !(s.q.tls.hs.phase is Failed)) by {
        reveal(slot_sound);
        reveal(keys_given);
        lemma_opens_ready(s.q);
    }
    assert(s.q.h3s.conn.rs is Some) by {
        reveal(slot_sound);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(s.q.h3s.conn);
        reveal(quic::conn::conn_ld_ok);
    }
}

/// The life and the connection between the passes, with what `lemma_each_mid` asks of them.
#[verifier::opaque]
pub open spec fn mid_ready(h: Seq<Ev>, cfg: SpecConfig, l1: Life, m: Life, z: Life, v: SpecQuicServer, n: SpecQuicServer, path: PathId, from: Addr, at: int, r: int) -> bool {
    &&& turn_known(h, cfg, l1, v, n, m.acts, path, from)
    &&& slot_told(h, cfg, l1, v) && slot_fit(v) && opens_ready(v) && qs_keys_discarded(v)
    &&& v.log.is_prefix_of(n.log)
    &&& (l1.acts + heard_more(l1, v.log, n.log, at, r)).is_prefix_of(m.acts)
    &&& m.acts.is_prefix_of(z.acts)
    &&& l1.odcid == z.odcid && l1.tp == z.tp
    &&& l1.acts.len() > 0 && z.acts.take(l1.acts.len() as int) == l1.acts
}

/// Where the acts are cut.
proof fn lemma_mid_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, z: Life, q: SpecQuicServer, v: SpecQuicServer, n: SpecQuicServer, at: int, r: int)
    requires
        acts_ok(cfg.chains, l.tp, n.log),
        q.log.is_prefix_of(v.log) && v.log.is_prefix_of(n.log),
        (l.acts + heard_more(l, q.log, n.log, at, r)).is_prefix_of(m.acts),
        life_grows(l, m) && life_grows(m, z),
        l.acts.len() > 0,
    ensures
        ({
            let l1 = mid_life(l, q.log, v.log, at, r);
            &&& (l1.acts + heard_more(l1, v.log, n.log, at, r)).is_prefix_of(m.acts)
            &&& l1.acts.is_prefix_of(m.acts) && l.acts.is_prefix_of(m.acts) && m.acts.is_prefix_of(z.acts)
            &&& l.acts.is_prefix_of(l1.acts)
            &&& l1.odcid == z.odcid && l1.tp == z.tp && l.tp == m.tp
            &&& l1.acts.len() > 0 && z.acts.take(l1.acts.len() as int) == l1.acts
        }),
{
    let l1 = mid_life(l, q.log, v.log, at, r);
    lemma_split_acts(cfg.chains, l.tp, l, q.log, v.log, n.log, at, r);
    lemma_first_acts(l1.acts, heard_more(l1, v.log, n.log, at, r), m.acts, m.acts);
    lemma_first_acts(l1.acts, heard_more(l1, v.log, n.log, at, r), m.acts, z.acts);
}

proof fn lemma_mid_ready(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, z: Life, s: SpecSlot, t: SpecSlot, v: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>, at: int,
    r: int, from: Addr)
    requires
        view_known(h, cfg, l, s) && view_known(h, cfg, m, t) && slot_ready(h, l, s),
        life_grows(l, m) && life_grows(m, z),
        sent_log(s.q) == sent_log(t.q),
        t.q.h3s.conn.v_phase_spec() is Open,
        path_of(s, from, path, t),
        acts_ok(cfg.chains, l.tp, t.q.log),
        (l.acts + heard_more(l, s.q.log, t.q.log, at, r)).is_prefix_of(m.acts),
        second_told(s.q, v, t.q, d, path, now, rt),
        0 <= at < h.len() && h[at] is Recv && ev_data(h[at]) == d,
        drew_tls(h, r, rt),
        only_from(h, m.acts, l.acts.len() as int, from),
    ensures
        mid_ready(h, cfg, mid_life(l, s.q.log, v.log, at, r), m, z, v, t.q, path, from, at, r),
        l.acts.is_prefix_of(mid_life(l, s.q.log, v.log, at, r).acts),
        s.q.log.is_prefix_of(v.log),
        gen_sent(mid_life(l, s.q.log, v.log, at, r).acts) == gen_sent(l.acts),
{
    let (q, n) = (s.q, t.q);
    let l1 = mid_life(l, q.log, v.log, at, r);
    lemma_view_open(h, cfg, l, s);
    lemma_mid_told(h, cfg, l, q, v, n, d, path, now, rt, at, r);
    lemma_mid_sent(h, l, heard_more(l, q.log, v.log, at, r), at);
    lemma_mid_cut(h, cfg, l, m, z, q, v, n, at, r);
    lemma_turn_known(h, cfg, l, m, s, t, from, path);
    lemma_mid_known(h, cfg, l, l1, s, v, n, m.acts, d, path, now, rt, at, r, from);
    reveal(mid_ready);
}

/// What is known of the life there.
proof fn lemma_mid_done(h: Seq<Ev>, cfg: SpecConfig, l1: Life, m: Life, z: Life, q: SpecQuicServer, v: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>,
    from: Addr, at: int, r: int)
    requires
        mid_ready(h, cfg, l1, m, z, v, n, path, from, at, r),
        second_told(q, v, n, d, path, now, rt),
    ensures
        slot_told(h, cfg, l1, v),
        hs_complete(h, cfg, l1, l1.acts),
{
    reveal(mid_ready);
    lemma_done(h, cfg, l1, v);
    lemma_live(v);
    assert(v.h3s.conn.v_live(PacketKind::OneRtt)) by {
        reveal(second_told);
    }
}

/// The unit's second pass is in the acts.
#[verifier::spinoff_prover]
proof fn lemma_pass_there(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, r: int) -> (x: int)
    requires
        done_here(h, cfg, old, u, new, c, l, m, z, y, r),
        u->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
    ensures
        pass_from(h, cfg, z, y, old.hist.len() as int, l.acts.len() as int, x, m.acts.len() as int),
{
    let (v, path) = lemma_mid_there(h, cfg, old, u, new, c, l, m, z, y, r);
    let (s, t) = (old.slots[c], new.slots[c]);
    let (q, n) = (s.q, t.q);
    let (d, from, now, rt, at) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd.tls, old.hist.len() as int);
    let l1 = mid_life(l, q.log, v.log, at, r);
    lemma_done_parts(h, cfg, old, u, new, c, l, m, z, y, r);
    lemma_mid_ready(h, cfg, l, m, z, s, t, v, d, path, now, rt, at, r, from);
    lemma_mid_done(h, cfg, l1, m, z, q, v, n, d, path, now, rt, from, at, r);
    lemma_mid_gen(old.hist, h, cfg, l, l1, q, v, d, now, gen_used(at_read(h, z, at)));
    lemma_had_gen(q, v, d, now);
    assert(ev_data(h[at]) == d && ev_peer(h[at]) == from);
    lemma_mid_pass(h, cfg, l1, m, z, y, q, v, n, d, path, now, rt, from, at, r);
    assert(l.acts.len() <= l1.acts.len());
    l1.acts.len() as int
}

proof fn lemma_mid_pass(h: Seq<Ev>, cfg: SpecConfig, l1: Life, m: Life, z: Life, y: Life, q: SpecQuicServer, v: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rt: Seq<u8>,
    from: Addr, at: int, r: int)
    requires
        mid_ready(h, cfg, l1, m, z, v, n, path, from, at, r),
        second_told(q, v, n, d, path, now, rt),
        !past_limit(v, d, now),
        d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        0 <= at < h.len() && ev_data(h[at]) == d && ev_peer(h[at]) == from,
        hs_complete(h, cfg, l1, l1.acts) && none_app(l1.acts),
        opened_rx(l1.acts, v.kp),
        v.kp matches Some(x) ==> gen_used(l1.acts) <= x.gen <= gen_used(l1.acts) + 1 && (x.gen == gen_used(l1.acts) + 1 ==> shown_before(h, cfg, l1, l1.acts, at, x.gen)),
        old_held(h, cfg, l1, at, v.kp),
        held_kp(gen_used(at_read(h, z, at)), l1.acts, v.kp),
    ensures
        forall|w: int| w <= l1.acts.len() ==> #[trigger] pass_from(h, cfg, z, y, at, w, l1.acts.len() as int, m.acts.len() as int),
{
    reveal(mid_ready);
    lemma_each_mid(h, cfg, l1, m, z, y, q, v, n, d, path, now, rt, from, at, r);
}

/// `done_here`, in parts.
#[verifier::spinoff_prover]
proof fn lemma_done_parts(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life, r: int)
    requires
        done_here(h, cfg, old, u, new, c, l, m, z, y, r),
    ensures
        ({
            let (s, t, at) = (old.slots[c], new.slots[c], old.hist.len() as int);
            &&& view_known(h, cfg, l, s) && view_known(h, cfg, m, t) && slot_ready(h, l, s)
            &&& life_grows(l, m) && life_grows(m, z) && sent_log(s.q) == sent_log(t.q)
            &&& t.q.h3s.conn.v_phase_spec() is Open
            &&& t.q.tls.cfg == cfg.chains && t.q.tls.tp == l.tp && s.q.log.len() > 0
            &&& (l.acts + heard_more(l, s.q.log, t.q.log, at, r)).is_prefix_of(m.acts)
            &&& gens_told(old.hist, l.acts, s.q) && early_told(old.hist, l.acts, s.q) && old.hist.is_prefix_of(h)
            &&& held_kp(gen_used(at_read(h, z, at)), l.acts, s.q.kp)
            &&& at < h.len() && h[at] is Recv && ev_data(h[at]) == u->Datagram_d && ev_peer(h[at]) == u->Datagram_from
            &&& drew_tls(h, r, u->Datagram_rnd.tls)
            &&& only_from(h, m.acts, l.acts.len() as int, u->Datagram_from)
        }),
{
    reveal(done_here);
    reveal(turn_said);
    lemma_view_open(h, cfg, l, old.slots[c]);
    assert(new.slots[c].q.tls.cfg == cfg.chains && new.slots[c].q.tls.tp == l.tp) by {
        reveal(view_known);
    }
    assert(old.slots[c].q.log.len() > 0) by {
        reveal(first_rx);
    }
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// What the unit is, from the run.
#[verifier::spinoff_prover]
proof fn lemma_done_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        gave_to(run[k], units[k], c),
        led_of(run, units, k).0.who[c] == j,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !hs_complete(h, cfg, led_of(run, units, k).0.ls[j], led_of(run, units, k).0.ls[j].acts),
        hs_complete(h, cfg, led_of(run, units, k + 1).0.ls[j], led_of(run, units, k + 1).0.ls[j].acts),
        run_ok(h, cfg, run, units),
        at_read(h, ls[j], at).is_prefix_of(led_of(run, units, k).0.ls[j].acts),
    ensures
        done_here(h, cfg, run[k], units[k], run[k + 1], c, led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j], ls[j], whole(run, units, ls)[j], draw_ix(run[k].hist)),
        units[k]->Datagram_d.len() <= quic::aead::MAX_UDP_PAYLOAD,
{
    hide(server_ok_run);
    let (s, w, w2) = (run[k], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_given_unit(h, cfg, run, units, k, c);
    lemma_view_there(h, cfg, run, units, k);
    lemma_view_there(h, cfg, run, units, k + 1);
    lemma_turn_said(h, cfg, run, units, ls, k, c);
    lemma_given_known(h, cfg, run, units, ls, k, c);
    assert((w.ls[j].acts + heard_more(w.ls[j], s.slots[c].q.log, run[k + 1].slots[c].q.log, at, draw_ix(s.hist))).is_prefix_of(w2.ls[j].acts)) by {
        reveal(given_known);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_slots_upto(h, cfg, run, units, k);
    assert(gens_told(s.hist, w.ls[j].acts, s.slots[c].q) && early_told(s.hist, w.ls[j].acts, s.slots[c].q)) by {
        reveal(slots_led);
    }
    lemma_unit_drew(h, cfg, run, units, k);
    assert(w.who.contains_key(c));
    crate::gen_held::lemma_held_here(h, cfg, run, units, k, c, ls[j], at);
    assert(drew_tls(h, draw_ix(s.hist), units[k]->Datagram_rnd.tls)) by {
        assert(h[draw_ix(s.hist)] == s.hist[draw_ix(s.hist)]);
    }
    reveal(done_here);
}

/// The draw of its turn is where TLS's random bytes came from.
proof fn lemma_unit_drew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        drew_tls(run[k].hist, draw_ix(run[k].hist), units[k]->Datagram_rnd.tls),
{
    let (s, u) = (run[k], units[k]);
    assert(unit_turn(s, u));
    let at = choose|at: (int, int)| #[trigger] drew_at(s.hist, u, at);
    crate::calm::lemma_begun(h, cfg, run, units, k);
    lemma_drew_tls(s.hist, u, at, u->Datagram_rnd);
    crate::came::lemma_turn_at(s.hist, u, at);
    lemma_draw_ix(s.hist, at.0);
}

/// The datagram that unit `k` gave slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_second_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k + 1].hist.len() == at + 1,
        slots_sound(run[k]),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
    ensures
        ({
            let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
            let z = ls[j];
            &&& brought(h, z, at, m, e)
            &&& {
                ||| over_moved(h, cfg, z, whole(run, units, ls)[j], m, at) || !takes_from(h, z.acts.take(m), ev_peer(h[at]))
                ||| hs_complete(h, cfg, z, z.acts.take(m)) || !hs_complete(h, cfg, z, z.acts.take(e))
                ||| over_moved(h, cfg, z, whole(run, units, ls)[j], e, at + 1)
                ||| exists|x: int| #[trigger] pass_from(h, cfg, z, whole(run, units, ls)[j], at, m, x, e)
            }
        }),
{
    hide(server_ok_run);
    let (s, w, w2) = (run[k], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let (l, m, z, q) = (w.ls[j], w2.ls[j], ls[j], s.slots[c].q);
    let from = units[k]->Datagram_from;
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, s, c, l, m, z, at);
    if !(q.h3s.conn.v_phase_spec() is Open) {
        crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
        return;
    }
    lemma_view_known(h, cfg, run, units, k, c);
    if shut_out(s.slots[c], from) {
        lemma_amps_upto(h, cfg, run, units, k);
        lemma_homes(h, cfg, run, units, k);
        lemma_paths_there(h, cfg, run, units, k);
        assert(!takes_from(h, l.acts, from)) by {
            reveal(view_known);
            lemma_shut_out(h, cfg, s, w, c, from);
        }
        return;
    }
    assert(gave_to(s, units[k], c));
    lemma_view_there(h, cfg, run, units, k + 1);
    lemma_turn_said(h, cfg, run, units, ls, k, c);
    lemma_lives_done(h, cfg, s, units[k], run[k + 1], c, l, m, z, whole(run, units, ls)[j]);
    if run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open && !hs_complete(h, cfg, l, l.acts) && hs_complete(h, cfg, m, m.acts) {
        assert(at_read(h, z, at).is_prefix_of(l.acts)) by {
            reveal(crate::heard_out::led_here);
        }
        lemma_done_there(h, cfg, run, units, ls, k, c, j, at);
        let x = lemma_pass_there(h, cfg, s, units[k], run[k + 1], c, l, m, z, whole(run, units, ls)[j], draw_ix(s.hist));
        assert(pass_from(h, cfg, z, whole(run, units, ls)[j], at, l.acts.len() as int, x, m.acts.len() as int));
    }
}

/// The handshake of the life in the end, at the unit's two views.
#[verifier::spinoff_prover]
proof fn lemma_lives_done(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, l: Life, m: Life, z: Life, y: Life)
    requires
        turn_said(h, cfg, old, u, new, c, l, m, z, y),
    ensures
        hs_complete(h, cfg, z, z.acts.take(l.acts.len() as int)) == hs_complete(h, cfg, l, l.acts),
        hs_complete(h, cfg, z, z.acts.take(m.acts.len() as int)) == hs_complete(h, cfg, m, m.acts),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) ==> over_moved(h, cfg, z, y, m.acts.len() as int, old.hist.len() as int + 1),
{
    reveal(turn_said);
    assert(z.acts.take(l.acts.len() as int) =~= l.acts && z.acts.take(m.acts.len() as int) =~= m.acts);
    crate::sealed::lemma_tls_life(h, cfg, l, z, l.acts);
    crate::sealed::lemma_tls_life(h, cfg, m, z, m.acts);
}

/// Each datagram, by each life.
#[verifier::spinoff_prover]
proof fn lemma_one_second(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
    ensures
        unlucky_turn(h, ls, at) || second_heard(h, cfg, ls[j], whole(run, units, ls)[j], at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    let d = ev_data(h[at]);
    assert(s.hist.is_prefix_of(h));
    if u is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && dcid_of(d) is Some && names(h, cfg, ls[j], at, dcid_of(d)->0) {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        lemma_unit_took(h, cfg, run, units, k, at);
        let c = lemma_reaches(h, cfg, run, units, ls, k, j, dcid_of(d)->0);
        lemma_second_given(h, cfg, run, units, ls, k, c, j, at);
        let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
        assert(brought(h, ls[j], at, m, e));
    }
    reveal(second_heard);
}

/// Every one.
pub proof fn lemma_all_second_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_second_heard(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(all_second_heard);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() implies unlucky_turn(h, ls, at) || second_heard(h, cfg, ls[j], whole(run, units, ls)[j], at) by {
        lemma_one_second(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
