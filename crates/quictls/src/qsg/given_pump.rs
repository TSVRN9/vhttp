//! **A pump takes TLS on**: `given.rs`'s feed, over `pump_backlog`'s steps. A module of its own, for the rlimit.

use vstd::prelude::*;

use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ate::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_heard::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_tls::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_kp::{qs_aead_close, qs_kp_glue};
use crate::glue::*;
use quic::api_spec::conn_step::conn_step_backlog_step;
use quic::api_spec::conn_vocab::*;
use quic::conn::B_PUMP;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::reassembly::{frames_grown, lemma_contiguous_mono, lemma_received_grown, rfc_contiguous, rfc_received};
use tls::api_spec::{tls_next, SpecTls};
use tls::flight::Level;
use super::given::*;

verus! {

/// TLS took byte `n` of level `l`, or `B_PUMP` bytes more than it had.
#[verifier::opaque]
spec fn taken_on(a: SpecTls, b: SpecTls, l: Level, n: nat) -> bool {
    rx_len(b, l) > n || rx_len(b, l) >= rx_len(a, l) + B_PUMP
}

/// What each step of a pump does to TLS and the connection.
#[verifier::opaque]
spec fn fed_steps(old: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand) -> bool {
    &&& conn_step_backlog_step(old.h3s.conn, v1.h3s.conn)
    &&& v1.tls == old.tls && v1.level == old.level
    &&& pump_feed(v1, v2, now, r)
    &&& pump_refeed(v2, v3, now, r)
}

#[verifier::spinoff_prover]
proof fn lemma_given_steps(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
    ensures
        fed_steps(old, v1, v2, v3, now, r),
        new.tls == v3.tls,
{
    reveal(fed_steps);
}

/// ... from the feed and the refeed.
#[verifier::spinoff_prover]
proof fn lemma_given_through(old: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand,
    l: Level, n: nat)
    requires
        waits_at(old, l),
        old.h3s.conn.v_phase_spec() is Open,
        !(old.tls.wire.out is Alert),
        got_to(old.log, l, n),
        rx_len(old.tls, l) <= n,
        fed_steps(old, v1, v2, v3, now, r),
    ensures
        taken_on(old.tls, v3.tls, l, n),
{
    hide(waits_at);
    hide(got_to);
    reveal(fed_steps);
    reveal(taken_on);
    lemma_given_feed(old, v1, v2, now, r, l, n);
    lemma_given_rest(v2, v3, now, r);
    assert(rx_len(v2.tls, l) <= rx_len(v3.tls, l));
}

/// A pump through its steps' states, by TLS's record.
#[verifier::spinoff_prover]
proof fn lemma_given_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, v1: SpecQuicServer,
    v2: SpecQuicServer, v3: SpecQuicServer, l: Level, n: nat)
    requires
        pump_mid(old, now, r, new, ev, v1, v2, v3),
        waits_at(old, l),
        old.h3s.conn.v_phase_spec() is Open,
        !(old.tls.wire.out is Alert),
        got_to(old.log, l, n),
        rx_len(old.tls, l) <= n,
    ensures
        taken_on(old.tls, new.tls, l, n),
{
    hide(waits_at);
    hide(got_to);
    hide(pump_mid);
    lemma_given_steps(old, now, r, new, ev, v1, v2, v3);
    lemma_given_through(old, v1, v2, v3, now, r, l, n);
}

/// A pump's log goes on.
proof fn lemma_pump_log(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        log_ext(old.log, new.log),
{
    hide(pump_mid);
    hide(qs_ensures_pump_backlog);
    reveal(pump_step);
    reveal(log_by);
}

/// Its steps' states.
#[verifier::spinoff_prover]
proof fn lemma_pump_parts(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    -> (v: (SpecQuicServer, SpecQuicServer, SpecQuicServer))
    requires
        pump_step(old, now, r, new, ev, prog),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        pump_mid(old, now, r, new, ev, v.0, v.1, v.2),
{
    reveal(pump_step);
    let (v1, v2, v3) = choose|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer| #[trigger]
        pump_mid(old, now, r, new, ev, v1, v2, v3);
    (v1, v2, v3)
}

/// What the pump starts from: byte `n` waits.
#[verifier::spinoff_prover]
proof fn lemma_given_ready(old: SpecQuicServer, new: SpecQuicServer, l: Level, n: nat)
    requires
        all_waits(old),
        all_waits(new),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
        log_ext(old.log, new.log),
        got_to(old.log, l, n),
        read_of(new.log, l).len() <= n,
    ensures
        waits_at(old, l),
        !(old.tls.wire.out is Alert),
        rx_len(old.tls, l) <= n,
        read_of(old.log, l).len() == rx_len(old.tls, l),
        read_of(new.log, l).len() == rx_len(new.tls, l),
{
    reveal(all_waits);
    assert(waits_ok(old, l) && waits_ok(new, l));
    lemma_log_reads(old.log, new.log, l);
}

/// **A pump**: byte `n`, which arrived in order before it, is read after it, or `B_PUMP` bytes nearer.
#[verifier::spinoff_prover]
pub proof fn lemma_given_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat),
    l: Level, n: nat)
    requires
        pump_step(old, now, r, new, ev, prog),
        all_waits(old),
        all_waits(new),
        new.h3s.conn.v_phase_spec() is Open,
        got_to(old.log, l, n),
        read_of(new.log, l).len() <= n,
    ensures
        read_of(new.log, l).len() >= read_of(old.log, l).len() + B_PUMP,
{
    hide(pump_mid);
    lemma_pump_log(old, now, r, new, ev, prog);
    let (v1, v2, v3) = lemma_pump_parts(old, now, r, new, ev, prog);
    lemma_given_ready(old, new, l, n);
    lemma_given_mid(old, now, r, new, ev, v1, v2, v3, l, n);
    reveal(taken_on);
}

} // verus!
