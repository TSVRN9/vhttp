//! The witnesses against `master::accounts` (docs/areas, mastercheck): a history it accepts, every byte given, and histories
//! it rejects whatever account `ls` is offered.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::runs::{lemma_probe, probe, probe_vn, reset_answer, vn_answer, vn_run};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_version_negotiation;

verus! {

/// The Version Negotiation run is accounted for by no connection at all.
pub proof fn lemma_master_good_vn(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ok: bool)
    requires
        read < crate::io::CLOCK_END,
    ensures
        accounts(vn_run(cfg, read, pool, from, ok), cfg, Seq::empty()),
{
    let h = vn_run(cfg, read, pool, from, ok);
    let ls = Seq::<Life>::empty();
    lemma_probe();
    lemma_probe_header();
    reveal_with_fuel(tick_of, 5);
    assert(tick_of(h, 0) == 0 && tick_of(h, 1) == 1 && tick_of(h, 3) == 1 && tick_of(h, 4) == 1);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
    assert(received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3)) by {
        lemma_probe_received(h, cfg);
    }
    crate::critic::begun::lemma_received_begun(h, cfg, ls, 3);
    crate::critic::begun::lemma_turn_none(h, cfg, ls);
    assert forall|at: int| 0 <= at < h.len() implies (#[trigger] h[at] is Recv ==> at == 3) && (h[at] is Sent ==> at == 4) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4);
    }
    assert(versions_told(h, 4));
}

/// The probe is answered with Version Negotiation.
#[verifier::spinoff_prover]
proof fn lemma_probe_received(h: Seq<Ev>, cfg: SpecConfig)
    requires
        h.len() == 5,
        h[3] is Recv && ev_data(h[3]) == probe(),
        h[4] is Sent && ev_peer(h[4]) == ev_peer(h[3]),
        rfc_version_negotiation(probe()) == Some(ev_data(h[4])),
    ensures
        received_ok(h, cfg, Seq::empty(), 3) && answered_ok(h, cfg, Seq::empty(), 3),
{
    lemma_probe();
    lemma_probe_header();
    assert(!opens_conn(h, cfg, Seq::empty(), 3));
    crate::critic::answers::lemma_version_answer(h, cfg, Seq::empty(), 3);
}

proof fn lemma_probe_header()
    ensures
        rfc_header(probe(), LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. }),
{
    lemma_probe();
    // only a header of that kind has a Version Negotiation answer
    assert(rfc_version_negotiation(probe()) is Some);
}

/// A datagram long enough to open a connection came before event `i`.
pub open spec fn client_before(h: Seq<Ev>, i: int) -> bool {
    exists|b: int| 0 <= b < i && b < h.len() && #[trigger] h[b] is Recv && ev_data(h[b]).len() >= MIN_INITIAL_DATAGRAM
}

/// Whatever the account, a server that sends before a client came sends a Version Negotiation answer or a Stateless Reset, and nothing else.
pub proof fn lemma_master_unprompted_send_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, i: int)
    requires
        0 <= i < h.len(),
        h[i] is Sent,
        !vn_answer(h, i),
        !reset_answer(h, cfg, i),
        !client_before(h, i),
    ensures
        !accounts(h, cfg, ls),
{
    hide(asleep_ok_in);
    if accounts(h, cfg, ls) {
        assert(sent_for(h, cfg, ls, i));
        if retry_ok(h, cfg, ls, i) {
            assert(h[i - 1] is Recv);
            assert(client_before(h, i));
        }
        if close_made(h, cfg, ls, i) {
            lemma_close_after_client(h, cfg, ls, i);
        }
        assert(!stateless_reset(h, cfg, ls, i)) by {
            if stateless_reset(h, cfg, ls, i) {
                lemma_reset_answers(h, cfg, i);
            }
        }
        let (j, n) = choose|j: int, n: int| #![trigger ls[j].acts[n]]
            0 <= j < ls.len() && 0 <= n < ls[j].acts.len() && takes(ls[j].acts[n], i);
        lemma_life_begins(h, cfg, ls[j], n, i);
    }
}

/// A refusing close answers a datagram long enough to open a connection.
proof fn lemma_close_after_client(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, i: int)
    requires
        close_made(h, cfg, ls, i),
        0 <= i < h.len(),
    ensures
        client_before(h, i),
{
    reveal(close_made);
    reveal(close_bytes);
    assert(h[i - 1] is Recv && ev_data(h[i - 1]).len() >= MIN_INITIAL_DATAGRAM);
}

proof fn lemma_reset_answers(h: Seq<Ev>, cfg: SpecConfig, i: int)
    requires
        reset_answers(h, cfg, i),
        0 <= i < h.len() && h[i] is Sent,
    ensures
        reset_answer(h, cfg, i),
{
    let pool = choose|pool: Seq<u8>| #[trigger] work_pool(h.take(i - 1), pool) && quic::stateless::rfc_reset_answer(
        cfg.reset_key,
        ev_data(h[i - 1]),
        tls_part(pool),
    ) == Some(ev_data(h[i]));
    assert(super::runs::resets_with(h, cfg, i, tls_part(pool)));
}

proof fn lemma_life_begins(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, i: int)
    requires
        life_acted(h, cfg, l),
        0 <= n < l.acts.len(),
        takes(l.acts[n], i),
        0 <= i < h.len(),
        h[i] is Sent,
    ensures
        client_before(h, i),
{
    let a = l.acts.take(n);
    let x = l.acts[0];
    assert(l.acts.take(0) =~= Seq::<Act>::empty());
    assert(act_ok(h, cfg, l, Seq::empty(), x));
    assert(act_ok(h, cfg, l, a, l.acts[n]));
    lemma_first_act(h, cfg, l, x);
    if n == 0 {
        lemma_sent_after(h, cfg, l, Seq::empty(), l.acts[n], i);
    } else {
        lemma_sent_after(h, cfg, l, a, l.acts[n], i);
        assert(a[0] == x);
        assert(before(x, i));
    }
}

/// A packet taken up came in a datagram received.
proof fn lemma_opened_recv(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain)
    requires
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        0 <= at < h.len(),
        h[at] is Recv,
{
    assert(taken_ok(h, cfg, l, a, at, off, gen, seen, p));
}

proof fn lemma_refused_recv(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain, code: u64)
    requires
        refused_ok(h, cfg, l, a, at, off, gen, seen, p, code),
    ensures
        0 <= at < h.len(),
        h[at] is Recv,
{
}

/// A life begins with a datagram received, of 1200 bytes or more (RFC 9000 §14.1).
pub proof fn lemma_first_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act)
    requires
        act_ok(h, cfg, l, Seq::empty(), x),
    ensures
        x is Opened || x is Refused,
        x matches Act::Opened { at, .. } ==> 0 <= at < h.len() && h[at] is Recv && ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM,
        x matches Act::Refused { at, .. } ==> 0 <= at < h.len() && h[at] is Recv && ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM,
{
    match x {
        Act::Opened { at, off, gen, seen, p } => {
            lemma_opened_recv(h, cfg, l, Seq::empty(), at, off, gen, seen, p);
        },
        Act::Refused { at, off, gen, seen, p, code } => {
            lemma_refused_recv(h, cfg, l, Seq::empty(), at, off, gen, seen, p, code);
        },
        _ => {},
    }
}

/// What takes a `Sent` event is a `Sent` act, and every act before it rests on earlier events.
proof fn lemma_sent_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, i: int)
    requires
        act_ok(h, cfg, l, a, y),
        takes(y, i),
        0 <= i < h.len(),
        h[i] is Sent,
    ensures
        a.len() > 0,
        forall|m: int| 0 <= m < a.len() ==> before(#[trigger] a[m], i),
{
    match y {
        Act::Opened { at, off, gen, seen, p } => {
            lemma_opened_recv(h, cfg, l, a, at, off, gen, seen, p);
        },
        Act::Refused { at, off, gen, seen, p, code } => {
            lemma_refused_recv(h, cfg, l, a, at, off, gen, seen, p, code);
        },
        Act::Sent { at, ps, gens } => {
            lemma_sent_before(h, cfg, l, a, at, ps, gens);
        },
        _ => {},
    }
}

proof fn lemma_sent_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<quic::datagram::SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        forall|m: int| 0 <= m < a.len() ==> before(#[trigger] a[m], at),
{
}

/// The clock never runs back, whatever the account (what MC-3 and MC-6 had it do).
pub proof fn lemma_master_clock_back_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, i: int, j: int)
    requires
        0 <= i < j < h.len(),
        h[i] is Clock,
        h[j] is Clock,
        ev_now(h[j]) < ev_now(h[i]),
    ensures
        !accounts(h, cfg, ls),
{
    if accounts(h, cfg, ls) {
        assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {}
        lemma_clock_up(h, i, j);
    }
}

proof fn lemma_clock_up(h: Seq<Ev>, i: int, j: int)
    requires
        0 <= i <= j < h.len(),
        h[i] is Clock,
        forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at),
    ensures
        i <= tick_of(h, j) <= j,
        ev_now(h[i]) <= ev_now(h[tick_of(h, j)]),
    decreases j - i,
{
    if i < j {
        lemma_clock_up(h, i, j - 1);
        assert(clock_ok(h, j));
    }
}

/// Nor does a datagram come at a time that is not its turn's.
pub proof fn lemma_master_free_time_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, i: int)
    requires
        0 <= i < h.len(),
        h[i] is Recv || h[i] is Sent,
        ev_now(h[i]) != ev_now(h[tick_of(h, i)]),
    ensures
        !accounts(h, cfg, ls),
{
    if accounts(h, cfg, ls) {
        assert(clock_ok(h, i));
    }
}

} // verus!
