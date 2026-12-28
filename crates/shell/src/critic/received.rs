//! What the received half of the account refuses: each clause on what a life received, broken in one place.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
#[cfg(verus_keep_ghost)]
use crate::critic::master_rejects::lemma_hidden_packet_rejects;
use crate::fed::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::outs::*;
use crate::ran::*;
use crate::story::*;
use crate::theorem::*;
use crate::tp_ids::*;
use quic::api_spec::p10a::*;
use quic::datagram::SpecPlain;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
use tls::flight::Level;

verus! {

/// No life has all the packets and calls of TLS that the connection in slot `c` had logged at view `k`: one is left out.
pub proof fn lemma_story_hides_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId)
    requires
        0 <= k < y.run.len(),
        y.run[k].slots.contains_key(c),
        forall|j: int| 0 <= j < y.ls.len() ==> count(raw(h, (#[trigger] y.ls[j]).acts)) < count(y.run[k].slots[c].q.log),
    ensures
        !accounted_by(h, cfg, y),
{
    hide(server_ok_run);
    if accounted_by(h, cfg, y) {
        reveal(accounted_by);
        reveal(conns_told);
        let (j, b) = choose|j: int, b: int| 0 <= j < y.ls.len() && #[trigger] conn_told(y.run, h, cfg, y.ls[j], b, k, c);
        let (l, log) = (y.ls[j], y.run[k].slots[c].q.log);
        assert(made_at(y.run, b, k, c));
        let n = choose|n: int| 0 <= n <= l.acts.len() && #[trigger] told_by(h, cfg.chains, upto(l, n), log);
        lemma_hidden_packet_rejects(h, cfg.chains, l, log, n);
    }
}

/// The TLS of the connection in slot `c` at view `k` is not where RFC 8446's server is after the calls of any life's first acts: it
/// skipped a call, made one up, or answered otherwise.
pub proof fn lemma_other_tls_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Story, k: int, c: ConnId)
    requires
        0 <= k < y.run.len(),
        y.run[k].slots.contains_key(c),
        forall|j: int, n: int| 0 <= j < y.ls.len() && 0 <= n <= y.ls[j].acts.len() ==> !#[trigger] tls_at(h, cfg, upto(y.ls[j], n), y.run[k].slots[c].q),
    ensures
        !accounted_by(h, cfg, y),
{
    hide(server_ok_run);
    if accounted_by(h, cfg, y) {
        reveal(accounted_by);
        reveal(conns_told);
        let (j, b) = choose|j: int, b: int| 0 <= j < y.ls.len() && #[trigger] conn_told(y.run, h, cfg, y.ls[j], b, k, c);
        assert(made_at(y.run, b, k, c));
    }
}

/// `tls_at` itself: a state of TLS, or answers, that the acts do not give.
pub proof fn lemma_tls_moved_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        tls(h, cfg, l, l.acts).0 != q.tls.hs || tls(h, cfg, l, l.acts).1 != quictls::api_spec::qs_tls::answers(q.log),
    ensures
        !tls_at(h, cfg, l, q),
{
    reveal(tls_at);
}

/// A later turn's account that lost a life, an act or a step of the last one's.
pub proof fn lemma_forgets_rejects(y: Story, z: Story, j: int)
    requires
        z.ls.len() < y.ls.len() || z.run.len() < y.run.len() || 0 <= j < y.ls.len() && z.ls[j].acts.len() < y.ls[j].acts.len(),
    ensures
        !goes_on(y, z),
{
    reveal(goes_on);
    if goes_on(y, z) {
        if 0 <= j < y.ls.len() {
            assert(life_grows(y.ls[j], z.ls[j]));
        }
    }
}

/// A packet of a datagram of another turn that was not one held back.
pub proof fn lemma_other_turn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] == (Act::Opened { at, off, gen, seen, p }),
        !this_turns(h, l.acts.take(i), at),
        !held_back(h, cfg, l, l.acts.take(i), at, p),
    ensures
        !all_came(h, cfg, l),
{
    reveal(all_came);
    if all_came(h, cfg, l) {
        assert(came(h, cfg, l, l.acts.take(i), l.acts[i]));
    }
}

/// MM-97 (fixed): the datagram that began the connection was refused, and it then takes a packet of another one before its first clock
/// read: `this_turns` compared a datagram with those of packets that opened alone.
pub proof fn lemma_other_than_the_refused_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        last_tick(a) is None,
        a.len() > 0,
        a[0] matches Act::Refused { at: b, .. } && tick_of(h, b) != tick_of(h, at),
    ensures
        !this_turns(h, a, at),
{
}

/// A packet taken after the life's clock went back: a late one passed off as of an earlier turn.
pub proof fn lemma_ticks_back_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, at: int, b: int)
    requires
        0 <= j < ls.len(),
        0 <= i < k < ls[j].acts.len(),
        ls[j].acts[i] == (Act::Tick { at }),
        ls[j].acts[k] == (Act::Tick { at: b }),
        b <= at,
    ensures
        !lives_told(h, cfg, ls),
{
    if lives_told(h, cfg, ls) {
        assert(crate::lives::ticks_ok(h, ls[j]));
    }
}

/// A packet of a later datagram, before any clock read of the life, whose first packet was refused.
pub proof fn lemma_untimed_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] == (Act::Opened { at, off, gen, seen, p }),
        last_tick(l.acts.take(i)) is None,
        at != born(l),
    ensures
        !all_came(h, cfg, l),
{
    reveal(all_came);
    if all_came(h, cfg, l) {
        assert(came(h, cfg, l, l.acts.take(i), l.acts[i]));
    }
}

/// TLS was given bytes that are not the next of the level's stream: some were left out, or given twice.
pub proof fn lemma_skipped_crypto_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, level: Level, data: Seq<u8>, rand: int)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] == (Act::Tls { level, data, rand }),
        ({
            let a = l.acts.take(i);
            let b = in_order_of(crypto_chunks(frames_in(h, a), kind_at(level)));
            let n = tls_fed(a, level);
            n + data.len() > b.len() || data != b.subrange(n as int, (n + data.len()) as int)
        }),
    ensures
        !acts_heard(h, cfg, l),
{
    reveal(acts_heard);
}

/// An Initial packet refused after a Handshake packet of the life was opened: its keys were gone, and it may not be processed (RFC 9001
/// §4.9.1).
pub proof fn lemma_refused_initial_late_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int, m: int)
    requires
        0 <= m < i < l.acts.len(),
        l.acts[i] matches Act::Refused { p, .. } && p.kind is Initial,
        l.acts[m] matches Act::Opened { p, .. } && p.kind is Handshake,
    ensures
        !acts_heard(h, cfg, l),
{
    reveal(acts_heard);
    reveal(keys_gone);
    assert(l.acts.take(i)[m] == l.acts[m]);
}

/// A life whose first packet went to another ID than the one it goes by, or was no Initial.
pub proof fn lemma_first_elsewhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        l.acts.len() > 0,
        l.acts[0] == (Act::Opened { at, off, gen, seen, p }) || exists|code: u64| l.acts[0] == (Act::Refused { at, off, gen, seen, p, code }),
        p.dcid != l.odcid || !(p.kind is Initial),
    ensures
        !all_came(h, cfg, l),
{
    reveal(all_came);
    if all_came(h, cfg, l) {
        assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
}

/// A life that begins with no packet: the one its connection was accepted for is left out.
pub proof fn lemma_first_left_out_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() == 0 || !(l.acts[0] is Opened || l.acts[0] is Refused),
    ensures
        !all_came(h, cfg, l),
{
    reveal(all_came);
    if all_came(h, cfg, l) {
        assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
}

/// Our parameters name another ID than the one the client's first datagram went to, with no Retry.
pub proof fn lemma_wrong_odcid_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        params_plain(cfg),
        l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused),
        !(token_in(h, cfg, born(l)) is Valid),
        rfc_transport_params(l.tp, false) matches Ok(t) ==> t.original_destination_connection_id != Some(l.odcid),
    ensures
        !all_came(h, cfg, l),
{
    reveal(all_came);
    reveal(ids_told);
    if all_came(h, cfg, l) {
        assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
}

} // verus!
