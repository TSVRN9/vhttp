//! The 1-RTT keys over a run of the server (RFC 9001 §5.5, §6): `keys_ok`, a conjunct of `server_ok_run`, and that every
//! step keeps it.
#![allow(unused_imports)]  // spec and proof code only: erased in a plain build
use vstd::prelude::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::compose::step_ok;
use quic::route::ConnId;
use quictls::api::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_order::KpHist;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// The 1-RTT keys over the run: every connection has one history of its key phase (`KpHist`: the keys in order, and for
/// each packet number sealed or opened, the key it went with) that every view's key phase is at the end of. Between two
/// views the history grows by seals, opens and key updates only (`key_moved`, `kp_reach`), or starts at the keys' install.
/// It starts at the one install of the connection's life, from TLS's 1-RTT secrets (`kp_installed`, `held_ok`): keys once
/// forgotten never come back.
/// `kp_hist_ok` of it gives §6.4's order over the connection's whole life, and no nonce used twice under one key.
#[verifier::opaque]
pub open spec fn keys_ok(run: Seq<SpecServer>) -> bool {
    forall|c: ConnId| #[trigger] has_keys(run, c)
}

/// Connection `c` has a key history over the run.
pub open spec fn has_keys(run: Seq<SpecServer>, c: ConnId) -> bool {
    exists|hs: Seq<KpHist>| #[trigger] conn_keys(run, c, hs)
}

/// `hs[i]` is connection `c`'s key history at view `i`.
pub open spec fn conn_keys(run: Seq<SpecServer>, c: ConnId, hs: Seq<KpHist>) -> bool {
    &&& hs.len() == run.len()
    &&& forall|i: int| #![trigger hs[i]] 0 <= i < run.len() ==> view_keys(run[i], c, hs[i])
    &&& forall|i: int| #![trigger hs[i + 1]] 0 <= i < run.len() - 1 ==> step_keys(run[i], hs[i], run[i + 1], hs[i + 1], c)
}

/// `h` is the history of connection `c`'s keys at `s`, if it has `c`.
pub open spec fn view_keys(s: SpecServer, c: ConnId, h: KpHist) -> bool {
    s.slots.contains_key(c) ==> key_hist_ok(s.slots[c].q, h)
}

/// The step from `a` to `b` takes connection `c`'s history `h` to `n`, if both have `c`.
pub open spec fn step_keys(a: SpecServer, h: KpHist, b: SpecServer, n: KpHist, c: ConnId) -> bool {
    a.slots.contains_key(c) && b.slots.contains_key(c) ==> key_moved(a.slots[c].q, h, b.slots[c].q, n)
}

/// One more view.
proof fn lemma_conn_keys_push(run: Seq<SpecServer>, new: SpecServer, c: ConnId, hs: Seq<KpHist>, n: KpHist)
    requires
        run.len() > 0,
        conn_keys(run, c, hs),
        view_keys(new, c, n),
        step_keys(run.last(), hs.last(), new, n, c),
    ensures
        conn_keys(run.push(new), c, hs.push(n)),
        has_keys(run.push(new), c),
{
    hide(view_keys);
    hide(step_keys);
    let (r2, h2) = (run.push(new), hs.push(n));
    assert forall|i: int| #![trigger h2[i]] 0 <= i < r2.len() implies view_keys(r2[i], c, h2[i]) by {
        if i < run.len() {
            assert(h2[i] == hs[i] && r2[i] == run[i]);
        }
    }
    assert forall|i: int| #![trigger h2[i + 1]] 0 <= i < r2.len() - 1 implies step_keys(r2[i], h2[i], r2[i + 1], h2[i + 1], c) by {
        assert(h2[i] == hs[i] && r2[i] == run[i]);
        if i + 1 < run.len() {
            assert(h2[i + 1] == hs[i + 1] && r2[i + 1] == run[i + 1]);
        }
    }
    assert(conn_keys(r2, c, h2));
}

/// A connection no step moved keeps its history.
proof fn lemma_same_keys(a: SpecQuicServer, h: KpHist)
    requires
        key_hist_ok(a, h),
    ensures
        key_moved(a, h, a, h),
{
    quic::api_spec::p4d_order::lemma_kp_reach_refl(h);
    quictls::api_spec::qs_held::lemma_ext_refl(a.log);
}

proof fn lemma_keys_last(run: Seq<SpecServer>, c: ConnId, hs: Seq<KpHist>)
    requires
        run.len() > 0,
        conn_keys(run, c, hs),
    ensures
        view_keys(run.last(), c, hs.last()),
        hs.len() == run.len(),
{
    hide(view_keys);
    hide(step_keys);
    assert(view_keys(run[run.len() - 1], c, hs[run.len() - 1]));
}

proof fn lemma_view_same(a: SpecServer, b: SpecServer, c: ConnId, h: KpHist)
    requires
        view_keys(a, c, h),
        b.slots == a.slots,
    ensures
        view_keys(b, c, h),
        step_keys(a, h, b, h, c),
{
    hide(key_hist_ok);
    hide(key_moved);
    if a.slots.contains_key(c) {
        lemma_same_keys(a.slots[c].q, h);
    }
}

/// `keys_ok` past a step that moves no slot.
#[verifier::spinoff_prover]
pub proof fn lemma_keys_same(run: Seq<SpecServer>, new: SpecServer)
    requires
        run.len() > 0,
        keys_ok(run),
        new.slots == run.last().slots,
    ensures
        keys_ok(run.push(new)),
{
    hide(conn_keys);
    hide(view_keys);
    hide(step_keys);
    reveal(keys_ok);
    let old = run.last();
    assert forall|c: ConnId| #[trigger] has_keys(run.push(new), c) by {
        assert(has_keys(run, c));
        let hs = choose|hs: Seq<KpHist>| #[trigger] conn_keys(run, c, hs);
        lemma_keys_last(run, c, hs);
        lemma_view_same(old, new, c, hs.last());
        lemma_conn_keys_push(run, new, c, hs, hs.last());
    }
}

/// No connection, no key: `keys_ok` where the run starts.
pub proof fn lemma_keys_boot(s0: SpecServer)
    requires
        s0.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        keys_ok(seq![s0]),
{
    reveal(keys_ok);
    assert forall|c: ConnId| #[trigger] has_keys(seq![s0], c) by {
        assert(conn_keys(seq![s0], c, seq![arbitrary::<KpHist>()]));
    }
}

/// The 1-RTT keys: a connection moved by one of its relations carries its key history (`lemma_key_step`).
proof fn lemma_moved_keys(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer, h: KpHist) -> (n: KpHist)
    requires
        conn_moved(names, a, b),
        key_hist_ok(a, h),
    ensures
        key_moved(a, h, b, n),
        key_hist_ok(b, n),
{
    if a == b {
        lemma_same_keys(a, h);
        return h;
    }
    quictls::api::lemma_key_step(a, b);
    assert(key_carried(a, b));
    choose|n: KpHist| #[trigger] key_moved(a, h, b, n)
}

/// A slot a unit creates has a key history (`dispatch_ok`'s NewInitial: `accepted_ok`).
proof fn lemma_new_slot_keys(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        key_started(new.slots[c].q),
{
    hide(key_started);
    quictls::api::lemma_key_step(new.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
        },
        _ => {},
    }
}

/// One step appended to a run meeting `keys_ok` meets it.
pub proof fn lemma_run_push_keys(run: Seq<SpecServer>, u: Unit, new: SpecServer)
    requires
        run.len() > 0,
        keys_ok(run),
        step_ok(run.last(), u, new),
    ensures
        keys_ok(run.push(new)),
{
    reveal(keys_ok);
    let old = run.last();
    let r2 = run.push(new);
    assert forall|c: ConnId| #[trigger] has_keys(r2, c) by {
        assert(has_keys(run, c));
        let hs = choose|hs: Seq<KpHist>| #[trigger] conn_keys(run, c, hs);
        assert(view_keys(old, c, hs[run.len() - 1]));
        let n = if !new.slots.contains_key(c) {
            arbitrary()
        } else if old.slots.contains_key(c) {
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            lemma_moved_keys(cert_names(old.cfg), old.slots[c].q, new.slots[c].q, hs[run.len() - 1])
        } else {
            lemma_new_slot_keys(old, u, new, c);
            choose|n: KpHist| #[trigger] key_hist_ok(new.slots[c].q, n)
        };
        lemma_conn_keys_push(run, new, c, hs, n);
    }
}

} // verus!
