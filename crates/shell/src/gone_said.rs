//! `master::end_told` but for the client's token. A datagram that ends in the token and resets nothing (RFC 9000 §10.3.1) is no end of the
//! connection: the excuses of a close that never went ask only that nothing else had ended it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_gone::{lemma_asked_blind, lemma_blind_closed, lemma_retire_blind};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::master::*;
use crate::outs::*;
use crate::strip::*;
use crate::theorem::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::{spent_all, spent_count};
use quic::payload::PacketKind;

verus! {

/// What the acts `a` say of the connection's end: an end closed it, it had nothing to send with, or its path was asked after.
#[verifier::opaque]
pub open spec fn end_said(h: Seq<Ev>, a: Seq<Act>) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| told_retire(a)
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_path(h, a)
}

pub proof fn lemma_said_told(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        end_said(h, a),
    ensures
        end_told(h, a, at),
{
    reveal(end_said);
    reveal(end_told);
}

/// With no datagram ending in the token it is all of `end_told`.
pub proof fn lemma_untold(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        !end_said(h, a),
        !token_came(h, a, at),
    ensures
        !end_told(h, a, at),
{
    reveal(end_said);
    reveal(end_told);
}

/// It is blind to loss recovery's acts.
pub proof fn lemma_said_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        starts(a) && starts(b),
        strip(a) == strip(b),
        end_said(h, a),
    ensures
        end_said(h, b),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_closed(h, a);
    lemma_blind_closed(h, b);
    reveal(end_said);
    if told_retire(a) {
        lemma_retire_blind(a, b);
    }
    if asked_path(h, a) {
        lemma_asked_blind(h, a, b);
    }
}

/// The reasons that a connection's logs give, the token apart, are the acts'.
pub proof fn lemma_logs_said(h: Seq<Ev>, a: Seq<Act>, c: SpecConn)
    requires
        logs_as(h, a, c),
        closed_sent(c) || peer_end(c) || retire_end(c) || spent_all(c.out_log),
    ensures
        end_said(h, a),
{
    reveal(logs_as);
    reveal(end_said);
    let rx = c.rx_log;
    if closed_sent(c) {
        lemma_closed_told(h, a, c);
    } else if peer_end(c) {
        lemma_peer_told(h, a, c);
    } else if retire_end(c) {
        let n = lemma_last_took(h, a, rx);
        let i = choose|i: int| 0 <= i < rx.last().p.frames.len() && quic::conn::retires(#[trigger] rx.last().p.frames[i]);
        assert(a[n]->Opened_p.frames[i] is NewConnectionId);
        assert(retires_at(a, n));
        assert(told_retire(a));
    } else {
        lemma_unfold_v_out_log(c);
        lemma_spent_acts(h, a, c.out_log);
    }
}

} // verus!
