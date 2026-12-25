//! `reason_ok`'s last clause (RFC 9000 §11): a violation is not passed over for a milder code. The lawful close that it refused (MM-155,
//! docs/rca/2026-12-25-violation-behind-the-close.md), the breach that it still refuses, and `closes_timely`, the clause proved of the server.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::codes::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# In particular, an endpoint MAY use any applicable error
//# code when it detects an error condition; a generic error code (such
//# as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
//# of specific error codes.
/// MM-155 (fixed), which was too strict: one packet brings CRYPTO data past what the server buffers, for which it may close, and behind it a
/// frame that breaks a rule. The server closes for the first and reads no further; the clause asked for the code of the second.
pub proof fn lemma_unread_violation_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, c: u64)
    requires
        0 <= n < a.len() && !must_close(h, cfg, l, a.take(n)) && at_once(a, n),
        must_close(h, cfg, l, a) && !closed_by_them(h, a) && !broken(h, cfg, l, a, false, c),
        may_close(h, cfg, l, a, false, c) && closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, false, c),
{
    lemma_timely_at(h, cfg, l, a, n);
    lemma_milder_fine(h, cfg, l, a, c);
}

proof fn lemma_timely_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 <= n < a.len() && !must_close(h, cfg, l, a.take(n)) && at_once(a, n),
    ensures
        timely(h, cfg, l, a),
{
    hide(must_close);
}

#[verifier::spinoff_prover]
proof fn lemma_milder_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        timely(h, cfg, l, a),
        may_close(h, cfg, l, a, false, c) && closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, false, c),
{
}

/// What a packet refused must end, it must end after it.
proof fn lemma_refused_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, n: int)
    requires
        0 <= i < n <= a.len(),
        a[i] is Refused,
    ensures
        must_close(h, cfg, l, a.take(n)),
{
    assert(a.take(n)[i] is Refused);
    assert(must_end(h, cfg, l, a.take(n)));
}

/// A packet was refused, and the clock was read before the next one came: too late for a milder code.
#[verifier::spinoff_prover]
proof fn lemma_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int, m: int)
    requires
        0 <= i < t < m < a.len(),
        a[i] is Refused && a[t] is Tick && takes_in(a[m]),
    ensures
        !timely(h, cfg, l, a),
        must_close(h, cfg, l, a),
{
    assert forall|n: int| 0 <= n <= a.len() && !must_close(h, cfg, l, #[trigger] a.take(n)) implies !at_once(a, n) by {
        if i < n {
            lemma_refused_ends(h, cfg, l, a, i, n);
        }
        assert(n <= t && a[t] is Tick && takes_in(a[m]));
    }
    lemma_refused_ends(h, cfg, l, a, i, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
}

/// The breach: the connection went on after a packet it had to end for, took in another, and closed for a reason that is no violation.
pub proof fn lemma_milder_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int, m: int, c: u64)
    requires
        0 <= i < t < m < a.len(),
        a[i] is Refused && a[t] is Tick && takes_in(a[m]),
        !broken(h, cfg, l, a, false, c) && !closed_by_them(h, a) && closed_by_us(h, a) is None,
    ensures
        !reason_ok(h, cfg, l, a, false, c),
{
    lemma_late(h, cfg, l, a, i, t, m);
}

} // verus!
