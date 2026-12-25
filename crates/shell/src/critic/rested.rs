//! `rested::acts_rested`, the clause of `accounts_proved` for `heard::taken_rest`: `life_ok` asks no less, and `accounts_proved` refuses
//! a history in which one of the server's lives took a packet it had to drop.
#![allow(unused_imports)]
use vstd::prelude::*;

use quic::payload::PacketKind;

use crate::heard::*;
use crate::master::*;
use crate::rested::*;
use crate::theorem::*;

verus! {

#[verifier::spinoff_prover]
proof fn lemma_opened_rests(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
    ensures
        act_rested(h, l, a, x),
{
    match x {
        Act::Opened { at, off, gen, seen, p } => lemma_heard_rest(h, cfg, l, a, at, off, gen, seen, p, 0),
        Act::Refused { at, off, gen, seen, p, code } => lemma_heard_rest(h, cfg, l, a, at, off, gen, seen, p, code),
        _ => {},
    }
}

/// The clause asks nothing `life_ok` does not.
#[verifier::spinoff_prover]
pub proof fn lemma_life_rested(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        acts_rested(h, l),
{
    hide(act_ok);
    reveal(acts_rested);
    assert forall|i: int| 0 <= i < l.acts.len() implies act_rested(h, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        lemma_opened_rests(h, cfg, l, l.acts.take(i), l.acts[i]);
    }
}

/// A life with one packet that is not as `taken_rest` has it is refused.
proof fn lemma_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        !act_rested(h, ls[j], ls[j].acts.take(i), ls[j].acts[i]),
    ensures
        !accounts_proved(h, cfg, ls),
{
    reveal(acts_rested);
    assert(!acts_rested(h, ls[j]));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2
//# Packets that are matched to an existing connection are discarded if
//# the packets are inconsistent with the state of that connection.
/// A packet to a connection ID that this life never had: another connection's.
pub proof fn lemma_foreign_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Opened { p, .. } && p.dcid != ls[j].odcid && !issued_id(h, ls[j], p.dcid),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_packet_rejects(h, cfg, ls, j, i);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.1
//# A server MUST discard an Initial packet that is carried in a UDP
//# datagram with a payload that is smaller than the smallest allowed
//# maximum datagram size of 1200 bytes.
/// An Initial packet in a small datagram, or, after the first packet, from another ID than the client's first (RFC 9000 §7.2).
pub proof fn lemma_bad_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= i < ls[j].acts.len(),
        ls[j].acts[i] matches Act::Opened { at, p, .. } && p.kind is Initial && (ev_data(h[at]).len() < 1200 || i > 0 && p.scid != first_scid(
            ls[j].acts,
        )),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if i > 0 {
        assert(ls[j].acts.take(i)[0] == ls[j].acts[0]);
    }
    lemma_packet_rejects(h, cfg, ls, j, i);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.
/// Packet `i` came after packet `k` with a higher number, under older keys.
pub proof fn lemma_old_keys_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, k: int, i: int)
    requires
        0 <= j < ls.len(),
        0 <= k < i < ls[j].acts.len(),
        ls[j].acts[k] matches Act::Opened { gen: m, p: z, .. } && z.kind is OneRtt && (ls[j].acts[i] matches Act::Opened { gen, p, .. }
            && p.kind is OneRtt && gen < m && z.pn < p.pn),
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(ls[j].acts.take(i)[k] == ls[j].acts[k]);
    lemma_packet_rejects(h, cfg, ls, j, i);
}

} // verus!
