//! Packet protection into a buffer reserved up front, with its work (AEAD-COST): `protect_c`, `protect_datagram_w`
//! and the budgeted `protect_datagram_b`. The functional parts are `protect`'s (`protect_bytes`, `scan`).
use vstd::prelude::*;

use crate::aead::*;
use crate::datagram::*;
use crate::pkt_ct::*;
use crate::protect::*;
#[allow(unused_imports)]
use crate::conn::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;

verus! {

/// The send side's work per byte written (AEAD-COST): `c_seal_ct(t)` and the `t`-byte copy into the datagram are at
/// most `c_protect_byte() * t` for a packet of `t >= 1` bytes.
pub open spec fn c_protect_byte() -> nat {
    0x4_0000
}

/// `protect_datagram_b`'s cost.
pub open spec fn x_protect_datagram(d: SpecOutDatagram) -> nat {
    c_protect_byte() * out_datagram_len(d) + 1
}

/// `protect` into a buffer reserved up front (no growth), with its work.
pub fn protect_c(p: &OutPacket, k: &PacketKeys, out: &mut CapVec<u8>) -> (w: Ghost<nat>)
    requires
        protect_ok(p@),
        old(out).wf(),
        old(out)@.len() + out_packet_len(p@) <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect(p@, k@),
        rfc_protect(p@, k@).len() == out_packet_len(p@),
        w@ <= c_protect_byte() * out_packet_len(p@),
{
    let (r, Ghost(ws)) = protect_bytes(p, k);
    let Ghost(wc) = out.push_slice(r.as_slice());
    proof {
        let t = out_packet_len(p@);
        assert(ws + wc <= c_protect_byte() * t) by (nonlinear_arith)
            requires
                t >= 1,
                ws <= 1301 * t + 240000,
                wc == t,
                c_protect_byte() == 0x4_0000;
    }
    Ghost(ws + wc)
}

proof fn lemma_packets_len_prefix(s: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        packets_len(s.take(i)) <= packets_len(s),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_packets_len_prefix(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

/// `protect_datagram` into a buffer reserved up front, with its work: at most `c_protect_byte()` per byte written.
#[verifier::spinoff_prover]
pub fn protect_datagram_w(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>) -> (w: Ghost<nat>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram(d@, keys.deep_view()),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        all_keyed(d@.packets, keys.deep_view()) ==> final(out)@.len() == old(out)@.len()
            + out_datagram_len(d@),
        kept_eliciting_initial(d@.packets, keys.deep_view()) && final(out)@.len() > old(out)@.len()
            ==> final(out)@.len() == old(out)@.len() + out_datagram_len(d@),
        w@ <= c_protect_byte() * (final(out)@.len() - old(out)@.len()),
{
    hide(rfc_protect);
    hide(has_eliciting_initial);
    hide(all_keyed);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    proof {
        lemma_keyed_len(ps, kd);
    }
    let (all, elic) = scan(d, keys);
    assert(kd[0] == keys@[0].deep_view());
    if !all && elic && keys[0].is_some() {
        assert(rfc_protect_datagram(d@, kd) =~= Seq::<u8>::empty());
        assert(out@ =~= start + rfc_protect_datagram(d@, kd));
        return Ghost(0);
    }
    protect_kept_c(d, keys, out)
}

/// One step of `protect_kept_c`'s loop: the prefix through packet `i` and its length.
proof fn lemma_kept_step(ps: Seq<SpecOutPacket>, kd: Seq<Option<SpecKeyPair>>, i: int)
    requires
        0 <= i < ps.len(),
        forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
    ensures
        ps.take(i + 1).drop_last() == ps.take(i),
        ps.take(i + 1).last() == ps[i],
        protect_keyed(ps.take(i), kd).len() <= packets_len(ps.take(i)),
        packets_len(ps.take(i + 1)) <= packets_len(ps),
        packets_len(ps.take(i + 1)) == packets_len(ps.take(i)) + out_packet_len(ps[i]),
{
    hide(rfc_protect);
    hide(protect_ok);
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
    let q = ps.take(i);
    assert forall|j: int| 0 <= j < q.len() implies protect_ok(#[trigger] q[j]) by {
        assert(q[j] == ps[j]);
    }
    lemma_keyed_len(q, kd);
    lemma_packets_len_prefix(ps, i + 1);
    reveal(packets_len);
}

/// Pass 2 of `protect_datagram_w`.
#[verifier::spinoff_prover]
fn protect_kept_c(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>) -> (w: Ghost<nat>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + protect_keyed(d@.packets, keys.deep_view()),
        w@ <= c_protect_byte() * (final(out)@.len() - old(out)@.len()),
{
    hide(rfc_protect);
    hide(protect_ok);
    hide(packets_len);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    let ghost cap = out.cap();
    let ghost mut work: nat = 0;
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
            out.wf(),
            out.cap() == cap,
            start.len() + packets_len(ps) <= cap,
            out@ == start + protect_keyed(ps.take(i as int), kd),
            work <= c_protect_byte() * (out@.len() - start.len()),
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        proof {
            lemma_kept_step(ps, kd, i as int);
        }
        match &keys[si] {
            Some(kp) => {
                assert(protect_ok(ps[i as int]));
                let Ghost(wp) = protect_c(p, &kp.tx, out);
                proof {
                    work = work + wp;
                }
            },
            None => {},
        }
        i += 1;
        assert(out@ =~= start + protect_keyed(ps.take(i as int), kd));
    }
    assert(ps.take(ps.len() as int) =~= ps);
    Ghost(work)
}

/// `protect_datagram` on the budget (AEAD-COST): the datagram's protection into `out`, reserved up front, paid at
/// `c_protect_byte()` per byte written.
pub fn protect_datagram_b(d: &OutDatagram, keys: &[Option<KeyPair>; 3], out: &mut CapVec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(bud).n() >= x_protect_datagram(d@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram(d@, keys.deep_view()),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        all_keyed(d@.packets, keys.deep_view()) ==> final(out)@.len() == old(out)@.len()
            + out_datagram_len(d@),
        kept_eliciting_initial(d@.packets, keys.deep_view()) && final(out)@.len() > old(out)@.len()
            ==> final(out)@.len() == old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@),
{
    hide(rfc_protect_datagram);
    hide(all_keyed);
    hide(kept_eliciting_initial);
    let l0 = out.len();
    let Ghost(w) = protect_datagram_w(d, keys, out);
    let n = out.len() - l0;
    proof {
        // at most MAX_DATAGRAM bytes written
        assert(n <= out_datagram_len(d@) <= 1200);
        assert(0x4_0000 * n <= 0x4_0000 * out_datagram_len(d@)) by (nonlinear_arith)
            requires
                n <= out_datagram_len(d@);
    }
    tick(Tracked(bud), 0x4_0000 * (n as u64) + 1);
}

} // verus!
