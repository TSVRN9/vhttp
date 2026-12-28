//! B and E. A path that carries no 1200 bytes (RFC 9000 §14.2). That it does not is what the server determines, not what the acts show by
//! themselves: `Act::Small` says when. It may come once the path's check for 1200 bytes was waited for (`small_ok`), it has to come before the
//! server sends there after the longest wait (`small_overdue`), and from it on only probes and closes go there (`found_small`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[allow(unused_imports)]
use quic::frame::SpecFrame;

verus! {

/// The path to `x` was not forgotten since act `n`. What comes back from there after that is a new path: nothing determined of the old one, no
/// challenge to it and no answer from it says anything of the new.
pub open spec fn path_kept(a: Seq<Act>, n: int, x: Addr) -> bool {
    forall|m: int| n < m < a.len() ==> #[trigger] a[m] != (Act::Dropped { to: x })
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// The server determined that the path to `x` carries no 1200 bytes, and nothing has shown since that it does (`carried_full`).
#[verifier::opaque]
pub open spec fn found_small(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    !carried_full(h, a, x) && exists|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Small { to: x }) && path_kept(a, n, x)
}

/// Act `n` sent `x`, on the path that is there now, a challenge in a datagram of 1200 bytes, and no answer has come.
pub open spec fn full_unanswered(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && challenged(h, a, n, x, false) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    &&& path_kept(a, n, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# When
//# setting this timer, implementations are cautioned that the new path
//# could have a longer round-trip time than the original.  A value of
//# three times the larger of the current PTO or the PTO for the new path
//# (using kInitialRtt, as defined in [QUIC-RECOVERY]) is RECOMMENDED.
/// The answer to the challenge that act `n` sent to `x` was waited for long enough: three times the larger of the two PTOs, as they were when
/// it was sent, or as they are now. The RFC does not say which: a server may set a timer once, or look at the PTO when it looks at the clock.
pub open spec fn wait_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    let t = ev_now(h[a[n]->Sent_at]);
    waits_until(h, cfg, l, a.take(n), t, x) <= time_of(h, a) || waits_until(h, cfg, l, a, t, x) <= time_of(h, a)
}

/// It was waited for as long as a server may: three times the longest PTO of all the connection's paths, both as they were and as they are.
pub open spec fn wait_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    let t = ev_now(h[a[n]->Sent_at]);
    &&& waits_until(h, cfg, l, a.take(n), t, x) <= time_of(h, a) && waits_until(h, cfg, l, a, t, x) <= time_of(h, a)
    &&& t + longest_ptos(h, cfg, l, a.take(n), n as nat) <= time_of(h, a) && t + longest_ptos(h, cfg, l, a, a.len()) <= time_of(h, a)
}

/// The server may determine it: the client answers at `x`, no datagram of 1200 bytes is known to have reached it, and the answer to one with a
/// challenge was waited for.
#[verifier::opaque]
pub open spec fn small_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& validated(h, a, x) && !carried_full(h, a, x)
    &&& exists|n: int| #[trigger] full_unanswered(h, a, n, x) && wait_over(h, cfg, l, a, n, x)
}

/// Act `i` opened the answer to the challenge that act `m` sent to `x` before any server could have given it up, by the PTOs at each moment
/// between. (One that comes later validates nothing for a server that has: RFC 9000 §8.2.4.)
pub open spec fn answered_soon(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, i: int, x: Addr) -> bool {
    &&& 0 <= m < i < a.len() && a[i] is Opened && challenged(h, a.take(i + 1), m, x, true) && path_kept(a, m, x)
    &&& forall|j: int| m < j <= i + 1 ==> time_of(h, #[trigger] a.take(j)) < waits_until(h, cfg, l, a.take(j), ev_now(h[a[m]->Sent_at]), x)
}

/// The challenge that act `n` sent to `x` was the check for 1200 bytes of a path validated by then (RFC 9000 §8.2.3), and is unanswered after
/// the longest wait. One to a path not validated yet that has no answer shows nothing of its size: nobody may be there.
pub open spec fn check_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& full_unanswered(h, a, n, x) && wait_spent(h, cfg, l, a, n, x)
    &&& exists|m: int, i: int| i < n && #[trigger] answered_soon(h, cfg, l, a, m, i, x)
}

/// The server should have determined by now that the path to `x` carries no 1200 bytes, and has not. A later challenge does not put it off: else
/// a server that asks again and again would never have to.
#[verifier::opaque]
pub open spec fn small_overdue(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& validated(h, a, x) && !carried_full(h, a, x) && !found_small(h, a, x)
    &&& exists|n: int| #[trigger] check_spent(h, cfg, l, a, n, x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.4
//# Endpoints could limit the content of PMTU probes to PING and PADDING
//# frames, since packets that are larger than the current maximum
//# datagram size are more likely to be dropped by the network.
/// A datagram of `len` bytes holding `ps` may go to a path that carries no 1200 bytes: each frame is a CONNECTION_CLOSE or padding, or the
/// datagram is a PMTU probe, of 1200 bytes and nothing but PING and the frames that validate a path.
pub open spec fn spares_small(ps: Seq<SpecOutPacket>, len: nat) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> (#[trigger] ps[j].frames[i]) is ConnectionClose || ps[j].frames[i] is Padding
        || len >= MIN_INITIAL_DATAGRAM && (ps[j].frames[i] is PathChallenge || ps[j].frames[i] is PathResponse || ps[j].frames[i] is Ping)
}

/// What `sent_allowed` asks of a datagram to `x` for RFC 9000 §14.2: only what a path found too small may be sent; and nothing but a close before a
/// determination that is overdue. A connection that ends determines nothing more.
#[verifier::opaque]
pub open spec fn small_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, ps: Seq<SpecOutPacket>, len: nat) -> bool {
    &&& found_small(h, a, x) ==> spares_small(ps, len)
    &&& small_overdue(h, cfg, l, a, x) ==> only_closes(ps)
}

} // verus!
