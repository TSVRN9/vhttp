//! P4D-PIPE: the datagram walk with the 1-RTT key phase (RFC 9001 §6, §6.6; `api_spec::p4d_pipe`). The walk is
//! `open_datagram_w`'s with the 1-RTT case through `KeyPhaseApi::open_1rtt`, every failed long-header packet counted
//! in `f`, and no packet opened once the failures across all keys pass the integrity limit (`rx_over`).
#![allow(unused_imports)]
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::VARINT_MAX;
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_packet_slots, m_open, m_open_pkt, m_payload, sized};
use byteq::capvec::CapVec;
use crate::aead::*;
use crate::api::p4d::*;
use crate::api_spec::p4d::*;
use crate::api_spec::opened::*;
use crate::api_spec::p4d_pipe::*;
use crate::api_spec::passes::*;
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::conn::*;
use crate::datagram::*;
use crate::frame::{Frame, SpecFrame};
use crate::header::*;
#[cfg(verus_keep_ghost)]
use crate::key_phase::sat_u64;
use crate::key_phase::KeyPhase;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_view;
use crate::payload::PacketKind;
use crate::protect::*;
use crate::protect_b::*;
use crate::walk_own::*;

verus! {

/// `rx_over(kp, f)` from `f` and the key phase's saturated count `kpf` (0 without a key phase).
fn over(f: u64, kpf: u64) -> (r: bool)
    ensures
        r == (f as nat + kpf as nat > integ_limit()),
{
    kpf > 0x10_0000_0000_0000 || f > 0x10_0000_0000_0000 - kpf
}

/// The key phase's saturated failure count, 0 without one.
fn kp_failed(kp: &Option<KeyPhase>) -> (r: u64)
    requires
        opt_kp_wf(*kp),
    ensures
        r as nat == match opt_kp_view(*kp) {
            Some(k) => sat_u64(k.failed) as nat,
            None => 0nat,
        },
{
    match kp {
        Some(x) => x.failed(),
        None => 0,
    }
}

/// `rfc_unprotect_at_kp`'s key-phase case: the 1-RTT packet `pkt` opened through `KeyPhaseApi::open_1rtt`.
fn open_1rtt_kp(
    pkt: &[u8],
    dcid: Vec<u8>,
    scid: Vec<u8>,
    token: Vec<u8>,
    o: usize,
    k: &mut KeyPhase,
    largest: Option<u64>,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>)
    requires
        old(k).wf(),
        1 <= o,
        o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
        !pn_exhausted(largest),
        hp_same(old(k).view().next, nn@),
        dcid@.len() <= MAX_CID_LEN,
        scid@.len() <= MAX_CID_LEN,
        old(b).n() >= c_open_pkt(pkt.len() as nat),
    ensures
        sized() ==> final(b).asked() <= old(b).asked() + m_open_pkt(pkt@.len()),
        r matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).0,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).1,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).2,
            open_1rtt_err_in(pkt@, o as nat, old(k).view(), largest).3,
        ),
        final(k).wf(),
        ({
            let s = rfc_open_1rtt(pkt@, o as nat, old(k).view(), largest);
            &&& unprotect_view(r) == match s {
                None => Ok((None, pkt.len() as nat)),
                Some((pn, Err(c), _)) => Err(
                    (
                        c,
                        SpecPlain {
                            kind: PacketKind::OneRtt,
                            dcid: dcid@,
                            scid: scid@,
                            token: token@,
                            pn,
                            frames: Seq::empty(),
                        },
                    ),
                ),
                Some((pn, Ok(fs), _)) => Ok(
                    (
                        Some(
                            SpecPlain {
                                kind: PacketKind::OneRtt,
                                dcid: dcid@,
                                scid: scid@,
                                token: token@,
                                pn,
                                frames: fs,
                            },
                        ),
                        pkt.len() as nat,
                    ),
                ),
            }
            &&& final(k).view() == kp_rx_next(old(k).view(), s, nn@, now, pto)
        }),
        r matches Ok((Some(p), _)) ==> plain_wf(p@),
        r matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= x_open_datagram(pkt.len() as nat),
        old(b).n() - final(b).n() <= c_open_pkt(pkt.len() as nat),
{
    let ghost v = k.view();
    let (res, sel) = k.open_1rtt(pkt, o, largest, nn, now, pto, Tracked(b));
    proof {
        let s = rfc_open_1rtt(pkt@, o as nat, v, largest);
        lemma_kp_rx_next(v, k.view(), s, nn@, now, pto);
        let ks = key_sel(v, kp_bit(pkt@, o as nat, v.cur.rx.hp), kp_pn(pkt@, o as nat, v.cur.rx.hp, largest));
        lemma_open_wf(pkt@, PacketKind::OneRtt, o as nat, sel_keys(v, ks), largest);
    }
    let end = pkt.len();
    match res {
        Ok(None) => Ok((None, end)),
        Ok(Some((pn, frames))) => Ok(
            (Some(PlainPacket { kind: PacketKind::OneRtt, dcid, scid, token, pn, frames }), end),
        ),
        Err((pn, c)) => {
            let frames = Vec::new();
            assert(frames_view(frames@) =~= Seq::<SpecFrame>::empty());
            Err((c, PlainPacket { kind: PacketKind::OneRtt, dcid, scid, token, pn, frames }))
        },
    }
}

/// `rfc_unprotect_at_kp`: `unprotect_at` with the key phase's 1-RTT case and the failed long-header count.
#[verifier::spinoff_prover]
fn unprotect_at_kp(
    pkt: &[u8],
    kind: PacketKind,
    dcid: Vec<u8>,
    scid: Vec<u8>,
    token: Vec<u8>,
    o: usize,
    keys: &[Option<&KeyPair>; 3],
    largest: &[Option<u64>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>)
    requires
        1 <= o <= pkt.len() <= MAX_UDP_PAYLOAD,
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        *old(f) < u64::MAX,
        dcid@.len() <= MAX_CID_LEN,
        scid@.len() <= MAX_CID_LEN,
        // Shorter than a packet number and its sample, it is dropped unopened (RFC 9001 §5.4.2).
        pkt.len() >= 21 ==> old(b).n() >= c_open_pkt(pkt.len() as nat),
    ensures
        pkt@.len() < 21 ==> final(b).asked() == old(b).asked(),
        sized() ==> final(b).asked() <= old(b).asked() + m_open_pkt(pkt@.len()),
        opt_kp_wf(*final(kp)),
        (unprotect_view(r), opt_kp_view(*final(kp)), *final(f) as nat) == rfc_unprotect_at_kp(
            pkt@,
            kind,
            dcid@,
            scid@,
            token@,
            o as nat,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        !(kind is OneRtt) ==> *final(kp) == *old(kp),
        *final(f) <= *old(f) + 1,
        r matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).0,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).1,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).2,
            at_kp_err_in(pkt@, kind, o as nat, keys.deep_view(), opt_kp_view(*old(kp)), largest@).3,
        ),
        r matches Ok((_, n)) ==> n == pkt.len(),
        r matches Ok((Some(p), _)) ==> plain_wf(p@) && pkt.len() >= 21 && (p.kind == kind),
        r matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h@) && pkt.len() >= 21,
        old(b).n() - final(b).n() <= c_open_byte() * pkt.len() + (if kind is OneRtt { 1nat } else { 0nat }),
        old(b).n() - final(b).n() <= c_open_pkt(pkt.len() as nat),
{
    hide(rfc_open);
    hide(rfc_open_1rtt);
    proof {
        lemma_at_kp_err(pkt@, kind, dcid@, scid@, token@, o as nat, keys.deep_view(), opt_kp_view(*kp), *f as nat, largest@, nn@, now, pto);
    }
    let si = sidx(kind);
    assert(keys.deep_view()[si as int] == keys@[si as int].deep_view());
    let end = pkt.len();
    let k = match &keys[si] {
        None => return Ok((None, end)),
        Some(pair) => &pair.rx,
    };
    let exhausted = match largest[si] {
        Some(l) => l >= PN_MAX,
        None => false,
    };
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.4.2
    //# An endpoint MUST discard packets that are not long enough to contain
    //# a complete sample.
    if end < o + 20 || exhausted {
        return Ok((None, end));
    }
    assert(c_open_pkt(end as nat) <= c_open_byte() * end) by (nonlinear_arith)
        requires
            end >= 21,
            c_open_byte() == 0x3_C000,
            c_open_pkt(end as nat) == 1422 * end + 276420,
    ;
    if let PacketKind::OneRtt = kind {
        if let Some(x) = kp {
            return open_1rtt_kp(pkt, dcid, scid, token, o, x, largest[si], nn, now, pto, Tracked(b));
        }
    }
    let (opened, Ghost(w), Ghost(wp)) = open_one(pkt, kind, o, k, largest[si], Tracked(b));
    // `c_open_pkt`: the CT root's work and the payload's parse
    tick(Tracked(b), 1421 * (end as u64) + 240100);
    assert(w + wp <= 1421 * end + 240100);
    assert(1421 * end + 240100 <= c_open_byte() * end) by (nonlinear_arith)
        requires
            end >= 1,
            c_open_byte() == 0x3_C000,
    ;
    proof {
        lemma_open_wf(pkt@, kind, o as nat, k@, largest@[si as int]);
    }
    match opened {
        //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
        //# In addition to counting packets sent, endpoints MUST count the
        //# number of received packets that fail authentication during the
        //# lifetime of a connection.
        None => {
            *f = *f + 1;
            Ok((None, end))
        },
        Some((pn, Err(c))) => {
            let frames = Vec::new();
            assert(frames_view(frames@) =~= Seq::<SpecFrame>::empty());
            Err((c, PlainPacket { kind, dcid, scid, token, pn, frames }))
        },
        Some((pn, Ok(frames))) => Ok((Some(PlainPacket { kind, dcid, scid, token, pn, frames }), end)),
    }
}

/// `rfc_unprotect_kp`: `unprotect` with the key phase.
#[verifier::spinoff_prover]
fn unprotect_kp(
    b: &[u8],
    keys: &[Option<&KeyPair>; 3],
    largest: &[Option<u64>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (rl: (Result<(Option<PlainPacket>, usize), (u64, PlainPacket)>, usize))
    requires
        b.len() <= MAX_UDP_PAYLOAD,
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        *old(f) < u64::MAX,
        old(bud).n() >= x_open_work(b.len() as nat),
    ensures
        // How far the packet goes, one in error too.
        rl.1 == front_len(b@),
        rl.1 as nat == walk_step(b@, unprotect_view(rl.0)).1,
        sized() ==> final(bud).asked() <= old(bud).asked() + 240 * rl.1,
        opt_kp_wf(*final(kp)),
        (unprotect_view(rl.0), opt_kp_view(*final(kp)), *final(f) as nat) == rfc_unprotect_kp(
            b@,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        *final(f) <= *old(f) + 1,
        b.len() > 0 ==> 0 < rl.1 <= b.len(),
        rl.1 < b.len() ==> *final(kp) == *old(kp),
        rl.0 matches Ok((Some(p), n)) ==> plain_wf(p@) && (p.kind is OneRtt ==> n == b.len()) && n >= 21,
        rl.0 matches Err((c, h)) ==> c <= VARINT_MAX && plain_wf(h@) && rl.1 >= 21,
        old(bud).n() - final(bud).n() <= c_open_byte() * b.len() + 1,
        rl.0 matches Err(e) ==> allowed_open_1rtt_err(
            e.0,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).0,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).1,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).2,
            unprotect_kp_err_in(b@, keys.deep_view(), opt_kp_view(*old(kp)), largest@).3,
        ),
        rl.1 < b.len() ==> old(bud).n() - final(bud).n() <= c_open_byte() * rl.1,
{
    hide(rfc_unprotect_at_kp);
    hide(rfc_header);
    hide(at_kp_err_in);
    hide(unprotect_kp_err_in);
    proof {
        lemma_unprotect_kp_err(b@, keys.deep_view(), opt_kp_view(*kp), *f as nat, largest@, nn@, now, pto);
    }
    proof {
        lemma_header_bounds(b@);
    }
    let (h, Ghost(wh)) = parse_header(b, LOCAL_CID_LEN);
    proof {
        bud.ask(header_used(b@, h));
    }
    // `c_header`: on the packet a long header ends, else on all of `b`
    if b.len() > 0 {
        let n = match &h {
            Some(Header::Long { packet_end, .. }) => *packet_end,
            _ => b.len(),
        };
        tick(Tracked(bud), n as u64 + 24);
        assert(wh <= n + 24);
    }
    match h {
        Some(Header::Long { ty, dcid, scid, token, pn_offset, packet_end }) => {
            let kind = match ty {
                // 0-RTT is always rejected (RFC 9001 §4.6.2): dropped unprocessed.
                LongType::ZeroRtt => return (Ok((None, packet_end)), packet_end),
                LongType::Initial => PacketKind::Initial,
                LongType::Handshake => PacketKind::Handshake,
            };
            let pkt = slice_subrange(b, 0, packet_end);
            assert(pkt@ =~= b@.take(packet_end as int));
            (unprotect_at_kp(pkt, kind, dcid, scid, token, pn_offset, keys, largest, kp, f, nn, now, pto, Tracked(bud)), packet_end)
        },
        Some(Header::Short { dcid, pn_offset }) => (unprotect_at_kp(
            b,
            PacketKind::OneRtt,
            dcid,
            Vec::new(),
            Vec::new(),
            pn_offset,
            keys,
            largest,
            kp,
            f,
            nn,
            now,
            pto,
            Tracked(bud),
        ), b.len()),
        _ => (Ok((None, b.len())), b.len()),
    }
}

/// The last 16 bytes of `d` when its first packet did not decrypt (`open_datagram_w`'s).
fn reset_tail_of(d: &[u8], first_dropped: bool) -> (t: Option<[u8; 16]>)
    ensures
        t matches Some(x) ==> x@ == d@.subrange(d.len() - RESET_TOKEN_LEN, d.len() as int),
        t is Some <==> first_dropped && d.len() >= MIN_SHORT_PACKET,
{
    if !first_dropped || d.len() < MIN_SHORT_PACKET {
        return None;
    }
    let s = d.len() - 16;
    let mut t = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            s + 16 == d.len(),
            forall|j: int| 0 <= j < i ==> t@[j] == d@[s + j],
        decreases 16 - i,
    {
        t[i] = d[s + i];
        i += 1;
    }
    assert(t@ =~= d@.subrange(s as int, d.len() as int));
    Some(t)
}

/// What a walk over a datagram is given (`rfc_open_datagram_kp`'s arguments).
#[verifier::ext_equal]
pub ghost struct KpWalk {
    pub d: Seq<u8>,
    pub keys: Seq<Option<SpecKeyPair>>,
    pub kp: Option<SpecKeyPhase>,
    pub f: nat,
    pub largest: Seq<Option<u64>>,
    pub nn: SpecKeyPair,
    pub now: u64,
    pub pto: u64,
}

impl KpWalk {
    spec fn result(self) -> (SpecRx, Option<SpecKeyPhase>, nat) {
        rfc_open_datagram_kp(self.d, self.keys, self.kp, self.f, self.largest, self.nn, self.now, self.pto)
    }

    spec fn from(self, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> (Seq<SpecPlain>, Option<(u64, SpecPlain)>, Option<SpecKeyPhase>, nat, nat) {
        open_from_kp(self.d, off, self.keys, kp, f, self.largest, self.nn, self.now, self.pto)
    }

    /// The packet at `off`.
    spec fn one(self, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> (Result<(Option<SpecPlain>, nat), (u64, SpecPlain)>, Option<SpecKeyPhase>, nat) {
        rfc_unprotect_kp(self.d.skip(off as int), self.keys, kp, f, self.largest, self.nn, self.now, self.pto)
    }

    /// The reset candidate, `dropped` saying whether the first packet did not decrypt.
    spec fn tail(self, dropped: bool) -> Option<Seq<u8>> {
        if dropped && self.d.len() >= MIN_SHORT_PACKET {
            Some(self.d.subrange(self.d.len() - RESET_TOKEN_LEN, self.d.len() as int))
        } else {
            None
        }
    }

    /// The walk is at `off` with the packets `ps`, the key phase `kp` and the count `f`: what is left of it is the walk from there, or nothing if `e` ended it.
    #[verifier::opaque]
    spec fn at(self, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, off: nat, kp: Option<SpecKeyPhase>, f: nat, dropped: bool) -> bool {
        let r = self.from(off, kp, f);
        &&& self.d.len() <= MAX_UDP_PAYLOAD
        &&& self.from(0, self.kp, self.f) == if e is Some {
            (ps, e, kp, f, off)
        } else {
            (ps + r.0, r.1, r.2, r.3, r.4)
        }
        &&& e is Some ==> off > 0
        &&& off == 0 ==> !dropped && kp == self.kp && f == self.f
        &&& off > 0 ==> !rx_over(self.kp, self.f) && dropped == (self.one(0, self.kp, self.f).0 matches Ok((None, _)))
    }

    proof fn lemma_start(self)
        requires
            self.d.len() <= MAX_UDP_PAYLOAD,
        ensures
            self.at(Seq::empty(), None, 0, self.kp, self.f, false),
    {
        hide(open_from_kp);
        reveal(KpWalk::at);
        let r = self.from(0, self.kp, self.f);
        assert(Seq::<SpecPlain>::empty() + r.0 =~= r.0);
    }

    #[verifier::spinoff_prover]
    proof fn lemma_step(self, ps: Seq<SpecPlain>, off: nat, kp: Option<SpecKeyPhase>, f: nat, dropped: bool)
        requires
            self.at(ps, None, off, kp, f, dropped),
            off < self.d.len(),
            !rx_over(kp, f),
        ensures
            ({
                let u = self.one(off, kp, f);
                let (p, n, x) = walk_own(self.d, walk_step(self.d.skip(off as int), u.0));
                0 < n <= self.d.len() - off ==> self.at(
                    match p {
                        Some(q) => ps.push(q),
                        None => ps,
                    },
                    x,
                    off + n,
                    u.1,
                    u.2,
                    if off == 0 {
                        u.0 matches Ok((None, _))
                    } else {
                        dropped
                    },
                )
            }),
    {
        hide(rfc_unprotect_kp);
        reveal(KpWalk::at);
        let u = self.one(off, kp, f);
        assert(self.d.skip(0) =~= self.d);
        assert(ps + Seq::<SpecPlain>::empty() =~= ps);
        if let (Some(q), n, _) = walk_own(self.d, walk_step(self.d.skip(off as int), u.0)) {
            let r = self.from(off + n, u.1, u.2);
            assert(ps + (seq![q] + r.0) =~= ps.push(q) + r.0);
        }
    }

    proof fn lemma_end(self, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, off: nat, kp: Option<SpecKeyPhase>, f: nat, dropped: bool)
        requires
            self.at(ps, e, off, kp, f, dropped),
            off >= self.d.len() || rx_over(kp, f) || e is Some,
        ensures
            self.result() == (SpecRx { packets: ps, error: e, reset_tail: self.tail(dropped), end: if e is Some { off } else { self.d.len() } }, kp, f),
    {
        hide(rfc_unprotect_kp);
        reveal(KpWalk::at);
        assert(self.d.skip(0) =~= self.d);
        assert(ps + Seq::<SpecPlain>::empty() =~= ps);
    }
}

/// `lemma_unprotect_id` with the key phase.
proof fn lemma_unprotect_kp_id(b: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, largest: Seq<Option<u64>>, nn: SpecKeyPair, now: u64, pto: u64)
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Ok((Some(p), _)) ==> first_id(b, p.dcid),
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).0 matches Err((_, h)) ==> first_id(b, h.dcid),
{
    hide(rfc_open_1rtt);
    hide(rfc_open);
    reveal(first_id);
}

/// `open_datagram_b` with the key phase (`rfc_open_datagram_kp`): the walk stops before any packet once the failures
/// across all keys pass the integrity limit (RFC 9001 §6.6); a datagram's opening costs `x_open_datagram` as today's
/// (the 1-RTT packet ends the datagram, so `open_1rtt`'s allowance is the rest's bytes).
#[verifier::spinoff_prover]
pub fn open_datagram_kp_b(
    d: &[u8],
    keys: &[Option<&KeyPair>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    largest: &[Option<u64>; 3],
    nn: &KeyPair,
    now: u64,
    pto: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Rx)
    requires
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        old(bud).n() >= x_open_work(d@.len()),
    ensures
        sized() ==> final(bud).asked() <= old(bud).asked() + m_open(d@.len()),
        // What is left is for the further passes over the datagram (`open_next_b`).
        sized() && d@.len() <= MAX_UDP_PAYLOAD ==> final(bud).asked() <= old(bud).asked() + 112 * (d@.len() / 21 + 1) + 240 * r.end,
        opt_kp_wf(*final(kp)),
        r.end < d.len() ==> *final(kp) == *old(kp),
        (r@, opt_kp_view(*final(kp)), *final(f) as nat) == rfc_open_datagram_kp(
            d@,
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            largest@,
            nn@,
            now,
            pto,
        ),
        forall|i: int| 0 <= i < r.packets.len() ==> plain_wf(#[trigger] r.packets@[i]@),
        r.error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        forall|i: int|
            0 <= i < r.packets.len() && (#[trigger] r.packets@[i]).kind is OneRtt ==> i == r.packets.len() - 1,
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
        old(bud).n() - final(bud).n() <= x_open_work(d@.len()),
        // The walk costs by what it went over, so a pass behind it has the rest.
        old(bud).n() - final(bud).n() <= c_open_byte() * r.end + 1,
{
    hide(rfc_unprotect_kp);
    let ghost kd = keys.deep_view();
    let ghost lv = largest@;
    let ghost kv0 = opt_kp_view(*kp);
    let ghost f0 = *f as nat;
    let ghost n0 = bud.n();
    let ghost w = KpWalk { d: d@, keys: kd, kp: kv0, f: f0, largest: lv, nn: nn@, now, pto };
    if d.len() > MAX_UDP_PAYLOAD {
        let r = Rx { packets: Vec::new(), error: None, reset_tail: None, end: d.len() };
        assert(r@.packets =~= Seq::<SpecPlain>::empty());
        return r;
    }
    let kpf = kp_failed(kp);
    let ghost k0 = *kp;
    let mut packets: CapVec<PlainPacket> = CapVec::new(d.len() / 21 + 1);
    proof {
        bud.ask((d.len() / 21 + 1) as nat * byteq::capvec::slot_bytes::<PlainPacket>());
        lemma_packet_slots((d.len() / 21 + 1) as nat);
    }
    let mut first_dropped = false;
    let mut error: Option<(u64, PlainPacket)> = None;
    let mut off: usize = 0;
    proof {
        w.lemma_start();
        assert(plains_view(packets@) =~= Seq::<SpecPlain>::empty());
    }
    while off < d.len() && error.is_none() && !over(*f, kpf)
        invariant
            sized() ==> bud.asked() <= old(bud).asked() + 112 * (d.len() / 21 + 1) + 240 * off,
            off <= d.len() <= MAX_UDP_PAYLOAD,
            packets.wf(),
            packets.cap() == d.len() / 21 + 1,
            21 * packets@.len() <= off,
            kd == keys.deep_view(),
            lv == largest@,
            opt_kp_wf(*kp),
            kv0 matches Some(k) ==> hp_same(k.next, nn@),
            off < d.len() ==> *kp == k0,
            k0 == *old(kp),
            kv0 == opt_kp_view(k0),
            kpf as nat == match kv0 {
                Some(k) => sat_u64(k.failed) as nat,
                None => 0nat,
            },
            w == (KpWalk { d: d@, keys: kd, kp: kv0, f: f0, largest: lv, nn: nn@, now, pto }),
            off == 0 ==> !first_dropped,
            0 < off < d.len() ==> goes_on(d@),
            w.at(plains_view(packets@), error_view(error), off as nat, opt_kp_view(*kp), *f as nat, first_dropped),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            forall|i: int|
                0 <= i < packets@.len() && (#[trigger] packets@[i]).kind is OneRtt ==> i == packets@.len() - 1
                    && off == d.len(),
            n0 >= x_open_work(d@.len()),
            n0 == old(bud).n(),
            f0 == *old(f) as nat,
            off < d.len() ==> n0 - bud.n() <= c_open_byte() * off,
            n0 - bud.n() <= c_open_byte() * off + 1,
        decreases d.len() - off,
    {
        proof {
            lemma_rx_over_sat(kv0, *f as nat, kpf);
            w.lemma_step(plains_view(packets@), off as nat, opt_kp_view(*kp), *f as nat, first_dropped);
        }
        let rest = slice_subrange(d, off, d.len());
        assert(rest@ =~= d@.skip(off as int));
        let ghost acc = plains_view(packets@);
        let ghost prev = packets@;
        let ghost kpe = *kp;
        let ghost fe = *f as nat;
        let ghost nb = bud.n();
        proof {
            assert(n0 - bud.n() <= c_open_byte() * off);
            assert(bud.n() >= x_open_work(rest@.len())) by (nonlinear_arith)
                requires
                    n0 >= c_open_byte() * d@.len() + 1,
                    n0 - bud.n() <= c_open_byte() * off,
                    rest@.len() == d@.len() - off,
                    x_open_work(rest@.len()) == c_open_byte() * rest@.len() + 1;
        }
        let (res, len) = unprotect_kp(rest, keys, largest, kp, f, nn, now, pto, Tracked(bud));
        proof {
            assert(off == 0 ==> rest@ =~= d@);
            lemma_goes_on(rest@);
            lemma_unprotect_kp_id(rest@, kd, opt_kp_view(kpe), fe, lv, nn@, now, pto);
        }
        if off == 0 && matches!(res, Ok((None, _))) {
            first_dropped = true;
        }
        error = keep_own(d, off, Ghost(rest@), res, &mut packets);
        assert(len < rest@.len() ==> *kp == kpe);
        assert(off + len < d.len() ==> *kp == k0);
        off = off + len;
    }
    let reset_tail = reset_tail_of(d, first_dropped);
    let packets = packets.into_vec();
    let end = if error.is_some() { off } else { d.len() };
    let r = Rx { packets, error, reset_tail, end };
    proof {
        lemma_rx_over_sat(kv0, *f as nat, kpf);
        w.lemma_end(plains_view(r.packets@), error_view(error), off as nat, opt_kp_view(*kp), *f as nat, first_dropped);
        assert(r@ == w.result().0);
    }
    r
}

/// What the passes over a datagram read (`api_spec::passes::PassCx`).
pub struct RxArgs<'a> {
    pub d: &'a [u8],
    pub path: PathId,
    pub keys: [Option<&'a KeyPair>; 3],
    pub largest: [Option<u64>; 3],
    pub nn: &'a KeyPair,
    pub now: u64,
    pub pto: u64,
    pub rand: &'a [u8; RAND_LEN],
}

impl<'a> RxArgs<'a> {
    pub open spec fn cx(&self) -> PassCx {
        PassCx {
            d: self.d@,
            path: self.path,
            keys: self.keys.deep_view(),
            largest: self.largest@,
            nn: self.nn@,
            now: self.now,
            pto: self.pto,
            rand: self.rand@,
        }
    }
}

/// `rx_over`: the integrity limit is passed (RFC 9001 §6.6).
pub(crate) fn past_limit(kp: &Option<KeyPhase>, f: u64) -> (r: bool)
    requires
        opt_kp_wf(*kp),
    ensures
        r == rx_over(opt_kp_view(*kp), f as nat),
{
    let kpf = kp_failed(kp);
    proof {
        lemma_rx_over_sat(opt_kp_view(*kp), f as nat, kpf);
    }
    over(f, kpf)
}

/// The packet at `off` of the datagram, for a further pass (`open_next_kp`): it, or its error, and where the next begins.
#[verifier::spinoff_prover]
pub fn open_next_b(w: &RxArgs, off: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<PlainPacket>, Option<(u64, PlainPacket)>, usize))
    requires
        packet_at(w.d@, off as nat),
        w.d@.len() <= MAX_UDP_PAYLOAD,
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@),
        !rx_over(opt_kp_view(*old(kp)), *old(f) as nat),
        old(bud).n() >= x_open_work((w.d@.len() - off) as nat),
    ensures
        opt_kp_wf(*final(kp)),
        off < r.2 <= w.d@.len(),
        r.2 < w.d@.len() ==> *final(kp) == *old(kp),
        (plains_view(r.0@), error_view(r.1), opt_kp_view(*final(kp)), *final(f) as nat, r.2 as nat) == open_next_kp(w.cx(), off as nat, opt_kp_view(*old(kp)), *old(f) as nat),
        forall|i: int| 0 <= i < r.0@.len() ==> plain_wf(#[trigger] r.0@[i]@),
        r.1 matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        r.0@.len() > 0 || r.1 is Some ==> r.2 - off >= 21,
        sized() ==> final(bud).asked() <= old(bud).asked() + 240 * (r.2 - off) + if r.0@.len() > 0 { 112nat } else { 0nat },
        old(bud).n() - final(bud).n() <= c_open_byte() * (r.2 - off) + 1,
{
    hide(rfc_unprotect_kp);
    let ghost (kv, f0) = (opt_kp_view(*kp), *f as nat);
    let rest = slice_subrange(w.d, off, w.d.len());
    proof {
        assert(rest@ =~= w.d@.skip(off as int));
        lemma_past_first(w.d@, off as nat);
        lemma_packet_slots(1);
    }
    let (res, len) = unprotect_kp(rest, &w.keys, &w.largest, kp, f, w.nn, w.now, w.pto, Tracked(bud));
    proof {
        assert(off == 0 ==> rest@ =~= w.d@);
        lemma_unprotect_kp_id(rest@, w.keys.deep_view(), kv, f0, w.largest@, w.nn@, w.now, w.pto);
    }
    let end = off + len;
    match res {
        Err(e) => {
            let none: Vec<PlainPacket> = Vec::new();
            assert(plains_view(none@) =~= Seq::<SpecPlain>::empty());
            if to_first(w.d, off, e.1.dcid.as_slice()) {
                return (none, Some(e), end);
            }
            (none, None, end)
        },
        Ok((Some(q), _)) => {
            if to_first(w.d, off, q.dcid.as_slice()) {
                let mut packets: CapVec<PlainPacket> = CapVec::new(1);
                proof {
                    bud.ask(byteq::capvec::slot_bytes::<PlainPacket>());
                }
                packets.push(q);
                let packets = packets.into_vec();
                assert(plains_view(packets@) =~= seq![q@]);
                return (packets, None, end);
            }
            let none: Vec<PlainPacket> = Vec::new();
            assert(plains_view(none@) =~= Seq::<SpecPlain>::empty());
            (none, None, end)
        },
        Ok((None, _)) => {
            let none: Vec<PlainPacket> = Vec::new();
            assert(plains_view(none@) =~= Seq::<SpecPlain>::empty());
            (none, None, end)
        },
    }
}

/// Behind the first packet of a datagram there is one only if that one has a Length field.
proof fn lemma_past_first(d: Seq<u8>, off: nat)
    requires
        packet_at(d, off),
    ensures
        off > 0 ==> goes_on(d),
{
    if off > 0 {
        assert(nth_off(d, 0) == 0);
        lemma_next_at(d, 0, off);
        assert(d.skip(0) =~= d);
        reveal(goes_on);
    }
}

/// `over`'s reading of `rx_over`: the saturated count decides the comparison.
proof fn lemma_rx_over_sat(kv: Option<SpecKeyPhase>, f: nat, kpf: u64)
    requires
        kpf as nat == match kv {
            Some(k) => sat_u64(k.failed) as nat,
            None => 0nat,
        },
    ensures
        (f + kpf as nat > integ_limit()) == rx_over(kv, f),
{
}

// ---- transmit: the seal ---------------------------------------------------------------------------------------------

/// `count_1rtt` of the datagram's packets, a unit per packet.
fn count_1rtt_b(d: &OutDatagram, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
    requires
        old(bud).n() >= d@.packets.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        r as nat == count_1rtt(d@.packets),
        old(bud).n() - final(bud).n() == d@.packets.len(),
{
    let ghost ps = d@.packets;
    let ghost n0 = bud.n();
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut c: u64 = 0;
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            bud.asked() <= old(bud).asked(),
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            c <= i,
            c as nat == count_1rtt(ps.take(i as int)),
            n0 >= ps.len(),
            bud.n() + i == n0,
        decreases d.packets.len() - i,
    {
        proof {
            lemma_count_1rtt_step(ps, i as int);
        }
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        match p.kind {
            PacketKind::OneRtt => {
                c = c + 1;
            },
            _ => {},
        }
        tick(Tracked(bud), 1);
        i += 1;
    }
    assert(ps.take(ps.len() as int) =~= ps);
    c
}

/// The seal loop's budget at packet `i` (`spent` so far, `li` the bytes before it, `o` its own): its share is left, and
/// adding it keeps the invariant's form.
proof fn lemma_kept_kp_budget(n0: int, spent: int, lp: int, li: int, o: int, np: int, i: int)
    requires
        n0 >= c_protect_byte() * lp + (c_protect_pkt() - 2) * np,
        spent <= c_protect_byte() * li + (c_protect_pkt() - 2) * i,
        li + o <= lp,
        i + 1 <= np,
        0 <= o,
    ensures
        n0 - spent >= c_protect_byte() * o + c_protect_pkt() - 2,
        c_protect_byte() * li + (c_protect_pkt() - 2) * i + c_protect_byte() * o + c_protect_pkt() - 2
            == c_protect_byte() * (li + o) + (c_protect_pkt() - 2) * (i + 1),
{
    let b = c_protect_byte();
    let c = c_protect_pkt() - 2;
    assert(b * lp >= b * li + b * o && c * np >= c * i + c && b * li + b * o == b * (li + o) && c * i + c == c * (i
        + 1)) by (nonlinear_arith)
        requires
            b == 0x4_0000,
            c == 0x3_FFFD,
            li + o <= lp,
            i + 1 <= np,
    ;
}

/// A long-header (or unkeyed) packet's cost within its share: `protect_c`'s `c_protect_pkt()` per byte, or one unit.
proof fn lemma_pkt_cost(o: int)
    requires
        0 <= o,
    ensures
        c_protect_pkt() * o <= c_protect_byte() * o + c_protect_pkt() - 2,
        1 <= c_protect_byte() * o + c_protect_pkt() - 2,
{
    let b = c_protect_byte();
    let c = c_protect_pkt();
    assert(c * o <= b * o && 0 <= b * o) by (nonlinear_arith)
        requires
            b == 0x4_0000,
            c == 0x3_FFFF,
            0 <= o,
    ;
}

/// A sealed 1-RTT packet's cost (`can_seal` and `seal_1rtt`) within its share of the seal's budget: its header and
/// tag, at least 17 bytes at `c_protect_byte()`, pay for `can_seal` and the scan's and count's 2 units.
proof fn lemma_seal_cost(p: SpecOutPacket)
    requires
        p.kind is OneRtt,
    ensures
        crate::api::cost::x_conn(0) + c_protect_pkt() + c_protect_byte() * plaintext_len(p) + 2 <= c_protect_byte()
            * out_packet_len(p) + c_protect_pkt(),
{
    crate::api::cost::lemma_conn_cost_values();
    let t = plaintext_len(p);
    let o = out_packet_len(p);
    assert(o >= t + 17);
    assert(c_protect_byte() * o >= c_protect_byte() * t + c_protect_byte() * 17) by (nonlinear_arith)
        requires
            o >= t + 17,
            c_protect_byte() == 0x4_0000,
    ;
}

/// `protect_keyed_kp`'s step from the first `i` packets to the first `i + 1`.
#[verifier::spinoff_prover]
proof fn lemma_keyed_kp_step(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        ({
            let r = protect_keyed_kp(ps.take(i), keys, k);
            protect_keyed_kp(ps.take(i + 1), keys, k) == match keys[space_idx(ps[i].kind)] {
                None => r,
                Some(kp) => if ps[i].kind is OneRtt {
                    if r.1.sent + 1 < conf_limit() {
                        (r.0 + rfc_protect_kp(ps[i], r.1.cur.tx, r.1.phase), kp_tx_next(r.1, ps[i]))
                    } else {
                        r
                    }
                } else {
                    (r.0 + rfc_protect(ps[i], kp.tx), r.1)
                },
            }
        }),
{
    hide(rfc_protect_kp);
    hide(rfc_protect);
    hide(kp_tx_next);
    hide(space_idx);
    let q = ps.take(i + 1);
    assert(q.drop_last() =~= ps.take(i));
    assert(q.last() == ps[i]);
}

/// Pass 2 of the seal (`protect_kept_c` with the key phase): each keyed packet protected in order, a 1-RTT one under
/// the current keys and Key Phase bit while one more stays under the confidentiality limit (`KeyPhaseApi::can_seal`).
/// Per packet at most `c_protect_byte()` per byte plus `c_protect_pkt() - 2` (the scan and count take the other 2).
/// One packet of `protect_kept_kp_c` whose space has keys (split from it for the rlimit).
#[verifier::spinoff_prover]
fn protect_kept_one_c(p: &OutPacket, kp: &KeyPair, k: &mut KeyPhase, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        protect_ok(p@),
        out_packet_len(p@) <= MAX_DATAGRAM,
        old(k).wf(),
        old(out).wf(),
        old(out)@.len() + out_packet_len(p@) <= old(out).cap(),
        old(bud).n() >= c_protect_byte() * out_packet_len(p@) + c_protect_pkt() - 2,
    ensures
        final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_seal_pkt(out_packet_len(p@)),
        final(k).wf(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + if p@.kind is OneRtt {
            if old(k).view().sent + 1 < conf_limit() {
                rfc_protect_kp(p@, old(k).view().cur.tx, old(k).view().phase)
            } else {
                Seq::empty()
            }
        } else {
            rfc_protect(p@, kp.tx.deep_view())
        },
        final(k).view() == if p@.kind is OneRtt && old(k).view().sent + 1 < conf_limit() {
            kp_tx_next(old(k).view(), p@)
        } else {
            old(k).view()
        },
        old(bud).n() - final(bud).n() <= c_protect_byte() * out_packet_len(p@) + c_protect_pkt() - 2,
{
    let ghost kv = k.view();
    proof {
        lemma_pkt_cost(out_packet_len(p@) as int);
    }
    match p.kind {
        PacketKind::OneRtt => {
            proof {
                lemma_seal_cost(p@);
            }
            if k.can_seal(Tracked(bud)) {
                k.seal_1rtt(p, out, Tracked(bud));
                proof {
                    lemma_kp_tx_next(kv, k.view(), p@);
                }
            } else {
                assert(out@ =~= old(out)@ + Seq::<u8>::empty());
            }
        },
        _ => {
            protect_c(p, &kp.tx, out, Tracked(bud));
        },
    }
}

/// The output after one more packet (split from `protect_kept_kp_c` for the rlimit).
proof fn lemma_kp_appended(start: Seq<u8>, done: Seq<u8>, add: Seq<u8>, before: Seq<u8>, after: Seq<u8>, all: Seq<u8>)
    requires
        before == start + done,
        after == before + add,
        all == done + add,
    ensures
        after == start + all,
{
    assert(after =~= start + all);
}

#[verifier::spinoff_prover]
fn protect_kept_kp_c(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    k: &mut KeyPhase,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(k).wf(),
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(bud).n() >= c_protect_byte() * out_datagram_len(d@) + (c_protect_pkt() - 2) * d@.packets.len(),
    ensures
        final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_seal(d@.packets.len(), out_datagram_len(d@)),
        final(k).wf(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + protect_keyed_kp(d@.packets, keys.deep_view(), old(k).view()).0,
        final(k).view() == protect_keyed_kp(d@.packets, keys.deep_view(), old(k).view()).1,
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= c_protect_byte() * out_datagram_len(d@) + (c_protect_pkt() - 2)
            * d@.packets.len(),
{
    hide(rfc_protect);
    hide(rfc_protect_kp);
    hide(protect_ok);
    hide(packets_len);
    hide(protect_keyed_kp);
    let ghost kd = keys.deep_view();
    let ghost ps = d@.packets;
    let ghost start = out@;
    let ghost cap = out.cap();
    let ghost n0 = bud.n();
    let ghost k0 = k.view();
    proof {
        crate::api::cost::lemma_conn_cost_values();
    }
    assert(protect_keyed_kp(ps.take(0), kd, k0) == (Seq::<u8>::empty(), k0)) by {
        reveal_with_fuel(protect_keyed_kp, 1);
    }
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    let mut i: usize = 0;
    while i < d.packets.len()
        invariant
            bud.asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_seal(i as nat, packets_len(ps.take(i as int))),
            i <= d.packets.len() == ps.len(),
            ps == d@.packets,
            kd == keys.deep_view(),
            forall|j: int| 0 <= j < ps.len() ==> protect_ok(#[trigger] ps[j]),
            k.wf(),
            k.view() == protect_keyed_kp(ps.take(i as int), kd, k0).1,
            out.wf(),
            out.cap() == cap,
            start.len() + packets_len(ps) <= cap,
            out@ == start + protect_keyed_kp(ps.take(i as int), kd, k0).0,
            packets_len(ps) <= MAX_DATAGRAM,
            crate::api::cost::c_conn_call() == 0x4_0000,
            crate::api::cost::c_conn_byte() == 0x4_0000,
            n0 >= c_protect_byte() * packets_len(ps) + (c_protect_pkt() - 2) * ps.len(),
            n0 - bud.n() <= c_protect_byte() * packets_len(ps.take(i as int)) + (c_protect_pkt() - 2) * i,
        decreases d.packets.len() - i,
    {
        let p = &d.packets[i];
        assert(ps[i as int] == p@);
        let si = sidx(p.kind);
        assert(kd[si as int] == keys@[si as int].deep_view());
        proof {
            lemma_kept_step(ps, kd, i as int);
            lemma_keyed_kp_step(ps, kd, k0, i as int);
            lemma_keyed_kp_le(ps.take(i as int), kd, k0);
        }
        let ghost kv = k.view();
        let ghost before = out@;
        let ghost mut add: Seq<u8> = Seq::empty();
        let ghost s0 = bud.n();
        proof {
            lemma_kept_kp_budget(
                n0 as int,
                n0 - s0,
                packets_len(ps) as int,
                packets_len(ps.take(i as int)) as int,
                out_packet_len(p@) as int,
                ps.len() as int,
                i as int,
            );
            lemma_pkt_cost(out_packet_len(p@) as int);
        }
        match &keys[si] {
            Some(kp) => {
                assert(protect_ok(ps[i as int]));
                protect_kept_one_c(p, kp, k, out, Tracked(bud));
                proof {
                    add = if p@.kind is OneRtt {
                        if kv.sent + 1 < conf_limit() {
                            rfc_protect_kp(p@, kv.cur.tx, kv.phase)
                        } else {
                            Seq::empty()
                        }
                    } else {
                        rfc_protect(p@, kp.tx.deep_view())
                    };
                }
            },
            None => {
                tick(Tracked(bud), 1);
            },
        }
        i += 1;
        proof {
            let r = protect_keyed_kp(ps.take(i - 1), kd, k0);
            lemma_kp_appended(start, r.0, add, before, out@, protect_keyed_kp(ps.take(i as int), kd, k0).0);
        }
    }
    assert(ps.take(ps.len() as int) =~= ps);
    proof {
        lemma_keyed_kp_le(ps, kd, k0);
    }
}

/// The seal under a key phase `k`: today's Decision 4, the whole-datagram test reading the key phase's count.
fn protect_some_kp(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    k: &mut KeyPhase,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        old(k).wf(),
        old(bud).n() >= x_protect_datagram(d@) + c_protect_pkt() * d@.packets.len(),
    ensures
        final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_seal(d@.packets.len(), out_datagram_len(d@)),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram_kp(d@, keys.deep_view(), Some(old(k).view())).0,
        Some(final(k).view()) == rfc_protect_datagram_kp(d@, keys.deep_view(), Some(old(k).view())).1,
        final(k).wf(),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@) + c_protect_pkt() * d@.packets.len(),
{
    let ghost kd = keys.deep_view();
    let (all, elic) = scan_b(d, keys, Tracked(bud));
    let c = count_1rtt_b(d, Tracked(bud));
    let s = k.sent();
    assert(kd[0] == keys@[0].deep_view());
    if elic && keys[0].is_some() && !(all && c < 0x80_0000 && s < 0x80_0000 - c) {
        assert(rfc_protect_datagram_kp(d@, kd, Some(k.view())).0 =~= Seq::<u8>::empty());
        assert(out@ =~= old(out)@ + rfc_protect_datagram_kp(d@, kd, Some(k.view())).0);
        return;
    }
    protect_kept_kp_c(d, keys, k, out, Tracked(bud));
}

/// `protect_datagram_b` with the key phase (`rfc_protect_datagram_kp`): today's seal with none; with one, a keyed
/// 1-RTT packet goes out under the current keys and Key Phase bit and steps it (`kp_tx_next`), only while one more
/// packet stays under the confidentiality limit (RFC 9001 §6.6).
pub fn protect_datagram_kp_b(
    d: &OutDatagram,
    keys: &[Option<KeyPair>; 3],
    kp: &mut Option<KeyPhase>,
    out: &mut CapVec<u8>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        forall|i: int| 0 <= i < d@.packets.len() ==> protect_ok(#[trigger] d@.packets[i]),
        out_datagram_len(d@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + out_datagram_len(d@) <= old(out).cap(),
        opt_kp_wf(*old(kp)),
        old(bud).n() >= x_protect_datagram(d@) + c_protect_pkt() * d@.packets.len(),
    ensures
        final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_seal(d@.packets.len(), out_datagram_len(d@)),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).0,
        opt_kp_view(*final(kp)) == rfc_protect_datagram_kp(d@, keys.deep_view(), opt_kp_view(*old(kp))).1,
        opt_kp_wf(*final(kp)),
        final(out)@.len() <= old(out)@.len() + out_datagram_len(d@),
        old(bud).n() - final(bud).n() <= x_protect_datagram(d@) + c_protect_pkt() * d@.packets.len(),
{
    hide(rfc_protect_datagram_kp);
    if let Some(k) = kp {
        protect_some_kp(d, keys, k, out, Tracked(bud));
    } else {
        protect_datagram_b(d, keys, out, Tracked(bud));
        proof {
            lemma_protect_kp_none(d@, keys.deep_view());
        }
    }
}

} // verus!
