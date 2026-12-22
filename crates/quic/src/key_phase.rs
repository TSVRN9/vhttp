//! Phase 4d: the 1-RTT key-phase state (`KeyPhaseApi`, api/p4d.rs; specs in api_spec/p4d.rs). quictls's
//! `QuicServerG` holds one per connection in place of its 1-RTT key pair (ruling CONN-IF2-R1). Every method is O(1)
//! or O(d) in the one packet it is given: no state grows.
use byteq::list::List;
use vstd::prelude::*;

use crate::aead::{KeyPair, PacketKeys, MAX_UDP_PAYLOAD};
use crate::api::cost::*;
use crate::api::p4d::KeyPhaseApi;
use crate::api_spec::p4d::*;
use crate::codes::KEY_UPDATE_ERROR;
use crate::datagram::{OutPacket, MAX_DATAGRAM};
use crate::frame::{Frame, SpecFrame};
#[allow(unused_imports)]
use crate::ack::*;
#[allow(unused_imports)]
use crate::header::*;
use crate::hp::remove_hp;
use crate::payload::PacketKind;
#[allow(unused_imports)]
use crate::pn::*;
use vstd::slice::slice_subrange;
use crate::protect::*;
use crate::protect_b::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;
#[cfg(verus_keep_ghost)]
use crate::aead::{SpecKeyPair, SpecKeys};

verus! {

/// Frees what an opened packet held, when a key update refuses it.
fn free_opened(r: Result<List<Frame>, u64>, Tracked(b): Tracked<&mut Budget>)
    requires
        r matches Ok(fs) ==> old(b).n() >= fs@.len() + 1,
    ensures
        r matches Ok(fs) ==> old(b).n() - final(b).n() <= fs@.len() + 1,
        r is Err ==> final(b).n() == old(b).n(),
{
    if let Ok(fs) = r {
        fs.free(Tracked(b));
    }
}

pub struct KeyPhase {
    phase: bool,
    cur: KeyPair,
    next: KeyPair,
    prev_rx: Option<PacketKeys>,
    prev_until: u64,
    first_tx: Option<u64>,
    first_rx: Option<u64>,
    sent: u64,
    /// `failed`, saturating at `u64::MAX` (above the integrity limit, so `close_due` reads it exactly).
    failed: u64,
    failed_g: Ghost<nat>,
    unacked_update: Option<u64>,
}

pub open spec fn sat_u64(n: nat) -> u64 {
    if n >= u64::MAX {
        u64::MAX
    } else {
        n as u64
    }
}

/// `pto3_after`.
fn pto3(now: u64, pto: u64) -> (r: u64)
    ensures
        r == pto3_after(now, pto),
{
    sadd(now, sadd(pto, sadd(pto, pto)))
}

fn sadd(a: u64, b: u64) -> (r: u64)
    ensures
        r == crate::recovery::sat_add(a, b),
{
    if a > u64::MAX - b {
        u64::MAX
    } else {
        a + b
    }
}

/// A sendable packet's plaintext is at least one byte (its first frame's type).
proof fn lemma_pt_pos(p: crate::datagram::SpecOutPacket)
    requires
        crate::datagram::out_packet_sized(p),
    ensures
        crate::datagram::plaintext_len(p) >= 1,
{
    reveal_with_fuel(crate::payload::spec_frames_bytes, 1);
    crate::codec_c::lemma_vlen(crate::frame::spec_frame_type(p.frames[0]));
}

/// The unprotected first byte's Key Phase bit and the decoded packet number (`kp_bit`, `kp_pn`).
fn peek(pkt: &[u8], o: usize, hp: &[u8; 16], largest: Option<u64>, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, u64))
    requires
        old(b).n() >= 36290 + pkt@.len(),
        o >= 1,
        o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
        !pn_exhausted(largest),
    ensures
        r.0 == kp_bit(pkt@, o as nat, hp@),
        r.1 == kp_pn(pkt@, o as nat, hp@, largest),
        old(b).n() - final(b).n() <= 36290 + pkt@.len(),
{
    hide(rfc_decode_pn);
    let (u, _) = remove_hp(pkt, o, hp, Tracked(b));
    let ghost uv = u@;
    assert(uv == unmasked(pkt@, o as nat, hp@));
    let b0 = u[0];
    let n = first_byte_pn_len(b0);
    let t = read_pn_masked(slice_subrange(u.as_slice(), o, o + 4), n);
    assert(u@.subrange(o as int, o + 4).take(n as int) =~= uv.subrange(o as int, o + n));
    let pn = decode_pn(largest, t, n);
    (b0 & 4 != 0, pn)
}


/// The ACK scan's steps for one frame (`note_sent`): one for the frame, one per ACK Range.
pub open spec fn scan_one(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Ack(a) => 1 + a.ranges.len(),
        _ => 1,
    }
}

/// The ACK scan's steps over `fs`.
pub open spec fn scan_cost(fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        scan_one(fs[0]) + scan_cost(fs.skip(1))
    }
}

/// Each ACK Range takes at least two bytes (Gap and ACK Range Length, RFC 9000 §19.3.1).
proof fn lemma_pairs_len(s: Seq<(u64, u64)>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 <= wire::varint::VARINT_MAX && s[i].1 <= wire::varint::VARINT_MAX,
    ensures
        wire::varint::spec_pairs_bytes(s).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        crate::codec_c::lemma_vlen(s[0].0);
        assert(forall|i: int| 0 <= i < s.skip(1).len() ==> s.skip(1)[i] == s[i + 1]);
        lemma_pairs_len(s.skip(1));
    }
}

/// A sendable frame takes at least `scan_one` bytes: its type, and for an ACK its ranges.
proof fn lemma_scan_one(f: SpecFrame)
    requires
        crate::frame::frame_wf(f),
    ensures
        scan_one(f) <= crate::frame::spec_frame_bytes(f).len(),
{
    if let SpecFrame::Stream { offset, fin, .. } = f {
        let o: u64 = if offset > 0 { 0x04u64 } else { 0 };
        let e: u64 = if fin { 0x01u64 } else { 0 };
        assert(0x08u64 | o | 0x02u64 | e <= 0x0f) by (bit_vector)
            requires
                o == 0 || o == 4,
                e == 0 || e == 1,
        ;
    }
    crate::codec_c::lemma_vlen(crate::frame::spec_frame_type(f));
    if let SpecFrame::Ack(a) = f {
        lemma_pairs_len(a.ranges);
        crate::codec_c::lemma_vlen(a.ranges.len() as u64);
        assert(crate::frame::spec_frame_body(f) == spec_ack_body(a));
    }
}

/// The ACK scan of sendable frames costs at most their bytes.
proof fn lemma_scan_cost(fs: Seq<SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> crate::frame::frame_wf(#[trigger] fs[i]),
    ensures
        scan_cost(fs) <= crate::payload::spec_frames_bytes(fs).len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_scan_one(fs[0]);
        assert(forall|i: int| 0 <= i < fs.skip(1).len() ==> fs.skip(1)[i] == fs[i + 1]);
        lemma_scan_cost(fs.skip(1));
    }
}

/// Whether the ACK frame `a` (its ranges valid, RFC 9000 §19.3.1) acknowledges `t` (`ack_contains`).
fn ack_has(a: &AckFrame, t: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        rfc_ack_ranges_valid(a@.largest, a@.first_range, a@.ranges),
        old(b).n() >= a@.ranges.len(),
    ensures
        r == ack_contains(a@, t),
        old(b).n() - final(b).n() <= a@.ranges.len(),
{
    let s0 = a.largest - a.first_range;
    if s0 <= t && t <= a.largest {
        assert(ack_range(a@, -1).0 <= t <= ack_range(a@, -1).1);
        return true;
    }
    let n = a.ranges.len();
    let mut s = s0;
    let mut i: usize = 0;
    while i < n
        invariant
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            n == a.ranges@.len(),
            i <= n,
            s0 == a.largest - a.first_range,
            s as int == spec_ack_smallest(s0 as int, a.ranges@.take(i as int)),
            forall|j: int| -1 <= j < i ==> !(#[trigger] ack_range(a@, j).0 <= t <= ack_range(a@, j).1),
            old(b).n() - b.n() == i,
            old(b).n() >= n,
        decreases n - i,
    {
        tick(Tracked(b), 1);
        let ghost ti = a.ranges@.take(i as int + 1);
        proof {
            assert(a.ranges@ =~= ti + a.ranges@.skip(i as int + 1));
            crate::ack::lemma_ranges_prefix(s0 as int, ti, a.ranges@.skip(i as int + 1));
            assert(ti.drop_last() =~= a.ranges@.take(i as int));
            assert(ti.last() == a.ranges@[i as int]);
        }
        let (gap, len) = a.ranges.index(i);
        let hi = s - gap - 2;
        let lo = hi - len;
        assert(ack_range(a@, i as int) == (lo as int, hi as int));
        if lo <= t && t <= hi {
            return true;
        }
        s = lo;
        i += 1;
        assert(a.ranges@.take(i as int) =~= ti);
    }
    false
}

/// Whether any frame of `fs` (sendable, so each ACK's ranges are valid) acknowledges `t` (`acks_through`).
fn acks_through_e(fs: &List<Frame>, t: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        forall|i: int| 0 <= i < fs@.len() ==> crate::frame::frame_wf(#[trigger] fs@[i]@),
        old(b).n() >= scan_cost(crate::payload::frames_view(fs@)),
    ensures
        r == acks_through(crate::payload::frames_view(fs@), t),
        old(b).n() - final(b).n() <= scan_cost(crate::payload::frames_view(fs@)),
{
    let ghost fv = crate::payload::frames_view(fs@);
    assert(fv.skip(0) =~= fv);
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            fv == crate::payload::frames_view(fs@),
            fv.len() == fs@.len(),
            forall|i: int| 0 <= i < fs@.len() ==> crate::frame::frame_wf(#[trigger] fs@[i]@),
            i <= fs@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] fv[j] matches SpecFrame::Ack(a) && ack_contains(a, t)),
            b.n() >= scan_cost(fv.skip(i as int)),
            old(b).n() - b.n() + scan_cost(fv.skip(i as int)) <= scan_cost(fv),
        decreases fs.len() - i,
    {
        assert(fv[i as int] == fs@[i as int]@);
        assert(fv.skip(i as int).skip(1) =~= fv.skip(i as int + 1));
        assert(fv.skip(i as int)[0] == fv[i as int]);
        tick(Tracked(b), 1);
        if let Frame::Ack(a) = &fs[i] {
            assert(crate::frame::frame_wf(fs@[i as int]@));
            if ack_has(a, t, Tracked(b)) {
                assert(fv[i as int] matches SpecFrame::Ack(x) && ack_contains(x, t));
                return true;
            }
        }
        i += 1;
    }
    false
}


/// `rfc_protect_kp(p, k, kp)` appended to `out`, on the budget: `protect_c`'s work at one more packet's constant.
#[verifier::spinoff_prover]
fn seal_into(p: &OutPacket, k: &PacketKeys, kp: bool, out: &mut CapVec<u8>, Tracked(b): Tracked<&mut Budget>)
    requires
        p@.kind is OneRtt,
        protect_ok(p@),
        crate::datagram::out_packet_len(p@) <= MAX_DATAGRAM,
        old(out).wf(),
        old(out)@.len() + crate::datagram::out_packet_len(p@) <= old(out).cap(),
        old(b).n() >= c_protect_pkt() + c_protect_byte() * crate::datagram::plaintext_len(p@),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + rfc_protect_kp(p@, k@, kp),
        // `plaintext_len` left over for `note_sent`'s ACK scan
        old(b).n() - final(b).n() + crate::datagram::plaintext_len(p@) <= c_protect_pkt() + c_protect_byte()
            * crate::datagram::plaintext_len(p@),
{
    let ghost pv = p@;
    let ghost t = crate::datagram::out_packet_len(pv);
    let ghost pt = crate::datagram::plaintext_len(pv);
    proof {
        lemma_protect_g(pv, k@, kp);
        lemma_rfc_protect_g_len(pv, k@, kp);
        lemma_pt_pos(pv);
        assert(t <= pt + 41);
        assert(0x3000 + 1301 * t + 240000 + t + pt <= c_protect_pkt() + c_protect_byte() * pt) by (nonlinear_arith)
            requires
                t <= pt + 41,
                pt >= 1,
                c_protect_pkt() == 0x4_C000,
                c_protect_byte() == 0x600,
        ;
    }
    let (r, _) = protect_bytes_b(p, k, kp, Tracked(b));
    let _ = out.push_slice_b(r.as_slice(), Tracked(b));
}

impl KeyPhase {
    /// `open_1rtt`'s first half: the packet opened with the keys its Key Phase bit and packet number select.
    fn open_sel(&self, pkt: &[u8], o: usize, largest: Option<u64>, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Option<(u64, Result<List<Frame>, u64>)>,
        KeySel,
    ))
        requires
            self.wf(),
            o >= 1,
            o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
            !pn_exhausted(largest),
            old(b).n() >= c_open_pkt(pkt.len() as nat),
        ensures
            r.1 == key_sel(
                self.v(),
                kp_bit(pkt@, o as nat, self.v().cur.rx.hp),
                kp_pn(pkt@, o as nat, self.v().cur.rx.hp, largest),
            ),
            open_view(r.0) == rfc_open(pkt@, PacketKind::OneRtt, o as nat, sel_keys(self.v(), r.1), largest),
            r.0 is Some ==> match (r.0->0).1 {
                Err(c) => crate::protect::allowed_open_err(pkt@, PacketKind::OneRtt, o as nat, sel_keys(self.v(), r.1), largest, c),
                _ => true,
            },
            // the rest frees the frames (`free_opened`)
            old(b).n() - final(b).n() + crate::protect::opened_frames(r.0) + 1 <= c_open_pkt(pkt.len() as nat),
    {
        hide(rfc_open);
        hide(kp_bit);
        hide(kp_pn);
        let (bit, pn0) = peek(pkt, o, &self.cur.rx.hp, largest, Tracked(b));
        let (sel, mut k) = self.select(bit, pn0);
        let res = open_one(pkt, PacketKind::OneRtt, o, &k, largest, Tracked(b));
        k.wipe();
        assert(k@ == keys_zero());
        (res, sel)
    }

    /// The receive keys `key_sel` names for (`bit`, `pn`).
    fn select(&self, bit: bool, pn: u64) -> (r: (KeySel, PacketKeys))
        requires
            self.wf(),
        ensures
            r.0 == key_sel(self.v(), bit, pn),
            r.1@ == sel_keys(self.v(), r.0),
    {
        let hp = self.cur.rx.hp;
        if bit == self.phase {
            (KeySel::Cur, self.cur.rx)
        } else {
            let older = match self.first_rx {
                Some(f) => pn < f,
                None => true,
            };
            match self.prev_rx {
                Some(k) => if older {
                    (KeySel::Prev, PacketKeys { key: k.key, iv: k.iv, hp })
                } else {
                    (KeySel::Next, PacketKeys { key: self.next.rx.key, iv: self.next.rx.iv, hp })
                },
                None => (KeySel::Next, PacketKeys { key: self.next.rx.key, iv: self.next.rx.iv, hp }),
            }
        }
    }

    /// The send step's state (`kp_tx_step`).
    fn note_sent(&mut self, p: &OutPacket, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).v().sent + 1 < conf_limit(),
            protect_ok(p@),
            old(b).n() >= crate::datagram::plaintext_len(p@),
        ensures
            final(self).wf(),
            kp_tx_step(old(self).v(), final(self).v(), p@),
            old(b).n() - final(b).n() <= crate::datagram::plaintext_len(p@),
    {
        assert forall|i: int| 0 <= i < p.frames@.len() implies crate::frame::frame_wf(#[trigger] p.frames@[i]@) by {
            assert(p@.frames[i] == p.frames@[i]@);
        }
        proof {
            assert(crate::payload::frames_view(p.frames@) =~= p@.frames);
            lemma_scan_cost(p@.frames);
        }
        self.sent = self.sent + 1;
        if self.first_tx.is_none() {
            self.first_tx = Some(p.pn);
        }
        if let Some(t) = self.unacked_update {
            if acks_through_e(&p.frames, t, Tracked(b)) {
                self.unacked_update = None;
            }
        }
    }

    /// The rotation (`rotated`).
    fn rotate(&mut self, nn: &KeyPair, now: u64, pto: u64)
        requires
            old(self).wf(),
            hp_same(old(self).v().next, nn@),
        ensures
            final(self).wf(),
            final(self).v() == rotated(old(self).v(), nn@, now, pto),
    {
        self.prev_rx = Some(self.cur.rx);
        self.cur = self.next;
        self.next = *nn;
        self.phase = !self.phase;
        self.prev_until = pto3(now, pto);
        self.first_tx = None;
        self.first_rx = None;
        self.sent = 0;
        self.unacked_update = None;
    }

    /// The receive step after an open (`kp_rx_step`'s `Some` case).
    fn on_opened(&mut self, pn: u64, sel: &KeySel, nn: &KeyPair, now: u64, pto: u64)
        requires
            old(self).wf(),
            hp_same(old(self).v().next, nn@),
        ensures
            final(self).wf(),
            kp_rx_step(old(self).v(), final(self).v(), Some((pn, Err(0), *sel)), nn@, now, pto),
    {
        match sel {
            KeySel::Cur => {
                if self.first_rx.is_none() {
                    self.prev_until = pto3(now, pto);
                }
                self.first_rx = Some(
                    match self.first_rx {
                        Some(f) => if pn < f {
                            pn
                        } else {
                            f
                        },
                        None => pn,
                    },
                );
            },
            KeySel::Prev => {},
            KeySel::Next => {
                if self.unacked_update.is_none() {
                    self.rotate(nn, now, pto);
                    self.first_rx = Some(pn);
                    self.unacked_update = Some(pn);
                }
            },
        }
    }

    fn count_failure(&mut self, n: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).v() == (SpecKeyPhase { failed: old(self).v().failed + n as nat, ..old(self).v() }),
    {
        self.failed = sadd(self.failed, n);
        self.failed_g = Ghost(self.failed_g@ + n as nat);
    }

    fn may(&self, confirmed: bool, acked: Option<u64>, now: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == may_initiate(self.v(), confirmed, acked, now),
    {
        let ok = match (self.first_tx, acked) {
            (Some(f), Some(a)) => a >= f,
            _ => false,
        };
        confirmed && ok && (self.prev_rx.is_none() || (self.first_rx.is_some() && (now >= self.prev_until || self.sent
            >= 0x7F_FC00)))
    }
}

impl KeyPhase {
    pub closed spec fn v(&self) -> SpecKeyPhase {
        SpecKeyPhase {
            phase: self.phase,
            cur: self.cur@,
            next: self.next@,
            prev_rx: match self.prev_rx {
                Some(k) => Some(k@),
                None => None,
            },
            prev_until: self.prev_until,
            first_tx: self.first_tx,
            first_rx: self.first_rx,
            sent: self.sent as nat,
            failed: self.failed_g@,
            unacked_update: self.unacked_update,
        }
    }
}

/// A direction's keys, zeroed (`PacketKeys::wipe`).
pub open spec fn keys_zero() -> SpecKeys {
    SpecKeys { key: zeroed(16), iv: zeroed(12), hp: zeroed(16) }
}

/// A retired phase's receive keys, zeroed before the slot empties (tr-43).
fn retire(k: &mut Option<PacketKeys>)
    ensures
        *final(k) is None,
    opens_invariants none
    no_unwind
{
    if let Some(p) = k {
        p.wipe();
        assert(p@ == keys_zero());
    }
    *k = None;
}

impl KeyPhase {
    /// Every key the phase holds, zeroed.
    fn wipe(&mut self)
        ensures
            final(self).v().cur == (SpecKeyPair { rx: keys_zero(), tx: keys_zero() }),
            final(self).v().next == (SpecKeyPair { rx: keys_zero(), tx: keys_zero() }),
            final(self).v().prev_rx is None,
        opens_invariants none
        no_unwind
    {
        self.cur.wipe();
        self.next.wipe();
        retire(&mut self.prev_rx);
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Servers and
//# clients MUST forget the secret values and keys established in failed
//# connections, with the exception of the PSKs associated with session
//# tickets, which SHOULD be discarded if possible.
/// A key phase that goes (its connection closed or gone) is zeroed first (tr-43).
impl Drop for KeyPhase {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        self.wipe();
    }
}

impl KeyPhaseApi for KeyPhase {
    closed spec fn view(&self) -> SpecKeyPhase {
        self.v()
    }

    closed spec fn wf(&self) -> bool {
        &&& kp_inv(self.v())
        &&& self.failed == sat_u64(self.failed_g@)
    }

    proof fn lemma_wf(&self) {
    }

    fn new(cur: KeyPair, next: KeyPair) -> (r: Self) {
        KeyPhase {
            phase: false,
            cur,
            next,
            prev_rx: None,
            prev_until: 0,
            first_tx: None,
            first_rx: None,
            sent: 0,
            failed: 0,
            failed_g: Ghost(0),
            unacked_update: None,
        }
    }

    fn open_1rtt(
        &mut self,
        pkt: &[u8],
        o: usize,
        largest: Option<u64>,
        nn: &KeyPair,
        now: u64,
        pto: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<Option<(u64, List<Frame>)>, (u64, u64)>, KeySel)) {
        hide(rfc_open);
        hide(kp_bit);
        hide(kp_pn);
        let ghost v = self.v();
        let (res, sel) = self.open_sel(pkt, o, largest, Tracked(b));
        let ghost s = rfc_open_1rtt(pkt@, o as nat, v, largest);
        assert(s == match rfc_open(pkt@, PacketKind::OneRtt, o as nat, sel_keys(v, sel), largest) {
            None => None,
            Some((pn, r)) => Some((pn, if sel is Next && v.unacked_update is Some { Err(KEY_UPDATE_ERROR) } else { r }, sel)),
        });
        match res {
            None => {
                self.count_failure(1);
                (Ok(None), sel)
            },
            Some((pn, r)) => {
                let ku = match sel {
                    KeySel::Next => self.unacked_update.is_some(),
                    _ => false,
                };
                self.on_opened(pn, &sel, nn, now, pto);
                if ku {
                    free_opened(r, Tracked(b));
                    (Err((pn, KEY_UPDATE_ERROR)), sel)
                } else {
                    match r {
                        Ok(fs) => (Ok(Some((pn, fs))), sel),
                        Err(c) => (Err((pn, c)), sel),
                    }
                }
            },
        }
    }

    fn can_seal(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        self.sent + 1 < 0x80_0000
    }

    fn phase(&self) -> (r: bool) {
        self.phase
    }

    fn failed(&self) -> (r: u64) {
        self.failed
    }

    fn sent(&self) -> (r: u64) {
        self.sent
    }

    fn seal_1rtt(&mut self, p: &OutPacket, out: &mut CapVec<u8>, Tracked(b): Tracked<&mut Budget>) {
        seal_into(p, &self.cur.tx, self.phase, out, Tracked(b));
        self.note_sent(p, Tracked(b));
    }

    fn initiate(
        &mut self,
        nn: &KeyPair,
        confirmed: bool,
        acked: Option<u64>,
        now: u64,
        pto: u64,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: bool) {
        let r = self.sent >= 0x70_0000 && self.may(confirmed, acked, now);
        if r {
            self.rotate(nn, now, pto);
        }
        r
    }

    fn on_auth_failures(&mut self, n: u64, Tracked(b): Tracked<&mut Budget>) {
        self.count_failure(n);
    }

    fn close_due(&self, confirmed: bool, acked: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        self.failed > 0x10_0000_0000_0000 || (self.sent >= 0x7F_FC00 && !self.may(confirmed, acked, now))
    }

    fn on_timeout(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) {
        if self.prev_rx.is_some() && self.first_rx.is_some() && now >= self.prev_until {
            retire(&mut self.prev_rx);
        }
    }

    fn deadline(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        if self.prev_rx.is_some() && self.first_rx.is_some() {
            Some(self.prev_until)
        } else {
            None
        }
    }
}

} // verus!
