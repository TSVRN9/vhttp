//! Phase 4d: the 1-RTT key-phase state (`KeyPhaseApi`, api/p4d.rs; specs in api_spec/p4d.rs). quictls's
//! `QuicServerG` holds one per connection in place of its 1-RTT key pair (ruling CONN-IF2-R1). Every method is O(1)
//! or O(d) in the one packet it is given: no state grows.
use vstd::prelude::*;
use byteq::budget::Room;

use crate::aead::{KeyPair, PacketKeys, MAX_UDP_PAYLOAD};
use crate::api::cost::*;
use crate::api::p4d::KeyPhaseApi;
use crate::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_order::*;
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
#[cfg(verus_keep_ghost)]
use crate::payload::c_payload;
use crate::pkt_ct::*;
#[cfg(verus_keep_ghost)]
use crypto::gcm_sel::zeros;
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
    top: u64,
    top_prev: u64,
    top_older: u64,
    /// `SpecKeyPhase::gen`, `rx` and `tx`: the history `kp_history` orders.
    gen: Ghost<nat>,
    rx: Ghost<Seq<(u64, nat)>>,
    tx: Ghost<Seq<(u64, nat)>>,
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

/// A sendable frame takes at least one byte, so `fs` at least its number of frames.
proof fn lemma_frames_len(fs: Seq<SpecFrame>)
    ensures
        fs.len() <= crate::payload::spec_frames_bytes(fs).len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        if let SpecFrame::Stream { offset, fin, .. } = fs[0] {
            let o: u64 = if offset > 0 { 0x04u64 } else { 0 };
            let e: u64 = if fin { 0x01u64 } else { 0 };
            assert(0x08u64 | o | 0x02u64 | e <= 0x0f) by (bit_vector)
                requires
                    o == 0 || o == 4,
                    e == 0 || e == 1,
            ;
        }
        crate::codec_c::lemma_vlen(crate::frame::spec_frame_type(fs[0]));
        lemma_frames_len(fs.skip(1));
    }
}

/// The ranges of an ACK go down from `s0`.
proof fn lemma_smallest_le(s0: int, r: Seq<(u64, u64)>)
    ensures
        spec_ack_smallest(s0, r) <= s0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_smallest_le(s0, r.drop_last());
    }
}

/// An acknowledged number is at most the ACK's largest, so an acknowledgment of `t` is one from any `f <= t` on.
proof fn lemma_acks_from(fs: Seq<SpecFrame>, f: u64, t: u64)
    requires
        f <= t,
        acks_through(fs, t),
    ensures
        acks_from(fs, f),
{
    let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::Ack(a) && ack_contains(a, t));
    if let SpecFrame::Ack(a) = fs[i] {
        let k = choose|k: int| -1 <= k < a.ranges.len() && (#[trigger] ack_range(a, k)).0 <= t <= ack_range(a, k).1;
        if k >= 0 {
            lemma_smallest_le(a.largest - a.first_range, a.ranges.take(k));
        }
    }
}

/// Whether any frame of `fs` acknowledges a packet numbered `f` or above (`acks_from`).
fn acks_from_e(fs: &[Frame], f: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(b).n() >= fs@.len(),
    ensures
        final(b).asked() <= old(b).asked(),
        r == acks_from(crate::payload::frames_view(fs@), f),
        old(b).n() - final(b).n() <= fs@.len(),
{
    let ghost fv = crate::payload::frames_view(fs@);
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            b.asked() <= old(b).asked(),
            fv == crate::payload::frames_view(fs@),
            fv.len() == fs@.len(),
            i <= fs@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] fv[j] matches SpecFrame::Ack(a) && f <= a.largest),
            old(b).n() - b.n() == i,
            old(b).n() >= fs@.len(),
        decreases fs.len() - i,
    {
        assert(fv[i as int] == fs@[i as int]@);
        tick(Tracked(b), 1);
        if let Frame::Ack(a) = &fs[i] {
            if f <= a.largest {
                assert(fv[i as int] matches SpecFrame::Ack(x) && f <= x.largest);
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
        final(b).asked() <= old(b).asked() + crate::api_spec::mem_ask::m_seal_pkt(crate::datagram::out_packet_len(p@)),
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
                c_protect_pkt() == 0x3_FFFF,
                c_protect_byte() == 0x4_0000,
        ;
    }
    let (r, _) = protect_bytes_b(p, k, kp, Tracked(b));
    let tl = r.len();
    // the CT root's work, `c_seal_ct(t)`
    tick(Tracked(b), 1301 * (tl as u64) + 240000);
    let _ = out.push_slice_b(r.as_slice(), Tracked(b));
}

/// The keys `select_ct`'s code names.
spec fn sel_of_code(c: u8) -> KeySel {
    if c == 0 {
        KeySel::Cur
    } else if c == 1 {
        KeySel::Next
    } else {
        KeySel::Prev
    }
}

impl KeyPhase {
    /// The packet opened with the receive keys `key_sel` names, chosen and used without a branch on the packet (`open_sel_ct`);
    /// if it is authentic, which they were (`sel_of_code`).
    fn open_sel(&self, pkt: &[u8], o: usize, largest: Option<u64>, Tracked(rm): Tracked<&mut Room>) -> (r: (Option<(u64, u8, Vec<u8>, u8)>, Ghost<nat>))
        requires
            old(rm).bytes() >= 5 * pkt@.len(),
            self.wf(),
            o >= 1,
            o + 20 <= pkt.len() <= MAX_UDP_PAYLOAD,
            !pn_exhausted(largest),
        ensures
            final(rm).bytes() >= old(rm).bytes() - (5 * pkt@.len()),
            ({
                let hp = self.v().cur.rx.hp;
                let sel = key_sel(self.v(), kp_bit(pkt@, o as nat, hp), kp_pn(pkt@, o as nat, hp, largest));
                match rfc_open_ct(pkt@, o as nat, sel_keys(self.v(), sel), largest) {
                    None => r.0 is None,
                    Some((pn, b0, pt)) => r.0 matches Some((p, b, v, c)) && p == pn && b == b0 && v@ == pt + zeros(
                        (spec_pn_len(b0) - 1) as nat,
                    ) && c <= 2 && sel_of_code(c) == sel,
                }
            }),
            r.1@ <= c_select_ct(pkt@.len()) + c_open_ct(pkt@.len()),
    {
        hide(rfc_open_ct);
        let (has_prev, prev) = match &self.prev_rx {
            Some(k) => (true, k),
            None => (false, &self.cur.rx),
        };
        let (has_first, first) = match self.first_rx {
            Some(f) => (true, f),
            None => (false, 0),
        };
        open_sel_ct(pkt, o, largest, &self.cur.rx, &self.next.rx, prev, has_prev, self.phase, first, has_first, Tracked(rm))
    }

    /// The send step's state (`kp_tx_step`).
    fn note_sent(&mut self, p: &OutPacket, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).v().sent + 1 < conf_limit(),
            protect_ok(p@),
            old(b).n() >= crate::datagram::plaintext_len(p@),
        ensures
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            kp_tx_step(old(self).v(), final(self).v(), p@),
            old(self).v().unacked_update matches Some(t) && acks_through(p@.frames, t) ==> final(self).v().unacked_update is None,
            old(b).n() - final(b).n() <= crate::datagram::plaintext_len(p@),
    {
        assert forall|i: int| 0 <= i < p.frames@.len() implies crate::frame::frame_wf(#[trigger] p.frames@[i]@) by {
            assert(p@.frames[i] == p.frames@[i]@);
        }
        self.tx = Ghost(self.tx@.push((p.pn, self.gen@)));
        proof {
            lemma_hist_tx(old(self).v(), p@);
            assert(crate::payload::frames_view(p.frames@) =~= p@.frames);
            lemma_frames_len(p@.frames);
            if let Some(t) = old(self).v().unacked_update {
                if acks_through(p@.frames, t) {
                    lemma_acks_from(p@.frames, old(self).v().first_rx->0, t);
                }
            }
        }
        self.sent = self.sent + 1;
        if self.first_tx.is_none() {
            self.first_tx = Some(p.pn);
        }
        if let (Some(_), Some(f)) = (self.unacked_update, self.first_rx) {
            if acks_from_e(p.frames.as_slice(), f, Tracked(b)) {
                self.unacked_update = None;
            }
        }
    }

    /// The rotation (`rotated`).
    fn rotate(&mut self, nn: &KeyPair, now: u64, pto: u64)
        requires
            old(self).wf(),
            hp_same(old(self).v().next, nn@),
            old(self).v().prev_rx is None || old(self).v().first_rx is Some,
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
        self.top_older = self.top_prev;
        self.top_prev = self.top;
        self.gen = Ghost(self.gen@ + 1);
        proof { lemma_hist_rotate(old(self).v(), nn@, now, pto); }
    }

    /// The receive step after an open (`kp_rx_step`'s `Some` case), and whether the packet ends the connection instead.
    fn on_opened(&mut self, pn: u64, sel: &KeySel, nn: &KeyPair, now: u64, pto: u64) -> (r: bool)
        requires
            old(self).wf(),
            hp_same(old(self).v().next, nn@),
            sel_of(old(self).v(), *sel, pn),
        ensures
            final(self).wf(),
            kp_rx_step(old(self).v(), final(self).v(), Some((pn, Err(0), *sel)), nn@, now, pto),
            r == kp_refused(old(self).v(), *sel, pn),
    {
        proof {
            let r = Some((pn, Ok::<Seq<SpecFrame>, u64>(Seq::empty()), *sel));
            lemma_hist_rx(self.v(), r, nn@, now, pto);
        }
        let refused = match sel {
            KeySel::Cur => pn < self.top_prev,
            KeySel::Next => self.unacked_update.is_some() || pn < self.top,
            KeySel::Prev => pn < self.top_older,
        };
        if refused {
            return true;
        }
        match sel {
            KeySel::Cur => {
                self.rx = Ghost(self.rx@.push((pn, self.gen@)));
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
            KeySel::Prev => {
                if self.top_prev < pn {
                    self.top_prev = pn;
                }
                self.rx = Ghost(self.rx@.push((pn, (self.gen@ - 1) as nat)));
            },
            KeySel::Next => {
                self.rotate(nn, now, pto);
                self.rx = Ghost(self.rx@.push((pn, self.gen@)));
                self.first_rx = Some(pn);
                self.unacked_update = Some(pn);
            },
        }
        if self.top < pn {
            self.top = pn;
        }
        false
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
            top: self.top,
            top_prev: self.top_prev,
            top_older: self.top_older,
            gen: self.gen@,
            rx: self.rx@,
            tx: self.tx@,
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
        proof { lemma_hist_init(cur@, next@); }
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
            top: 0,
            top_prev: 0,
            top_older: 0,
            gen: Ghost(0),
            rx: Ghost(Seq::empty()),
            tx: Ghost(Seq::empty()),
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
    ) -> (r: (Result<Option<(u64, Vec<Frame>)>, (u64, u64)>, KeySel)) {
        let ghost v = self.v();
        let ghost gsel = key_sel(v, kp_bit(pkt@, o as nat, v.cur.rx.hp), kp_pn(pkt@, o as nat, v.cur.rx.hp, largest));
        let ghost gk = sel_keys(v, gsel);
        let tracked mut rm;
        proof {
            rm = b.room(crate::api_spec::mem_ask::m_open_sel(pkt@.len()));
        }
        let (res, Ghost(w)) = self.open_sel(pkt, o, largest, Tracked(&mut rm));
        // `c_open_pkt`: the CT root's work and the payload's parse
        tick(Tracked(b), 1422 * (pkt.len() as u64) + 276420);
        assert(w + c_payload(pkt@.len()) <= 1422 * pkt.len() + 276420);
        let ghost s = rfc_open_1rtt(pkt@, o as nat, v, largest);
        assert(s == match rfc_open(pkt@, PacketKind::OneRtt, o as nat, gk, largest) {
            None => None,
            Some((pn, r)) => Some((pn, if kp_refused(v, gsel, pn) { Err(KEY_UPDATE_ERROR) } else { r }, gsel)),
        });
        match res {
            // §6.3: which keys failed is not told.
            None => {
                proof {
                    lemma_open_none(pkt@, PacketKind::OneRtt, o as nat, gk, largest);
                }
                self.count_failure(1);
                (Ok(None), KeySel::Cur)
            },
            // The packet is authentic: which phase it is of may show.
            Some((pn, b0, pt, code)) => {
                let (r, _) = parse_opened(Ghost(pkt@), PacketKind::OneRtt, Ghost(o as nat), Ghost(gk), Ghost(largest), pn, b0, &pt, Tracked(b));
                let sel = if code == 0 {
                    KeySel::Cur
                } else if code == 1 {
                    KeySel::Next
                } else {
                    KeySel::Prev
                };
                if self.on_opened(pn, &sel, nn, now, pto) {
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
            proof { lemma_hist_drop(self.v()); }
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
