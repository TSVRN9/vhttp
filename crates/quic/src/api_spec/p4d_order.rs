//! RFC 9001 §5.5, §6.1, §6.4: the order of keys over packet numbers, by induction over a connection's key-phase steps
//! (`KeyPhaseApi`'s: `kp_rx_step`, `kp_tx_step`, `rotated` at `may_initiate`, `kp_timeout_step`). `KpHist` is the key
//! state with the history the RFC speaks of: every phase's keys so far, and which phase each packet number was opened
//! under or protected with. `lemma_kp_init` starts it and `lemma_kp_order` is its step. `kp_reach`
//! is any run of steps (`lemma_kp_reach_ok`): `lemma_rx_reach` splits a received datagram into its opens and
//! `lemma_tx_reach` a sent one into its seals, so a server step carries the history. That `QuicServerG`'s run does is
//! carryover req-4d.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::p4d::*;
use super::p4d_pipe::*;
use crate::aead::{SpecKeyPair, SpecKeys};
use crate::datagram::SpecOutPacket;
use crate::frame::SpecFrame;

verus! {

/// A key state and its history.
pub struct KpHist {
    pub k: SpecKeyPhase,
    /// Every phase's keys, oldest first; the last are the current ones.
    pub keys: Seq<SpecKeyPair>,
    /// The packets opened: packet number, and the index in `keys` of the phase whose receive keys opened it.
    pub rx: Set<(u64, int)>,
    /// The packets protected, with the phase whose send keys protected them.
    pub tx: Set<(u64, int)>,
}

/// One step of the key state (`now`, `pto` the clock's; `nn` the keys after the next).
pub enum KpEv {
    /// A 1-RTT packet tried, `rfc_open_1rtt`'s result.
    Rx(Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>),
    Tx(SpecOutPacket),
    Initiate { confirmed: bool, acked: Option<u64> },
    Timeout,
}

/// Higher packet numbers go with the same or newer keys.
pub open spec fn pn_key_ordered(s: Set<(u64, int)>) -> bool {
    forall|a: (u64, int), b: (u64, int)| #[trigger] s.contains(a) && #[trigger] s.contains(b) && a.0 < b.0 ==> a.1 <= b.1
}

/// The index of the phase `sel` names.
pub open spec fn sel_ix(h: KpHist, sel: KeySel) -> int {
    match sel {
        KeySel::Prev => h.keys.len() - 2,
        KeySel::Cur => h.keys.len() - 1,
        KeySel::Next => h.keys.len() as int,
    }
}

pub open spec fn kp_hist_ok(h: KpHist) -> bool {
    let g = h.keys.len() - 1;
    &&& g >= 0
    &&& h.k.cur == h.keys[g]
    &&& h.k.prev_rx matches Some(p) ==> g >= 1 && p == h.keys[g - 1].rx
    &&& forall|a: (u64, int)| #[trigger] h.rx.contains(a) ==> 0 <= a.1 <= g && (a.1 == g ==> (h.k.first_rx matches Some(f)
        && f <= a.0))
    &&& h.k.first_rx is Some ==> exists|a: (u64, int)| #[trigger] h.rx.contains(a) && a.1 == g
    &&& forall|a: (u64, int)| #[trigger] h.tx.contains(a) ==> 0 <= a.1 <= g
    &&& pn_key_ordered(h.tx)
}

/// `sel` is what `key_sel` gives a packet numbered `pn`, for its Key Phase bit.
pub open spec fn sel_of(k: SpecKeyPhase, sel: KeySel, pn: u64) -> bool {
    exists|bit: bool| sel == #[trigger] key_sel(k, bit, pn)
}

/// A step the connection takes: a received packet's keys are `key_sel`'s, a sent packet's number is above every one
/// sent before (`v_transmit_ok`'s P4: fresh packet numbers, RFC 9000 §12.3), our own update is permitted (§6.1).
pub open spec fn kp_ev_ok(h: KpHist, e: KpEv, now: u64) -> bool {
    match e {
        KpEv::Rx(Some((pn, _, sel))) => sel_of(h.k, sel, pn),
        KpEv::Rx(None) => true,
        KpEv::Tx(p) => forall|a: (u64, int)| #[trigger] h.tx.contains(a) ==> a.0 < p.pn,
        KpEv::Initiate { confirmed, acked } => may_initiate(h.k, confirmed, acked, now),
        KpEv::Timeout => true,
    }
}

/// The history after a step. A packet the next keys open while the peer's last update is unacknowledged is
/// KEY_UPDATE_ERROR (`rfc_open_1rtt`): the connection closes and the key state stays.
pub open spec fn kp_hist_next(h: KpHist, e: KpEv, nn: SpecKeyPair, now: u64, pto: u64) -> KpHist {
    match e {
        KpEv::Rx(r) => {
            let k = kp_rx_next(h.k, r, nn, now, pto);
            match r {
                None => KpHist { k, ..h },
                Some((pn, _, sel)) => if sel is Next && h.k.unacked_update is Some {
                    h
                } else {
                    KpHist {
                        k,
                        keys: if sel is Next {
                            h.keys.push(h.k.next)
                        } else {
                            h.keys
                        },
                        rx: h.rx.insert((pn, sel_ix(h, sel))),
                        ..h
                    }
                },
            }
        },
        KpEv::Tx(p) => KpHist { k: kp_tx_next(h.k, p), tx: h.tx.insert((p.pn, h.keys.len() - 1)), ..h },
        KpEv::Initiate { .. } => KpHist { k: rotated(h.k, nn, now, pto), keys: h.keys.push(h.k.next), ..h },
        KpEv::Timeout => KpHist {
            k: if h.k.prev_rx is Some && kp_prev_due(h.k, now) {
                SpecKeyPhase { prev_rx: None, ..h.k }
            } else {
                h.k
            },
            ..h
        },
    }
}

/// The packet a step opens goes with the same or newer keys than every packet with a lower number opened before it.
pub open spec fn rx_key_ordered(h: KpHist, e: KpEv) -> bool {
    e matches KpEv::Rx(Some((pn, _, sel))) ==> forall|a: (u64, int)| #[trigger]
        h.rx.contains(a) && a.0 < pn ==> a.1 <= sel_ix(h, sel)
}

/// The receive keys of phase `i` are still held in `k` (as `keys.len() - 1` counts phases).
pub open spec fn rx_held(h: KpHist, i: int) -> bool {
    ||| i == h.keys.len() - 1
    ||| i == h.keys.len() - 2 && h.k.prev_rx is Some
}

pub open spec fn kp_hist_init(cur: SpecKeyPair, next: SpecKeyPair) -> KpHist {
    KpHist { k: kp_init(cur, next), keys: seq![cur], rx: Set::empty(), tx: Set::empty() }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.5
//# Once an endpoint successfully receives a packet with a given packet
//# number, it MUST discard all packets in the same packet number space
//# with higher packet numbers if they cannot be successfully unprotected
//# with either the same key, or -- if there is a key update -- a
//# subsequent packet protection key; see Section 6.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# Packets with higher packet numbers MUST be protected with either the
//# same or newer packet protection keys than packets with lower packet
//# numbers.  An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// The step. Of the packets protected, a higher number goes with the same or newer keys (`pn_key_ordered`, in
/// `kp_hist_ok`). A packet above one already opened under newer keys is never tried with old keys (`rx_key_ordered`),
/// so protection is never successfully removed with them: §5.5's discard, and §6.4's KEY_UPDATE_ERROR case cannot
/// arise. Receive keys leave only once a packet of a newer phase was opened (§6.1).
pub proof fn lemma_kp_order(h: KpHist, e: KpEv, nn: SpecKeyPair, now: u64, pto: u64)
    requires
        kp_hist_ok(h),
        kp_ev_ok(h, e, now),
    ensures
        ({
            let n = kp_hist_next(h, e, nn, now, pto);
            &&& kp_hist_ok(n)
            &&& rx_key_ordered(h, e)
            &&& h.rx.subset_of(n.rx) && h.tx.subset_of(n.tx) && h.keys.is_prefix_of(n.keys)
            &&& forall|i: int| #[trigger] rx_held(h, i) && !rx_held(n, i) ==> exists|a: (u64, int)| #[trigger]
                n.rx.contains(a) && a.1 > i
        }),
{
    let n = kp_hist_next(h, e, nn, now, pto);
    let g = h.keys.len() - 1;
    if h.k.first_rx is Some {
        let a = choose|a: (u64, int)| #[trigger] h.rx.contains(a) && a.1 == g;
        assert(n.rx.contains(a));
    }
    if let KpEv::Rx(Some((pn, _, sel))) = e {
        let w = (pn, sel_ix(h, sel));
        if !(sel is Next && h.k.unacked_update is Some) {
            assert(n.rx.contains(w));
        }
    }
}

/// `kp_hist_ok` at the 1-RTT keys' install.
pub proof fn lemma_kp_init(cur: SpecKeyPair, next: SpecKeyPair)
    ensures
        kp_hist_ok(kp_hist_init(cur, next)),
{
}

/// Non-vacuity: the history of our own update (initiated once a packet of phase 0 was acknowledged), a packet of the
/// new phase numbered 5 opened, then a higher one: `lemma_kp_order` applies at every step, and no selection tries
/// packet 9 with the previous keys, held as they still are.
pub proof fn lemma_kp_order_rejects(cur: SpecKeyPair, next: SpecKeyPair, nn: SpecKeyPair, p: SpecOutPacket)
    requires
        p.pn == 3,
    ensures
        ({
            let h0 = kp_hist_init(cur, next);
            let h1 = kp_hist_next(h0, KpEv::Tx(p), nn, 0, 1);
            let h2 = kp_hist_next(h1, KpEv::Initiate { confirmed: true, acked: Some(3) }, nn, 0, 1);
            let h3 = kp_hist_next(h2, KpEv::Rx(Some((5, Ok(Seq::empty()), KeySel::Cur))), nn, 0, 1);
            &&& kp_hist_ok(h3)
            &&& h3.k.prev_rx is Some
            &&& !sel_of(h3.k, KeySel::Prev, 9)
            &&& sel_of(h3.k, KeySel::Prev, 4)
        }),
{
    lemma_kp_init(cur, next);
    let h0 = kp_hist_init(cur, next);
    let e0 = KpEv::Tx(p);
    lemma_kp_order(h0, e0, nn, 0, 1);
    let h1 = kp_hist_next(h0, e0, nn, 0, 1);
    let e1 = KpEv::Initiate { confirmed: true, acked: Some(3) };
    lemma_kp_order(h1, e1, nn, 0, 1);
    let h2 = kp_hist_next(h1, e1, nn, 0, 1);
    let e2 = KpEv::Rx(Some((5, Ok(Seq::empty()), KeySel::Cur)));
    assert(key_sel(h2.k, h2.k.phase, 5) is Cur);
    lemma_kp_order(h2, e2, nn, 0, 1);
    let h3 = kp_hist_next(h2, e2, nn, 0, 1);
    assert(key_sel(h3.k, !h3.k.phase, 4) is Prev);
}

// ---- over whole server steps --------------------------------------------------------------------------------------

/// One event with the inputs its step reads.
pub struct KpAt {
    pub e: KpEv,
    pub nn: SpecKeyPair,
    pub now: u64,
    pub pto: u64,
}

/// The history after the events `es`.
pub open spec fn kp_hist_from(h: KpHist, es: Seq<KpAt>) -> KpHist
    decreases es.len(),
{
    if es.len() == 0 {
        h
    } else {
        let x = es.last();
        kp_hist_next(kp_hist_from(h, es.drop_last()), x.e, x.nn, x.now, x.pto)
    }
}

/// Each of `es` is a step the connection may take where it is taken (`kp_ev_ok`), and opens its packet in key order
/// (`rx_key_ordered`).
pub open spec fn kp_evs_ok(h: KpHist, es: Seq<KpAt>) -> bool {
    forall|i: int| #![trigger es[i]] 0 <= i < es.len() ==> {
        &&& kp_ev_ok(kp_hist_from(h, es.take(i)), es[i].e, es[i].now)
        &&& rx_key_ordered(kp_hist_from(h, es.take(i)), es[i].e)
    }
}

/// `n` is `h` some events later.
pub open spec fn kp_reach(h: KpHist, n: KpHist) -> bool {
    exists|es: Seq<KpAt>| #[trigger] kp_evs_ok(h, es) && n == kp_hist_from(h, es)
}

/// `n` extends `h`, and receive keys `h` held and `n` does not went only after a packet of a newer phase was opened
/// (RFC 9001 §6.1).
pub open spec fn kp_ext(h: KpHist, n: KpHist) -> bool {
    &&& h.rx.subset_of(n.rx) && h.tx.subset_of(n.tx) && h.keys.is_prefix_of(n.keys)
    &&& forall|i: int| 0 <= i && #[trigger] rx_held(h, i) && !rx_held(n, i) ==> exists|a: (u64, int)| #[trigger]
        n.rx.contains(a) && a.1 > i
}

pub proof fn lemma_kp_reach_refl(h: KpHist)
    ensures
        kp_reach(h, h),
{
    let es = Seq::<KpAt>::empty();
    assert(kp_evs_ok(h, es) && h == kp_hist_from(h, es));
}

/// One more event.
pub proof fn lemma_kp_reach_step(h: KpHist, m: KpHist, x: KpAt)
    requires
        kp_reach(h, m),
        kp_hist_ok(m),
        kp_ev_ok(m, x.e, x.now),
    ensures
        kp_reach(h, kp_hist_next(m, x.e, x.nn, x.now, x.pto)),
        kp_hist_ok(kp_hist_next(m, x.e, x.nn, x.now, x.pto)),
{
    hide(kp_hist_next);
    hide(kp_ev_ok);
    hide(kp_hist_ok);
    hide(rx_key_ordered);
    let es = choose|es: Seq<KpAt>| #[trigger] kp_evs_ok(h, es) && m == kp_hist_from(h, es);
    let e2 = es.push(x);
    lemma_kp_order(m, x.e, x.nn, x.now, x.pto);
    assert(e2.drop_last() =~= es);
    assert(kp_evs_ok(h, e2)) by {
        assert forall|i: int| #![trigger e2[i]] 0 <= i < e2.len() implies kp_ev_ok(kp_hist_from(h, e2.take(i)), e2[i].e, e2[i].now)
            && rx_key_ordered(kp_hist_from(h, e2.take(i)), e2[i].e) by {
            if i < es.len() {
                assert(e2.take(i) =~= es.take(i));
                assert(e2[i] == es[i]);
            } else {
                assert(e2.take(i) =~= es);
            }
        }
    }
}

/// Steps after steps.
pub proof fn lemma_kp_reach_trans(a: KpHist, b: KpHist, c: KpHist)
    requires
        kp_hist_ok(a),
        kp_reach(a, b),
        kp_reach(b, c),
    ensures
        kp_reach(a, c),
{
    lemma_kp_reach_ok(a, b);
    let es = choose|es: Seq<KpAt>| #[trigger] kp_evs_ok(b, es) && c == kp_hist_from(b, es);
    lemma_kp_trans_from(a, b, es);
}

proof fn lemma_kp_trans_from(a: KpHist, b: KpHist, es: Seq<KpAt>)
    requires
        kp_reach(a, b),
        kp_hist_ok(b),
        kp_evs_ok(b, es),
    ensures
        kp_reach(a, kp_hist_from(b, es)),
        kp_hist_ok(kp_hist_from(b, es)),
    decreases es.len(),
{
    hide(kp_hist_next);
    hide(kp_ev_ok);
    hide(kp_hist_ok);
    hide(kp_reach);
    hide(rx_key_ordered);
    if es.len() > 0 {
        let e0 = es.drop_last();
        let i = es.len() - 1;
        lemma_kp_evs_prefix(b, es);
        lemma_kp_trans_from(a, b, e0);
        assert(es.take(i) =~= e0);
        assert(es[i] == es.last());
        lemma_kp_reach_step(a, kp_hist_from(b, e0), es.last());
    }
}

proof fn lemma_kp_evs_prefix(h: KpHist, es: Seq<KpAt>)
    requires
        kp_evs_ok(h, es),
        es.len() > 0,
    ensures
        kp_evs_ok(h, es.drop_last()),
{
    let e0 = es.drop_last();
    assert forall|i: int| #![trigger e0[i]] 0 <= i < e0.len() implies kp_ev_ok(kp_hist_from(h, e0.take(i)), e0[i].e, e0[i].now)
        && rx_key_ordered(kp_hist_from(h, e0.take(i)), e0[i].e) by {
        assert(es[i] == e0[i]);
        assert(e0.take(i) =~= es.take(i));
    }
}

/// RFC 9001 §5.5, §6.1, §6.4 over any run of steps: the history stays ordered and only grows, and old receive keys are
/// kept until a packet of a newer phase was opened.
pub proof fn lemma_kp_reach_ok(h: KpHist, n: KpHist)
    requires
        kp_hist_ok(h),
        kp_reach(h, n),
    ensures
        kp_hist_ok(n),
        kp_ext(h, n),
{
    let es = choose|es: Seq<KpAt>| #[trigger] kp_evs_ok(h, es) && n == kp_hist_from(h, es);
    lemma_kp_from_ok(h, es);
}

proof fn lemma_kp_from_ok(h: KpHist, es: Seq<KpAt>)
    requires
        kp_hist_ok(h),
        kp_evs_ok(h, es),
    ensures
        kp_hist_ok(kp_hist_from(h, es)),
        kp_ext(h, kp_hist_from(h, es)),
    decreases es.len(),
{
    hide(kp_hist_next);
    hide(kp_ev_ok);
    hide(kp_hist_ok);
    hide(rx_key_ordered);
    if es.len() > 0 {
        let e0 = es.drop_last();
        let i = es.len() - 1;
        let x = es.last();
        lemma_kp_evs_prefix(h, es);
        lemma_kp_from_ok(h, e0);
        assert(es.take(i) =~= e0);
        assert(es[i] == x);
        let m = kp_hist_from(h, e0);
        let n = kp_hist_next(m, x.e, x.nn, x.now, x.pto);
        lemma_kp_order(m, x.e, x.nn, x.now, x.pto);
        assert forall|j: int| 0 <= j && #[trigger] rx_held(h, j) && !rx_held(n, j) implies exists|a: (u64, int)| #[trigger]
            n.rx.contains(a) && a.1 > j by {
            if rx_held(m, j) {
            } else {
                let a = choose|a: (u64, int)| #[trigger] m.rx.contains(a) && a.1 > j;
                assert(n.rx.contains(a));
            }
        }
    }
}

/// `h` is a history of `kp`; none before the 1-RTT keys are installed.
pub open spec fn kp_hist_of(kp: Option<SpecKeyPhase>, h: KpHist) -> bool {
    kp matches Some(k) ==> h.k == k && kp_hist_ok(h)
}

/// Every packet number protected so far is below `next`.
pub open spec fn tx_below(h: KpHist, next: u64) -> bool {
    forall|a: (u64, int)| #[trigger] h.tx.contains(a) ==> a.0 < next
}

/// One packet of the receive walk is at most one `Rx` event.
proof fn lemma_unprotect_reach(
    b: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    h: KpHist,
) -> (n: KpHist)
    requires
        kp is Some,
        kp_hist_of(kp, h),
    ensures
        rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).1 is Some,
        kp_hist_of(rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).1, n),
        kp_reach(h, n),
        n.tx == h.tx,
{
    hide(crate::header::rfc_header);
    hide(rfc_open_1rtt);
    hide(crate::protect::rfc_open);
    hide(kp_rx_next);
    hide(kp_reach);
    hide(kp_hist_ok);
    let k1 = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto).1;
    lemma_kp_reach_refl(h);
    if k1 == kp {
        return h;
    }
    match crate::header::rfc_header(b, crate::cid::LOCAL_CID_LEN as nat) {
        Some(crate::header::SpecHeader::Short { dcid, pn_offset }) => {
            let r = rfc_open_1rtt(b, pn_offset, h.k, largest[2]);
            assert(k1 == Some(kp_rx_next(h.k, r, nn, now, pto)));
            let x = KpAt { e: KpEv::Rx(r), nn, now, pto };
            lemma_open_sel(b, pn_offset, h, largest[2], now);
            lemma_kp_reach_step(h, h, x);
            let n = kp_hist_next(h, x.e, nn, now, pto);
            lemma_rx_next_k(h, r, nn, now, pto);
            n
        },
        _ => {
            assert(false);
            h
        },
    }
}

/// `rfc_open`'s packet number is `kp_pn`'s.
proof fn lemma_open_pn(pkt: Seq<u8>, o: nat, k: SpecKeys, largest: Option<u64>)
    ensures
        crate::protect::rfc_open(pkt, crate::payload::PacketKind::OneRtt, o, k, largest) matches Some((pn, _)) ==> pn == kp_pn(
            pkt,
            o,
            k.hp,
            largest,
        ),
{
    hide(crate::pn::rfc_decode_pn);
    hide(crate::pn::be_val);
    hide(crate::hp::rfc_hp_remove);
    hide(crate::hp::rfc_hp_mask);
    hide(crypto::gcm::spec_gcm_open);
    hide(crate::payload::rfc_payload);
    hide(crate::aead::rfc_nonce);
}

/// The keys `rfc_open_1rtt` opened a packet with are `key_sel`'s for its packet number.
proof fn lemma_open_sel(pkt: Seq<u8>, o: nat, h: KpHist, largest: Option<u64>, now: u64)
    ensures
        kp_ev_ok(h, KpEv::Rx(rfc_open_1rtt(pkt, o, h.k, largest)), now),
{
    hide(crate::protect::rfc_open);
    hide(kp_pn);
    hide(kp_bit);
    let hp = h.k.cur.rx.hp;
    let bit = kp_bit(pkt, o, hp);
    let sel = key_sel(h.k, bit, kp_pn(pkt, o, hp, largest));
    lemma_open_pn(pkt, o, sel_keys(h.k, sel), largest);
    if let Some((pn, _, s1)) = rfc_open_1rtt(pkt, o, h.k, largest) {
        assert(s1 == sel);
        assert(pn == kp_pn(pkt, o, hp, largest));
        assert(sel_of(h.k, s1, pn)) by {
            assert(s1 == key_sel(h.k, bit, pn));
        }
    }
}

proof fn lemma_rx_next_k(
    h: KpHist,
    r: Option<(u64, Result<Seq<SpecFrame>, u64>, KeySel)>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
)
    ensures
        kp_hist_next(h, KpEv::Rx(r), nn, now, pto).k == kp_rx_next(h.k, r, nn, now, pto),
        kp_hist_next(h, KpEv::Rx(r), nn, now, pto).tx == h.tx,
{
}

proof fn lemma_walk_reach(
    d: Seq<u8>,
    off: nat,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    h: KpHist,
) -> (n: KpHist)
    requires
        kp is Some,
        kp_hist_of(kp, h),
    ensures
        open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).2 is Some,
        kp_hist_of(open_from_kp(d, off, keys, kp, f, largest, nn, now, pto).2, n),
        kp_reach(h, n),
        n.tx == h.tx,
    decreases d.len() - off,
{
    hide(rfc_unprotect_kp);
    hide(kp_reach);
    hide(kp_hist_ok);
    if off >= d.len() || rx_over(kp, f) {
        lemma_kp_reach_refl(h);
        h
    } else {
        let b = d.skip(off as int);
        let u = rfc_unprotect_kp(b, keys, kp, f, largest, nn, now, pto);
        let m = lemma_unprotect_reach(b, keys, kp, f, largest, nn, now, pto, h);
        if let Ok((p, l)) = u.0 {
            if !(l == 0 || off + l > d.len()) {
                let n = lemma_walk_reach(d, off + l, keys, u.1, u.2, largest, nn, now, pto, m);
                lemma_kp_reach_trans(h, m, n);
                return n;
            }
        }
        m
    }
}

/// A received datagram: the key phase after it is that of a history reached by the opens of its 1-RTT packets.
pub proof fn lemma_rx_reach(
    d: Seq<u8>,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    largest: Seq<Option<u64>>,
    nn: SpecKeyPair,
    now: u64,
    pto: u64,
    h: KpHist,
) -> (n: KpHist)
    requires
        kp is Some,
        kp_hist_of(kp, h),
    ensures
        rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).1 is Some,
        kp_hist_of(rfc_open_datagram_kp(d, keys, kp, f, largest, nn, now, pto).1, n),
        kp_reach(h, n),
        n.tx == h.tx,
{
    hide(open_from_kp);
    hide(rfc_unprotect_kp);
    hide(kp_reach);
    hide(kp_hist_ok);
    lemma_kp_reach_refl(h);
    if d.len() > crate::aead::MAX_UDP_PAYLOAD {
        h
    } else {
        lemma_walk_reach(d, 0, keys, kp, f, largest, nn, now, pto, h)
    }
}

/// The 1-RTT packets of `ps` take increasing numbers from `lo` up and below `hi`.
pub open spec fn pns_1rtt_in(ps: Seq<SpecOutPacket>, lo: u64, hi: u64) -> bool {
    &&& forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt ==> lo <= ps[i].pn < hi
    &&& forall|i: int, j: int| 0 <= i < j < ps.len() && (#[trigger] ps[i]).kind is OneRtt && (#[trigger] ps[j]).kind is OneRtt
        ==> ps[i].pn < ps[j].pn
}

/// Protecting `ps` is one `Tx` event per 1-RTT packet that is protected, each under the current phase's keys.
proof fn lemma_protect_keyed_reach(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, h: KpHist, lo: u64, hi: u64) -> (n: KpHist)
    requires
        kp_hist_ok(h),
        tx_below(h, lo),
        lo <= hi,
        pns_1rtt_in(ps, lo, hi),
    ensures
        kp_hist_of(Some(protect_keyed_kp(ps, keys, h.k).1), n),
        kp_reach(h, n),
        tx_below(n, hi),
        n.rx == h.rx && n.keys == h.keys,
        // What was protected, and under which keys: the last phase's.
        forall|a: (u64, int)| #[trigger] n.tx.contains(a) ==> h.tx.contains(a) || a.1 == h.keys.len() - 1 && exists|i: int|
            0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && ps[i].pn == a.0,
    decreases ps.len(),
{
    hide(kp_reach);
    hide(kp_hist_ok);
    hide(kp_tx_next);
    hide(crate::protect::rfc_protect);
    hide(rfc_protect_kp);
    if ps.len() == 0 {
        lemma_kp_reach_refl(h);
        return h;
    }
    let p = ps.last();
    let l = ps.len() - 1;
    let p0 = ps.drop_last();
    assert(ps[l] == p);
    assert forall|i: int| 0 <= i < p0.len() implies #[trigger] p0[i] == ps[i] by {}
    if p.kind is OneRtt {
        assert(pns_1rtt_in(p0, lo, p.pn));
        let m = lemma_protect_keyed_reach(p0, keys, h, lo, p.pn);
        if keys[crate::conn::space_idx(p.kind)] is Some && m.k.sent + 1 < conf_limit() {
            let x = KpAt { e: KpEv::Tx(p), nn: h.k.next, now: 0, pto: 0 };
            assert(kp_ev_ok(m, x.e, 0));
            lemma_kp_reach_step(h, m, x);
            let n = kp_hist_next(m, x.e, x.nn, 0, 0);
            assert forall|a: (u64, int)| #[trigger] n.tx.contains(a) implies h.tx.contains(a) || a.1 == h.keys.len() - 1
                && exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && ps[i].pn == a.0 by {
                if a == (p.pn, h.keys.len() - 1) {
                    assert(ps[l].kind is OneRtt && ps[l].pn == a.0);
                } else {
                    assert(m.tx.contains(a));
                }
            }
            n
        } else {
            m
        }
    } else {
        assert(pns_1rtt_in(p0, lo, hi));
        lemma_protect_keyed_reach(p0, keys, h, lo, hi)
    }
}

/// A sent datagram: its 1-RTT packets go under the current phase's send keys, above every number protected before.
pub proof fn lemma_tx_reach(
    d: crate::datagram::SpecOutDatagram,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    h: KpHist,
    lo: u64,
    hi: u64,
) -> (n: KpHist)
    requires
        kp is Some,
        kp_hist_of(kp, h),
        tx_below(h, lo),
        lo <= hi,
        pns_1rtt_in(d.packets, lo, hi),
    ensures
        rfc_protect_datagram_kp(d, keys, kp).1 is Some,
        kp_hist_of(rfc_protect_datagram_kp(d, keys, kp).1, n),
        kp_reach(h, n),
        tx_below(n, hi),
        n.rx == h.rx && n.keys == h.keys,
        forall|a: (u64, int)| #[trigger] n.tx.contains(a) ==> h.tx.contains(a) || a.1 == h.keys.len() - 1 && exists|i: int|
            0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind is OneRtt && d.packets[i].pn == a.0,
{
    hide(kp_reach);
    hide(kp_hist_ok);
    hide(protect_keyed_kp);
    lemma_kp_reach_refl(h);
    let m = lemma_protect_keyed_reach(d.packets, keys, h, lo, hi);
    if rfc_protect_datagram_kp(d, keys, kp).1 == kp {
        h
    } else {
        m
    }
}

} // verus!
