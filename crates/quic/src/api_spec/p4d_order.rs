//! RFC 9001 §5.5, §6.1, §6.4: the order of keys over packet numbers, by induction over a connection's key-phase steps
//! (`KeyPhaseApi`'s: `kp_rx_step`, `kp_tx_step`, `rotated` at `may_initiate`, `kp_timeout_step`). `KpHist` is the key
//! state with the history the RFC speaks of: every phase's keys so far, and which phase each packet number was opened
//! under or protected with. `lemma_kp_init` starts it and `lemma_kp_order` is its step. No contract of the server uses
//! it: that `QuicServerG`'s steps meet `kp_ev_ok` (the packet number premise too) is carryover req-4d.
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

} // verus!
