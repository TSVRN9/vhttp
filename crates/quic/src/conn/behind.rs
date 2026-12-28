//! RFC 9000 §12.2: the packets of a datagram behind the first in error, one further pass each, for `pipeline`'s bare `Connection` (`passes::run_passes`
//! does the same over `ConnApi`).
use vstd::prelude::*;

use super::*;
#[cfg(verus_keep_ghost)]
use crate::api::cost::lemma_conn_cost_values;
#[cfg(verus_keep_ghost)]
use crate::api::p4d::opt_kp_view;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_pipe::rx_over;
#[cfg(verus_keep_ghost)]
use crate::api_spec::opened::packet_at;
#[cfg(verus_keep_ghost)]
use crate::api_spec::passes::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::path_heard::{paths_heard, tr_grew};
use crate::aead::KeyPair;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::*;
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
use crate::datagram::{PathId, PlainPacket};
use crate::key_phase::KeyPhase;
use crate::lifecycle::Phase;
#[cfg(verus_keep_ghost)]
use crate::passes::x_passes;
#[cfg(verus_keep_ghost)]
use crate::passes::{lemma_pass_cost, m_passes};
#[cfg(verus_keep_ghost)]
use crate::protect::{error_view, plains_view};
use crate::protect_kp::{open_next_b, past_limit, RxArgs};
#[cfg(verus_keep_ghost)]
use crate::protect::c_open_byte;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use wire::varint::VARINT_MAX;

verus! {

/// `open_next_b` on a packet with no key phase, and what a pass reads of it: the opening's own query, apart from the connection.
#[verifier::spinoff_prover]
fn open_one_b(w: &RxArgs, off: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(bud): Tracked<&mut Budget>)
    -> (r: (Vec<PlainPacket>, Option<(u64, PlainPacket)>, usize))
    requires
        off < w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
        packet_at(w.d@, off as nat),
        *old(kp) is None,
        !rx_over(None, *old(f) as nat),
        old(bud).n() >= crate::protect::x_open_work((w.d@.len() - off) as nat),
    ensures
        off < r.2 <= w.d@.len(),
        r.2 < w.d@.len() ==> packet_at(w.d@, r.2 as nat) && *final(kp) is None,
        has_short(plains_view(r.0@)) ==> r.2 == w.d@.len(),
        plains_load(plains_view(r.0@)) <= r.2 - off,
        plains_crypto(plains_view(r.0@)) <= r.2 - off,
        forall|i: int| 0 <= i < r.0@.len() ==> plain_wf(#[trigger] r.0@[i]@),
        r.1 matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
        r.0@.len() > 0 || r.1 is Some ==> r.2 - off >= 21,
        sized() ==> final(bud).asked() <= old(bud).asked() + 240 * (r.2 - off) + if r.0@.len() > 0 { 112nat } else { 0nat },
        old(bud).n() - final(bud).n() <= c_open_byte() * (r.2 - off) + 1,
{
    let ghost f0 = *f as nat;
    let r = open_next_b(w, off, kp, f, Tracked(bud));
    proof {
        lemma_open_next(w.cx(), off as nat, None, f0);
    }
    r
}

impl Connection {
    /// Path `q` was, or is, one of the connection's: its trace is kept.
    pub closed spec fn ever_path(&self, q: PathId) -> bool {
        self.paths.ever(q)
    }

    pub(crate) proof fn lemma_has_ever(c: Connection, q: PathId)
        ensures
            c.has_path(q) ==> c.ever_path(q),
    {
    }

    /// A pass takes nothing from a path's trace.
    pub(crate) proof fn lemma_paths_grew(o: Connection, n: Connection, path: PathId, len: usize, packets: Vec<PlainPacket>, error: Option<(u64, PlainPacket)>,
        now: u64, rand: &[u8; RAND_LEN], first: bool, q: PathId)
        requires
            Connection::on_datagram_ensures_b(o, n, path, len, packets, error, now, rand, first),
        ensures
            o.ever_path(q) ==> n.ever_path(q) && tr_grew(o.amp_trace(q), n.amp_trace(q)),
    {
        let ps = plains_view(packets@);
        let w = paths_in(n.rx_paths(o, len as nat, rand@), first);
        lemma_rx_rec_steps_unfold(o.rs_view(), n.rs_view(), o.ld_run(), n.ld_run(), path, ps, n.now_spec(), o.peer_ack_tp_spec(), n.rx_rec_req(o, path), w);
        let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: o.rs_view()->0, ld: o.ld_run() }, RecSt { v: n.rs_view()->0, ld: n.ld_run() },
            evs, t, path, ps, n.now_spec(), o.peer_ack_tp_spec(), n.rx_rec_req(o, path)) && rx_paths_ok(w, evs, path, ps, n.now_spec(), o.peer_ack_tp_spec());
        reveal(paths_heard);
        if o.paths.ever(q) {
            assert(tr_grew(crate::api_spec::path_heard::tr(w.a, q), crate::api_spec::path_heard::tr(w.b, q)));
        }
    }

    /// The packet at `off`, if it opens or is in error, to the connection; and where the next one begins.
    #[verifier::spinoff_prover]
    fn behind_one_b(&mut self, w: &RxArgs, off: usize, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(bud): Tracked<&mut Budget>) -> (end: usize)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).phase_spec() is Open,
            old(self).mid(w.path, w.now),
            off < w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
            packet_at(w.d@, off as nat),
            *old(kp) is None,
            !rx_over(None, *old(f) as nat),
            old(self).crypto_room((w.d@.len() - off) as nat),
            old(bud).n() >= x_passes((w.d@.len() - off) as nat),
        ensures
            off < end <= w.d@.len(),
            end < w.d@.len() ==> packet_at(w.d@, end as nat) && *final(kp) is None && (final(self).phase_spec() is Open ==> final(self).mid(w.path, w.now)),
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept_g(*old(self), (end - off) as nat),
            old(self).ever_path(w.path) ==> final(self).ever_path(w.path) && tr_grew(old(self).amp_trace(w.path), final(self).amp_trace(w.path)),
            sized() ==> final(bud).asked() + final(self).open_ask() + m_passes((w.d@.len() - end) as nat) <= old(bud).asked() + old(self).open_ask() + m_passes((w.d@.len() - off) as nat),
            old(bud).n() - final(bud).n() + x_passes((w.d@.len() - end) as nat) <= x_passes((w.d@.len() - off) as nat),
    {
        let ghost n = (w.d@.len() - off) as nat;
        let ghost before = *self;
        proof {
            lemma_conn_cost_values();
            lemma_pass_cost(n, n, 0);
            Connection::lemma_crypto_kept_refl(*self);
        }
        let (packets, error, end) = open_one_b(w, off, kp, f, Tracked(bud));
        let ghost ps = plains_view(packets@);
        proof {
            lemma_pass_cost(n, (end - off) as nat, plains_load(ps));
        }
        if packets.len() > 0 || error.is_some() {
            proof {
                Connection::lemma_room_kept(before, before, 0, plains_crypto(ps), n);
                lemma_dgram_fits(ps);
            }
            let ghost (pk, er) = (packets, error);
            self.on_datagram_b(w.path, w.d.len(), packets, error, w.now, w.rand, false, Tracked(bud));
            proof {
                Connection::lemma_paths_grew(before, *self, w.path, w.d.len(), pk, er, w.now, w.rand, false, w.path);
            }
        }
        proof {
            Connection::lemma_crypto_kept_g_mono(*self, before, plains_crypto(ps), (end - off) as nat);
        }
        end
    }

    /// The passes over the datagram of `w` from `from` on, to the connection its first pass left.
    #[verifier::spinoff_prover]
    pub(crate) fn behind_b(&mut self, w: &RxArgs, from: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            from <= w.d@.len(),
            from < w.d@.len() ==> w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD && packet_at(w.d@, from as nat) && (old(self).phase_spec() is Open ==> old(self).mid(w.path, w.now)),
            old(self).crypto_room((w.d@.len() - from) as nat),
            old(bud).n() >= x_passes((w.d@.len() - from) as nat),
        ensures
            final(self).wf(),
            final(self).settled(),
            final(self).out_log() == old(self).out_log(),
            final(self).crypto_kept_g(*old(self), (w.d@.len() - from) as nat),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
            old(self).ever_path(w.path) ==> tr_grew(old(self).amp_trace(w.path), final(self).amp_trace(w.path)),
            sized() ==> final(bud).asked() + final(self).open_ask() <= old(bud).asked() + old(self).open_ask() + m_passes((w.d@.len() - from) as nat),
            old(bud).n() - final(bud).n() <= x_passes((w.d@.len() - from) as nat),
    {
        let mut kp: Option<KeyPhase> = None;
        let mut f: u64 = 0;
        let mut off = from;
        proof {
            lemma_conn_cost_values();
            Connection::lemma_crypto_kept_refl(*self);
        }
        while off < w.d.len()
            invariant_except_break
                old(bud).n() - bud.n() + x_passes((w.d@.len() - off) as nat) <= x_passes((w.d@.len() - from) as nat),
            invariant
                from <= off <= w.d@.len(),
                self.wf(),
                self.settled(),
                off < w.d@.len() ==> w.d@.len() <= crate::aead::MAX_UDP_PAYLOAD && packet_at(w.d@, off as nat) && kp is None && (self.phase_spec() is Open ==> self.mid(w.path, w.now)),
                self.crypto_room((w.d@.len() - off) as nat),
                self.out_log() == old(self).out_log(),
                self.crypto_kept_g(*old(self), (off - from) as nat),
                !(old(self).phase_spec() is Open) ==> *self == *old(self),
                old(self).ever_path(w.path) ==> self.ever_path(w.path) && tr_grew(old(self).amp_trace(w.path), self.amp_trace(w.path)),
                sized() ==> bud.asked() + self.open_ask() + m_passes((w.d@.len() - off) as nat) <= old(bud).asked() + old(self).open_ask() + m_passes((w.d@.len() - from) as nat),
                old(bud).n() >= x_passes((w.d@.len() - from) as nat),
            ensures
                old(bud).n() - bud.n() <= x_passes((w.d@.len() - from) as nat),
                self.crypto_kept_g(*old(self), (w.d@.len() - from) as nat),
            decreases w.d@.len() - off,
        {
            proof {
                lemma_conn_cost_values();
            }
            let ph = self.phase();
            if !matches!(ph, Phase::Open) || past_limit(&kp, f) {
                proof {
                    Connection::lemma_crypto_kept_g_mono(*self, *old(self), (off - from) as nat, (w.d@.len() - from) as nat);
                }
                break;
            }
            let ghost before = *self;
            let end = self.behind_one_b(w, off, &mut kp, &mut f, Tracked(bud));
            proof {
                Connection::lemma_crypto_kept_g_trans(*old(self), before, *self, (off - from) as nat, (end - off) as nat);
                Connection::lemma_room_kept(before, *self, (end - off) as nat, (w.d@.len() - end) as nat, (w.d@.len() - off) as nat);
            }
            off = end;
        }
    }
}

} // verus!
