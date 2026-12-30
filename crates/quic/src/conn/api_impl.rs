//! `impl ConnApi for Connection`: each method forwards to its budgeted twin and lifts its postcondition to the view
//! through the generated bridge (`lemma_step_<op>`).
use vstd::prelude::*;

use super::counted::*;
use super::*;
use super::bridge::*;
use super::api_lemmas::*;
#[cfg(verus_keep_ghost)]
use super::asks::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::v_crypto_room;
use crate::api::conn::*;
use crate::api::cost::*;
use crate::api_spec::conn_view::*;
use crate::api_spec::conn_vocab::*;
use crate::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::next_timeout_ok;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_acked::{acks_named, lemma_acked_dgram, lemma_acked_new};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_held::{held, lemma_held_dgram, lemma_held_pumped};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_told::{lemma_told_dgram, lemma_told_kept, named_told};
#[cfg(verus_keep_ghost)]
use crate::api_spec::numbered::{lemma_numbered_kept, lemma_numbered_sent, numbered};
#[cfg(verus_keep_ghost)]
use crate::api_spec::held::{hs_logged, lemma_hs_dgram, lemma_hs_kept};
#[cfg(verus_keep_ghost)]
use crate::protect::{error_view, plains_view};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_tied, lemma_same_pns_tied, lemma_dgram_tied, lemma_lawful_same, lemma_new_tied, lemma_op_tied, lemma_sent_tied, lemma_still_tied, lemma_unsent_tied};

verus! {

broadcast use crate::cid::lemma_stay_same;

/// What the paths owe after the timer, and after a poll.
proof fn lemma_step_echoes(old: Connection, new: Connection, r: Option<SpecOutDatagram>)
    requires
        old.wf(),
        new.wf(),
        forall|q: PathId| #[trigger] new.view_spec().paths.paths.has(q) == old.view_spec().paths.paths.has(q),
        r is None && conn_paths_timed(old.view_spec(), new.view_spec()) || conn_paths_sent(old.view_spec(), new.view_spec(), r) && conn_sent_held(old.view_spec(), r),
    ensures
        crate::api_spec::echoes::echoes_out(old.view_spec(), new.view_spec(), r),
{
    old.lemma_trs_lawful();
    new.lemma_trs_lawful();
    let (a, b) = (old.view_spec(), new.view_spec());
    if conn_paths_sent(a, b, r) && conn_sent_held(a, r) {
        crate::api_spec::echoes::lemma_echoes_sent(a, b, r, b.now);
    } else {
        crate::api_spec::echoes::lemma_echoes_timed(a, b);
    }
}

/// The teardown's charge fits `x_free_closed`.
proof fn lemma_free_fits()
    ensures
        super::tls::c_free_closed() <= x_free_closed(),
{
    assert(super::tls::c_free_closed() <= x_free_closed()) by (compute_only);
}

/// Freeing a retired Closed connection's teardown is a `free_teardown` step over the views, retiring stays, and
/// nothing is issued or owed.
proof fn lemma_free_step(o: Connection, n: Connection)
    requires
        o.wf(),
        o.phase_spec() is Closed,
        n == (Connection {
            crx_i: n.crx_i,
            crx_h: n.crx_h,
            crx_1: n.crx_1,
            ctx_i: n.ctx_i,
            ctx_h: n.ctx_h,
            dead: n.dead,
            ..o
        }),
        n.wf(),
        Connection::free_teardown_ensures_b(o, n),
        Connection::rs_kept(o, n),
        n.settled(),
        o.closed_retired() && n.closed_retired(),
        crate::conn::rec_view::conn_rec_kept(o.view_spec(), n.view_spec()),
    ensures
        conn_step_free_teardown(o.view_spec(), n.view_spec()),
        crate::conn::conn_cids_by(o.view_spec(), n.view_spec(), Seq::empty()),
        crate::conn::conn_owed_kept(o.view_spec(), n.view_spec()),
{
    // An ended connection is armed, whatever it is short of.
    reveal(crate::api_spec::conn_paths::v_armed);
    lemma_bridge_phase_spec();
    lemma_bridge_out_log();
    lemma_backlog3(o.crx_i, o.crx_h, o.crx_1);
    lemma_backlog3(n.crx_i, n.crx_h, n.crx_1);
    assert(n.crypto_backlog() <= o.crypto_backlog()) by {
        assert(forall|k: PacketKind| #[trigger] n.crypto_held(k) == o.crypto_held(k));
        assert(n.crypto_held(PacketKind::Initial) == o.crypto_held(PacketKind::Initial));
        assert(n.crypto_held(PacketKind::Handshake) == o.crypto_held(PacketKind::Handshake));
        assert(n.crypto_held(PacketKind::OneRtt) == o.crypto_held(PacketKind::OneRtt));
    }
    Connection::lemma_ended_same(o, n);
    assert(Connection::ended_less(o, n));
    assert(n.owed_kept(o));
    Connection::lemma_rx_ended_kept(o, n);
    Connection::lemma_crypto_step(o, n);
    o.lemma_cids_inv();
    n.lemma_cids_inv();
    Connection::lemma_ids_fields(o, n, Seq::empty());
    crate::cid::lemma_stay_same(o.local_cids, n.local_cids);
    lemma_step_free_teardown(o, n, Ghost(0));
}

impl Connection {
    /// `mid` is `mid_dgram` of the view.
    proof fn lemma_mid_view(&self, path: PathId, now: u64)
        ensures
            mid_dgram(self.view_spec(), path, now) == self.mid(path, now),
    {
        lemma_bridge_phase_spec();
    }

    /// The streams' share of a datagram's memory cap.
    pub(crate) proof fn lemma_due_cap(c: Connection)
        requires
            Connection::wf(&c),
        ensures
            sized() ==> c.open_ask() + crate::ask::m_cid() + crate::ask::m_new_path() <= m_c_datagram(0),
    {
        c.lemma_conn_open_debt();
        if sized() {
            lemma_sized();
            assert((max_entries() + 1) * crate::streams::entry_node() <= (max_entries() + 1) * 640) by (nonlinear_arith)
                requires
                    crate::streams::entry_node() <= 640,
            ;
        }
    }

    /// `on_datagram`, the first pass over its datagram, and `on_more`, a further one.
    #[verifier::spinoff_prover]
    fn pass(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        first: bool,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            ConnApi::wf(old(self)),
            !first ==> mid_dgram(ConnApi::view(old(self)), path, now),
            forall|i: int| 0 <= i < packets@.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((c, h)) ==> c <= VARINT_MAX && plain_wf(h@),
            old(b).n() >= x_conn(plains_load(plains_view(packets@))),
            v_crypto_room(ConnApi::view(old(self)), crate::crypto_count::plains_crypto(plains_view(packets@))),
        ensures
            sized() ==> final(b).asked() + final(self).open_ask() <= old(b).asked() + old(self).open_ask() + m_c_load() * plains_load(plains_view(packets@)) + crate::ask::m_cid() + crate::ask::m_new_path(),
            ConnApi::wf(final(self)),
            conn_step_pass(ConnApi::view(old(self)), ConnApi::view(final(self)), path, datagram_len, plains_view(packets@), error_view(error), now, rand@, first),
            crate::conn::conn_close_refused(ConnApi::view(old(self)), ConnApi::view(final(self)), plains_view(packets@), crate::conn::error_code(error)),
            has_short(plains_view(packets@)) || !(ConnApi::view(final(self)).v_phase_spec() is Open) || mid_dgram(ConnApi::view(final(self)), path, now),
            old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
    {
        proof { lemma_conn_cost_values(); lemma_api_costs(); self.lemma_mid_view(path, now); }
        let ghost o = *self;
        let ghost pk = packets;
        let ghost er = error;
        proof { Connection::lemma_room_view(*self, crate::crypto_count::plains_crypto(crate::protect::plains_view(packets@))); }
        proof { lemma_dgram_fits(crate::protect::plains_view(packets@)); }
        self.on_datagram_b(path, datagram_len, packets, error, now, rand, first, Tracked(b));
        proof {
            lemma_close_refused(o, *self, crate::protect::plains_view(pk@), error_code(er));
            lemma_error_ends(*self, path, datagram_len, crate::protect::plains_view(pk@), er);
            self.lemma_rx_ok();
            lemma_bridge_now_spec();
            lemma_bridge_phase_spec();
            assert(has_short(plains_view(pk@)) || !(self.phase_spec() is Open) || self.mid(path, now));
            self.lemma_mid_view(path, now);
            reveal(crate::rfc_conn::conn_frames_lawful);
            reveal(crate::rfc_conn::conn_closed_why);
            if o.view_spec().v_phase_spec() is Open {
                let _ = lemma_dgram_tied(o.view_spec(), self.view_spec(), path, datagram_len, now, plains_view(pk@), crate::protect::error_view(er));
                if self.view_spec().v_phase_spec() is Closing {
                    crate::rfc_conn::lemma_closed_why(o.view_spec(), self.view_spec(), path, datagram_len, now, plains_view(pk@), crate::protect::error_view(er));
                }
            } else {
                reveal(crate::rfc_conn::conn_rx_logged);
                reveal(crate::rfc_conn::ids_logged);
                lemma_lawful_same(o.view_spec(), self.view_spec());
                assert(self.view_spec().rx_log.take(o.view_spec().rx_log.len() as int) =~= o.view_spec().rx_log);
                crate::api_spec::credit::lemma_credit_same(o.view_spec(), self.view_spec());
                assert(self.peer_cids.received_cids() == o.peer_cids.received_cids() && self.peer_cids.largest_rpt_spec() == o.peer_cids.largest_rpt_spec()) by { reveal(crate::conn::conn_frames_judged); }
                crate::rfc_conn::lemma_rets_below(o.view_spec()); crate::rfc_tokens::lemma_tokens_kept(o.view_spec(), self.view_spec());
            }
            crate::rfc_conn::lemma_ends_last(o.view_spec(), self.view_spec(), path, datagram_len, now, plains_view(pk@), crate::protect::error_view(er));
            assert(self.view_spec().v_phase_spec() is Open ==> self.view_spec().v_close_spec() is None) by {
                reveal(crate::conn::parts::wf_parts);
                self.lc.lemma_open_no_close();
                lemma_bridge_phase_spec();
                lemma_bridge_close_spec();
            }
            lemma_step_pass(o, *self, path, datagram_len, pk, er, now, rand, first, Ghost(0));
            let (ps, e) = (plains_view(pk@), crate::protect::error_view(er));
            let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] self.view_spec().v_dgram_in(o.view_spec(), ps, took, e) && (
            self.view_spec().v_phase_spec() is Open ==> self.view_spec().v_dgram_took(o.view_spec(), path, ps, took))
                && crate::rfc_conn::conn_took_logged(o.view_spec(), self.view_spec(), path, datagram_len, now, ps, e, took);
            lemma_bridge_dgram_in();
            lemma_told_dgram(o.view_spec(), self.view_spec(), path, datagram_len, now, ps, e, took);
            lemma_numbered_kept(o.view_spec(), self.view_spec());
            assert(!(o.view_spec().v_phase_spec() is Open) ==> self.view_spec().rx_log == o.view_spec().rx_log) by { reveal(crate::rfc_conn::conn_rx_logged); }
            Connection::lemma_hs_ready(o, *self);
            lemma_hs_dgram(o.view_spec(), self.view_spec(), path, datagram_len, now, ps, e, took);
            lemma_acked_dgram(o.view_spec(), self.view_spec(), path, datagram_len, now, ps, e, took);
            lemma_conn_ld_ok(o);
            lemma_conn_ld_ok(*self);
            lemma_held_dgram(o.view_spec(), self.view_spec(), path, datagram_len, now, ps, e, took);
        }
    }
}

/// A poll leaves an open connection's active path waiting for no second validation (split off `poll_transmit` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_probed_polled(o: Connection, c: Connection, r: Option<crate::datagram::SpecOutDatagram>)
    requires
        o.wf(),
        c.wf(),
        !crate::api_spec::conn_paths::path_unprobed(o.view_spec().paths.paths, o.view_spec().paths.paths.active_spec()),
        crate::api_spec::path_heard::paths_sent(o.view_spec().paths.paths, c.view_spec().paths.paths, r, c.view_spec().now),
    ensures
        crate::api_spec::conn_paths::act_probed(c.view_spec()),
{
    let (a, b) = (o.view_spec().paths.paths, c.view_spec().paths.paths);
    assert(a.wf() && b.wf()) by { reveal(super::parts::wf_parts); }
    a.lemma_wf();
    b.lemma_wf();
    assert(b.active_spec() == a.active_spec()) by { reveal(crate::api_spec::path_heard::paths_sent); }
    crate::api_spec::conn_paths::lemma_probed_sent(a, b, r, c.view_spec().now);
}

impl ConnApi for Connection {
    open spec fn capped() -> bool {
        sized()
    }

    proof fn lemma_capped() {
    }

    closed spec fn view(&self) -> SpecConn {
        self.view_spec()
    }

    closed spec fn wf(&self) -> bool {
        Connection::wf(self) && self.settled() && self.burst_live() && conn_tied(self.view_spec()) && named_told(self.view_spec()) && numbered(self.view_spec()) && acks_named(self.view_spec())
            && hs_logged(self.view_spec()) && held(self.view_spec()) && crate::api_spec::conn_crypt::conn_crypt(self.view_spec())
            && (self.view_spec().v_phase_spec() is Open ==> crate::api_spec::conn_paths::act_probed(self.view_spec()))
    }

    closed spec fn mem_len(&self) -> nat {
        Connection::mem_len(self)
    }

    closed spec fn mem_due(&self) -> nat {
        self.open_ask()
    }

    proof fn lemma_wf(&self) {
        lemma_conn_inv(*self);
        lemma_conn_cost_values();
        self.lemma_mem();
    }

    proof fn lemma_mem_early(&self) {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_peer_tp_known_spec(self.view());
        Connection::lemma_mem_early(self);
    }

    fn accept(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<Self>) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        proof { Connection::lemma_accept_ask(); }
        let r = Connection::accept_b(first, datagram_len, path, now, rand, local_tp, Tracked(b));
        proof {
            lemma_step_accept(first, datagram_len, path, now, rand, local_tp, r);
            if let Some(c) = &r {
                crate::api_spec::ld_told::lemma_told_new(c.view_spec());
                lemma_acked_new(c.view_spec());
                lemma_conn_ld_ok(*c);
                crate::api_spec::conn_held::lemma_held_new(c.view_spec());
            }
        }
        r
    }

    fn on_datagram(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        proof { Connection::lemma_due_cap(*self); }
        self.pass(path, datagram_len, packets, error, now, rand, true, Tracked(b));
    }

    fn on_more(
        &mut self,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        self.pass(path, datagram_len, packets, error, now, rand, false, Tracked(b));
    }

    #[verifier::spinoff_prover]
    fn poll_transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>) {
        proof { lemma_conn_cost_values(); lemma_tx_fits(); }
        let ghost o = *self;
        let r = self.poll_transmit_b(now, Tracked(b));
        proof {
            Connection::lemma_crypto_step(o, *self);
            lemma_bridge_polled();
            lemma_bridge_streams_view();
            super::api_lemmas::lemma_acks_polled(o, *self, now, r);
            lemma_step_echoes(o, *self, if r is Some { Some((r->0)@) } else { None });
            if r is Some { crate::api_spec::ids_held::lemma_ids_live(o.view_spec(), self.view_spec(), (r->0)@); }
            Connection::lemma_conn_rx_ended(o, *self);
            assert(crate::conn::log_spun(self.view_spec().v_out_log(), self.view_spec().paths.spin)) by {
                lemma_bridge_out_log();
                reveal(super::parts::wf_went);
                assert(self.wf_went());
            }
            lemma_step_poll_transmit(o, *self, now, r);
            self.lemma_conn_peer_inv();
            self.lemma_rx_ok();
            if r is Some {
                crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); if self.view_spec().v_phase_spec() is Open { lemma_debts_sent(o, *self, now, (r->0)@); } if self.view_spec().v_phase_spec() is Open { lemma_bridge_phase_spec(); lemma_bridge_out_log(); self.lemma_last_given(); } lemma_sent_tied(o.view_spec(), self.view_spec(), (r->0)@);
            } else {
                crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); lemma_debts_unsent(o, *self, now); lemma_unsent_tied(o.view_spec(), self.view_spec());
            }
            lemma_told_kept(o.view_spec(), self.view_spec());
            lemma_bridge_phase_spec();
            if r is Some {
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(o.view_spec(), self.view_spec(), (r->0)@);
                lemma_numbered_sent(o.view_spec(), self.view_spec(), (r->0)@);
            } else {
                lemma_numbered_kept(o.view_spec(), self.view_spec());
            }
            lemma_conn_inv(o);
            super::api_lemmas::lemma_hs_polled(o, *self, match &r { Some(d) => Some(d@), None => None }, now);
            if self.view_spec().v_phase_spec() is Open {
                assert(o.view_spec().v_phase_spec() is Open);
                assert(crate::api_spec::conn_paths::act_probed(o.view_spec()));
                lemma_probed_polled(o, *self, match &r { Some(d) => Some(d@), None => None });
            }
        }
        r
    }

    fn next_timeout(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        let r = Connection::next_timeout(self);
        proof {
            lemma_bridge_timers_cover();
            lemma_bridge_rec_armed();
            lemma_bridge_ld_alone();
            lemma_bridge_burst_armed();
            lemma_bridge_timers_later();
            lemma_bridge_acks_later();
        }
        r
    }

    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.on_timeout_b(now, rand, Tracked(b));
        proof { lemma_bridge_phase_spec(); lemma_step_echoes(o, *self, None); lemma_step_on_timeout(o, *self, now, rand); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); reveal(crate::api_spec::path_heard::paths_step); Connection::lemma_hs_grown(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn crypto_read(&mut self, level: PacketKind, max: u64, out: &mut CapVec<u8>, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_bridge_crypto_read_len(); }
        let ghost o = *self;
        let ghost oo = *out;
        self.crypto_read_b(level, max, out, Tracked(b));
        proof { lemma_step_crypto_read(o, *self, level, max, oo, *out, Ghost(0)); lemma_bridge_phase_spec(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_still_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn crypto_write(&mut self, level: PacketKind, data: &[u8], Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); self.lemma_crypto_cap_le(level); lemma_bridge_tls_left_spec(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.crypto_write_b(level, data, Tracked(b));
        proof { Connection::lemma_crypto_step(o, *self); lemma_step_crypto_write(o, *self, level, data); lemma_bridge_phase_spec(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_still_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn crypto_drop(&mut self, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_bridge_phase_spec(); }
        let ghost o = *self;
        self.crypto_drop_b(Tracked(b));
        proof {
            lemma_bridge_rx_measure();
            lemma_bridge_out_log();
            lemma_bridge_phase_spec();
            lemma_bridge_close_spec();
            lemma_bridge_closes();
            lemma_bridge_live();
            lemma_bridge_crypto_end_spec();
            lemma_bridge_crypto_received();
            lemma_bridge_crypto_kept();
            lemma_bridge_crypto_drained();
            lemma_bridge_crypto_held();
            self.lemma_rx_ok();
            lemma_lawful_same(o.view_spec(), self.view_spec());
            assert(self.view_spec().rx_log.take(o.view_spec().rx_log.len() as int) =~= o.view_spec().rx_log);
            crate::api_spec::credit::lemma_credit_same(o.view_spec(), self.view_spec());
            crate::rfc_conn::lemma_rets_below(o.view_spec()); crate::rfc_tokens::lemma_tokens_kept(o.view_spec(), self.view_spec());
            reveal(crate::rfc_conn::ids_logged);
            lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self);
        }
    }

    fn on_peer_params(&mut self, tp: &TransportParams, first: Option<u64>, now: u64, Tracked(b): Tracked<&mut Budget>) {
        let ghost o = *self;
        proof {
            // the client's connection ID in the copy kept (`copy_tp`; `peer_tp_wf`: no other)
            Budget::ask(b, crate::ask::m_cid());
        }
        Connection::on_peer_params_first(self, tp, first, now);
        proof { lemma_step_on_peer_params(o, *self, tp, first, now); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn on_handshake_complete(
        &mut self,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    ) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.on_handshake_complete_b(alpn, now, rand, Tracked(b));
        proof { lemma_bridge_phase_spec(); lemma_step_on_handshake_complete(o, *self, alpn, now, rand, Ghost(0)); lemma_bridge_phase_spec(); lemma_bridge_live(); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); assert(self.view_spec().v_phase_spec() is Open ==> self.live(PacketKind::OneRtt)); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn on_tls_alert(&mut self, alert: u8, now: u64, Tracked(b): Tracked<&mut Budget>) {
        let ghost o = *self;
        Connection::on_tls_alert(self, alert, now);
        proof { lemma_step_on_tls_alert(o, *self, alert, now); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn stream_write(&mut self, id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: Result<
        usize,
        (),
    >) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); self.lemma_write_cap_le(id); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        let r = self.stream_write_b(id, data, fin, Tracked(b));
        proof { lemma_step_stream_write(o, *self, id, data, fin, r); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
        r
    }

    fn stream_reset(&mut self, id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.stream_reset_b(id, code, Tracked(b));
        proof { lemma_step_stream_reset(o, *self, id, code); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn stream_release(&mut self, id: u64, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.stream_release_b(id, Tracked(b));
        proof { lemma_step_stream_release(o, *self, id); self.lemma_conn_peer_inv(); lemma_bridge_phase_spec(); lemma_bridge_close_spec();
        lemma_bridge_closes(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn stream_stop_sending(&mut self, id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) {
        let ghost o = *self;
        proof {
            if sized() {
                lemma_conn_asks();
            }
            // the entry's two swaps, three index sets each
            Budget::ask(b, 6 * byteq::avl::node_bytes::<()>());
        }
        Connection::stream_stop_sending(self, id, code);
        proof { lemma_step_stream_stop_sending(o, *self, id, code); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn poll_stream_events(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<StreamEvent>) {
        proof { lemma_api_costs(); lemma_bridge_events_spec(); }
        let ghost o = *self;
        proof {
            self.lemma_ev_len();
            if sized() {
                lemma_events_ask(self.events_spec().len());
            }
        }
        let r = self.poll_stream_events_b(Tracked(b));
        proof {
            self.lemma_conn_peer_inv();
            lemma_bridge_phase_spec();
            lemma_bridge_close_spec();
            lemma_bridge_closes();
            lemma_poll_judges(o.view_spec(), self.view_spec());
            self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self);
        }
        r
    }

    fn poll_cid_updates(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<CidUpdate>) {
        proof { lemma_api_costs(); lemma_bridge_updates_spec(); }
        let ghost o = *self;
        proof {
            if sized() {
                self.lemma_cid_upd_len();
                lemma_cids_ask(self.updates_spec().len());
            }
        }
        let r = self.poll_cid_updates_b(Tracked(b));
        proof { lemma_bridge_phase_spec(); lemma_bridge_close_spec();
        lemma_bridge_closes(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_still_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
        r
    }

    fn on_reset_candidate(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>) {
        let ghost o = *self;
        Connection::on_reset_candidate(self, tail, path, now);
        proof {
            lemma_conn_inv(o);
            lemma_bridge_phase_spec();
            lemma_bridge_reset_matches();
            if o.phase_spec() is Open && !(self.phase_spec() is Open) {
                crate::rfc_resets::lemma_reset_told(o.view_spec(), tail@);
            }
            if o.reset_matches(tail@) {
                crate::rfc_tokens::lemma_matched_told(o.view_spec(), tail@);
                let v = o.view_spec();
                if o.phase_spec() is Open {
                    crate::rfc_resets::lemma_reset_told(v, tail@);
                } else {
                    let (i, j, s, c) = crate::rfc_tokens::lemma_held_given(v, tail@);
                    assert forall|k: int, l: int| 0 <= k < v.rx_log.len() - 1 && 0 <= l < v.rx_log[k].p.frames.len() implies crate::conn::frame_retires_below(
                        #[trigger] v.rx_log[k].p.frames[l], s) by {
                        assert(crate::rfc_tokens::whole_log(v)[k] == v.rx_log[k]);
                    }
                    assert(crate::rfc_resets::held_at(v, tail@, i, j, s, c));
                }
                lemma_bridge_out_log();
                lemma_bridge_crypto_kept();
                crate::rfc_resets::lemma_token_held_logs(v, self.view_spec(), tail@);
            }
        }
        proof { lemma_step_on_reset_candidate(o, *self, tail, path, now); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn close(&mut self, code: u64, app: bool, reason: &[u8], now: u64, Tracked(b): Tracked<&mut Budget>) {
        let ghost o = *self;
        proof {
            lemma_conn_cost_values();
            crate::streams::lemma_map_costs();
        }
        Connection::close(self, code, app, reason, now, Tracked(b));
        proof { lemma_step_close(o, *self, code, app, reason, now); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_op_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_phase_spec(); lemma_bridge_stream_backlog(); lemma_bridge_td_pending(); self.lemma_rec_view(); }
        (matches!(self.phase(), Phase::Open) && self.has_stream_backlog()) || self.teardown_pending()
            || self.has_rec_backlog()
    }

    fn has_records(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { self.lemma_has_records_view(); }
        self.has_rec_pump()
    }

    fn count_record(&mut self, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_bstep_fits(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.count_record_b(Tracked(b));
        proof { o.lemma_rec_view(); self.lemma_rec_view(); o.lemma_has_records_view(); assert(crate::conn::v_has_records(o.view_spec()) ==> crate::conn::v_rec_measure(self.view_spec()) < crate::conn::v_rec_measure(o.view_spec())); Connection::lemma_crypto_step(o, *self); Connection::lemma_count_armed(o, *self); lemma_step_counted(o, *self); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_same_pns_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); lemma_conn_ld_ok(o); lemma_bridge_phase_spec(); lemma_bridge_done_state(); lemma_held_pumped(o.view_spec(), self.view_spec()); }
    }

    fn backlog_step(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_bstep_fits(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.backlog_step_b(now, Tracked(b));
        proof { Connection::lemma_crypto_step(o, *self); lemma_step_backlog_step(o, *self, Ghost(0)); self.lemma_conn_peer_inv(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_same_pns_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); lemma_conn_ld_ok(o); lemma_bridge_phase_spec(); lemma_bridge_done_state(); lemma_held_pumped(o.view_spec(), self.view_spec()); }
    }

    fn retire(&mut self, Tracked(b): Tracked<&mut Budget>) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        let ghost o = *self;
        proof { if sized() { lemma_conn_asks(); } }
        self.discard_closed_b(Tracked(b));
        proof { lemma_step_discard_closed(o, *self, Ghost(0)); lemma_bridge_phase_spec(); self.lemma_rx_ok(); crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec()); crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec()); lemma_still_tied(o.view_spec(), self.view_spec()); lemma_told_kept(o.view_spec(), self.view_spec()); lemma_numbered_kept(o.view_spec(), self.view_spec()); Connection::lemma_hs_ready(o, *self); lemma_hs_kept(o.view_spec(), self.view_spec()); super::api_lemmas::lemma_held_op(o, *self); }
    }

    fn free_closed(&mut self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            lemma_bridge_closed_retired();
            lemma_bridge_phase_spec();
            lemma_free_fits();
        }
        let ghost o = *self;
        self.free_closed_b(Tracked(b));
        proof {
            lemma_bridge_closed_retired();
            lemma_free_step(o, *self);
            lemma_bridge_td_pending();
            lemma_bridge_closed_retired();
            self.lemma_rx_ok();
            crate::api_spec::acks::lemma_kept_pns(o.view_spec(), self.view_spec());
            crate::api_spec::owed::lemma_debts_kept(o.view_spec(), self.view_spec());
            lemma_still_tied(o.view_spec(), self.view_spec());
            lemma_told_kept(o.view_spec(), self.view_spec());
            lemma_numbered_kept(o.view_spec(), self.view_spec());
            lemma_hs_kept(o.view_spec(), self.view_spec());
            super::api_lemmas::lemma_held_op(o, *self);
        }
    }

    /// The drop at this fn's end is charged here: `drop_work`, at most the constant `CONN_DROP`.
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            lemma_conn_cost_values();
            lemma_bridge_closed_retired();
            lemma_bridge_td_pending();
            lemma_bridge_updates_spec();
            self.lemma_drop_work();
        }
        tick(Tracked(b), mem::CONN_DROP);
    }

    fn largest_pn(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        proof { lemma_bridge_recv(); }
        Connection::largest_pn(self, k)
    }

    fn phase(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Phase) {
        proof { lemma_bridge_phase_spec(); }
        Connection::phase(self)
    }

    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            lemma_bridge_phase_spec();
            lemma_bridge_closed_retired();
            lemma_bridge_td_pending();
            lemma_bridge_events_spec();
            lemma_bridge_updates_spec();
            lemma_bridge_registered();
            lemma_bridge_sent();
            lemma_bridge_recv();
            self.lemma_rec_view();
        }
        Connection::droppable(self)
    }

    fn events_waiting(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        Connection::events_wait(self)
    }

    fn reset_matches_on(&self, tail: &[u8; 16], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        Connection::reset_matches_on_path(self, tail, path)
    }

    fn taken_mark(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::taken_mark::TakenMark) {
        Connection::taken_mark(self)
    }

    fn is_closed(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_phase_spec(); }
        Connection::is_closed(self)
    }

    fn is_live(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_live(); }
        Connection::is_live(self, k)
    }

    fn handshake_complete(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_live(); }
        Connection::handshake_complete(self)
    }

    fn now(&self, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof { lemma_bridge_now_spec(); }
        Connection::now(self)
    }

    fn crypto_end(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof { lemma_bridge_crypto_end_spec(); }
        Connection::crypto_end(self, k)
    }

    fn crypto_base(&self, k: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof { lemma_bridge_crypto_base_spec(); }
        Connection::crypto_base(self, k)
    }

    fn crypto_unread(&self, level: PacketKind, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof { lemma_bridge_crypto_base_spec(); lemma_bridge_crypto_contiguous_spec(); }
        Connection::crypto_unread(self, level)
    }

    fn client_scid_len(&self, Tracked(b): Tracked<&mut Budget>) -> (r: usize) {
        proof { lemma_bridge_client_scid_spec(); }
        Connection::client_scid_len(self)
    }

    fn first_cid(&self, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 8]) {
        proof { lemma_conn_inv(*self); }
        Connection::first_cid(self)
    }

    fn local_params(&self, Tracked(b): Tracked<&mut Budget>) -> (r: &TransportParams) {
        Connection::local_params(self)
    }

    fn peer_uni_limit(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        Connection::peer_uni_limit(self)
    }

    fn stream_unread(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        Connection::stream_unread_b(self, id, Tracked(b))
    }

    fn stream_was_reset(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_conn_cost_values(); lemma_api_costs(); }
        Connection::stream_was_reset_b(self, id, Tracked(b))
    }

    fn path_state(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Option<PathState>) {
        proof { lemma_bridge_has_path(); }
        Connection::path_state(self, q)
    }

    fn token_marks(&self, Tracked(b): Tracked<&mut Budget>) -> (r: crate::cid::TokenMarks) {
        tick(Tracked(b), X_TAKES);
        let r = Connection::token_marks(self);
        proof {
            assert forall|t: Seq<u8>, q: PathId| #[trigger] self.view_spec().v_reset_matches_on(t, q) <==> exists|i: int|
                0 <= i < 8 && #[trigger] crate::cid::marked_at(r@, i, t, q) by {
                crate::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(self.view_spec(), t, q);
                assert(self.view_spec().v_reset_matches_on(t, q) == self.reset_matches_on(t, q));
            }
        }
        r
    }

    fn takes_reset(&self, tail: &[u8; 16], q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches_on(self.view_spec(), tail@, q);
        }
        tick(Tracked(b), X_TAKES);
        Connection::takes_reset(self, tail, q)
    }

    fn teardown_pending(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_td_pending(); }
        Connection::teardown_pending(self)
    }

    fn has_stream_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof { lemma_bridge_stream_backlog(); }
        Connection::has_stream_backlog(self)
    }

    fn stream_room(&self, id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof {
            lemma_bridge_send_room_spec();
            assert(self.view_spec().v_send_room_spec(id) == self.send_room_spec(id));
            assert(crate::streams::c_find() + crate::streams::c_swap() <= c_conn_room()) by (compute);
        }
        self.stream_room_b(id, Tracked(b))
    }
}

/// P4D-PIPE: the key phase's reads (`ConnKpApi`); here because `ConnApi::view` is closed in this module.
impl crate::api::p4d::ConnKpApi for Connection {
    fn largest_acked_1rtt(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u64>) {
        proof {
            lemma_bridge_sent();
        }
        self.rs.largest_acked_core(PacketKind::OneRtt)
    }

    fn pto(&self, Tracked(b): Tracked<&mut Budget>) -> (r: u64) {
        proof {
            lemma_bridge_pto_spec();
        }
        Connection::pto(self)
    }
}

} // verus!
