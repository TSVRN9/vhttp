use vstd::prelude::*;

use super::*;

verus! {

impl<'a> QuicServer<'a> {
    /// Clears `out`, then protects the next datagram into it and returns its path. A `Some` with
    /// an empty `out` means no packet had keys: send nothing, poll again.
    #[verifier::spinoff_prover]
    pub fn transmit(&mut self, now: u64, out: &mut Vec<u8>) -> (r: Option<PathId>)
        requires
            // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
            !old(self).conn_spec().budgeted(),
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            Self::transmit_ensures(*old(self), *final(self), now, final(out)@, r),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        let r = quic::pipeline::transmit(self.h3.conn_mut(), now, &self.keys, out);
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
        r
    }

    pub fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], app: &mut Vec<AppEvent>)
        requires
            // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
            !old(self).conn_spec().budgeted(),
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            Self::on_timeout_ensures(*old(self), *final(self), now, old(app)@, final(app)@),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        // `H3Server::on_timeout`'s body, whose `budgeted` this ensures (its generated relation stays as it is).
        self.h3.conn_mut().on_timeout(now, rand);
        let ghost c1 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
        }
        self.h3.pump(app);
        proof {
            Connection::lemma_crypto_kept_trans(c0, c1, self.h3.conn_spec());
            self.h3.conn_spec().lemma_keeps_now(c1);
            if now < u64::MAX {
                self.h3.conn_spec().lemma_keeps_elim(c1, now);
            }
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
    }

    pub fn poll_cid_updates(&mut self, out: &mut Vec<CidUpdate>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            Self::poll_cid_updates_ensures(*old(self), *final(self)),
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.conn_mut().poll_cid_updates(out);
        proof {
            self.h3.conn_spec().lemma_keeps_crypto(c0);
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
    }

    pub fn on_reset_candidate(&mut self, tail: &[u8; 16], now: u64, app: &mut Vec<AppEvent>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            Self::on_reset_candidate_ensures(*old(self), *final(self), old(app)@, final(app)@),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.conn_mut().on_reset_candidate(tail, now);
        let ghost c1 = self.h3.conn_spec();
        self.h3.pump(app);
        proof {
            Connection::lemma_crypto_kept_trans(c0, c1, self.h3.conn_spec());
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
    }

    pub fn send_response(&mut self, id: u64, resp: &Response, app: &mut Vec<AppEvent>) -> (r: Result<
        (),
        SendError,
    >)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            Self::send_response_ensures(*old(self), *final(self), old(app)@, final(app)@, r),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        let r = self.h3.send_response(id, resp, app);
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
        r
    }

    /// The shell's wake sequence: `on_timeout(now)`, `poll_cid_updates`, then `transmit` until
    /// None; `next_timeout` is then later than `now`. Never called: its contract is the proof. It
    /// stops at `cap` as the shell does, and says nothing then.
    #[verifier::spinoff_prover]
    #[allow(dead_code)]
    pub(super) fn settled_later(
        &mut self,
        now: u64,
        rand: &[u8; RAND_LEN],
        app: &mut Vec<AppEvent>,
        out: &mut Vec<u8>,
        cap: usize,
    ) -> (r: Option<Option<u64>>)
        requires
            // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
            !old(self).conn_spec().budgeted(),
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            now < u64::MAX,
        ensures
            r matches Some(t) ==> later(t, now),
    {
        self.on_timeout(now, rand, app);
        let ghost c1 = self.conn_spec();
        let mut v: Vec<CidUpdate> = Vec::new();
        self.poll_cid_updates(&mut v);
        proof {
            self.conn_spec().lemma_keeps_elim(c1, now);
        }
        let mut i: usize = 0;
        while i < cap
            invariant
                !self.conn_spec().budgeted(),
                self.wf(),
                crypto_held_ok(self.conn_spec()),
                now < u64::MAX,
                self.conn_spec().timers_later(now),
            decreases cap - i,
        {
            if self.transmit(now, out).is_none() {
                return Some(self.conn().next_timeout());
            }
            i += 1;
        }
        None
    }
}


// ---- The budget forms (FD-7 lane quictls, L-PQ, T17-template): twins of the shell's transmit and wake calls.
impl<'a> QuicServer<'a> {
    pub fn transmit_b(&mut self, now: u64, out: &mut Vec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<PathId>)
        requires
            // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
            old(self).conn_spec().budgeted(),
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            old(bud).n() >= c_tx(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            Self::transmit_ensures(*old(self), *final(self), now, final(out)@, r),
            // One `poll_transmit_b` (`c_tx()`).
            old(bud).n() - final(bud).n() <= c_tx(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        let r = quic::pipeline::transmit_b(self.h3.conn_mut(), now, &self.keys, out, Tracked(bud));
        proof {
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
        r
    }

    /// `on_timeout` on the budget: `Connection::on_timeout_b`, then `h3.pump`, as `H3Server::on_timeout` does (ruling
    /// L-PQ-3: h3_server.rs is H3-C's lane), at a constant cost (QC6-CUT5).
    pub fn on_timeout_b(&mut self, now: u64, rand: &[u8; RAND_LEN], app: &mut Vec<AppEvent>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
            // QC6-CUT5: the budgeted chain's timer, at a constant cost.
            old(self).conn_spec().budgeted(),
            old(bud).n() >= c_timeout(),
        ensures
            final(self).conn_spec().budgeted() == old(self).conn_spec().budgeted(),
            Self::on_timeout_ensures(*old(self), *final(self), now, old(app)@, final(app)@),
            old(bud).n() - final(bud).n() <= c_timeout(),
    {
        reveal(wf_phase);
        reveal(wf_fed);
        reveal(wf_init);
        reveal(wf_h3);
        let ghost c0 = self.h3.conn_spec();
        self.h3.conn_mut().on_timeout_b(now, rand, Tracked(bud));
        let ghost c1 = self.h3.conn_spec();
        proof {
            self.h3.lemma_conn_wf();
        }
        self.h3.pump(app);
        proof {
            Connection::lemma_crypto_kept_trans(c0, c1, self.h3.conn_spec());
            self.h3.conn_spec().lemma_keeps_now(c1);
            if now < u64::MAX {
                self.h3.conn_spec().lemma_keeps_elim(c1, now);
            }
            Connection::lemma_crypto_kept_elim(self.h3.conn_spec(), c0);
            self.h3.lemma_conn_wf();
            lemma_held_ok_kept(self.h3.conn_spec(), c0);
        }
        self.forget_failed();
        self.sync_keys();
    }
}

} // verus!
