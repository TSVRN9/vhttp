use vstd::prelude::*;

use super::*;

verus! {

impl<'a> QuicServer<'a> {
    /// Clears `out`, then protects the next datagram into it and returns its path. A `Some` with
    /// an empty `out` means no packet had keys: send nothing, poll again.
    pub fn transmit(&mut self, now: u64, out: &mut Vec<u8>) -> (r: Option<PathId>)
        requires
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).one_rtt_forgotten(),
            r matches Some(q) ==> {
                let l = final(self).conn_spec().out_log().last();
                &&& final(self).conn_spec().out_log() == old(self).conn_spec().out_log().push(l)
                &&& l.path == q
                &&& final(out)@ == rfc_protect_datagram(l, old(self).keys_spec())
                &&& final(out)@.len() <= out_datagram_len(l) <= MAX_DATAGRAM
                &&& transmit_ok(old(self).conn_spec(), final(self).conn_spec(), l)
            },
            r is None ==> final(out)@ == Seq::<u8>::empty() && final(self).conn_spec().out_log()
                == old(self).conn_spec().out_log() && final(self).conn_spec().acks_later(now),
            now < u64::MAX && old(self).conn_spec().timers_later(now) ==> final(self).conn_spec().timers_later(now),
            drained_kept(final(self).conn_spec(), old(self).conn_spec()),
    {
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
            old(self).wf(),
            crypto_held_ok(old(self).conn_spec()),
        ensures
            final(self).wf(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            now < u64::MAX ==> final(self).conn_spec().timers_later(now),
            now <= final(self).conn_spec().now_spec(),
            drained_kept(final(self).conn_spec(), old(self).conn_spec()),
    {
        let ghost c0 = self.h3.conn_spec();
        self.h3.on_timeout(now, rand, app);
        proof {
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
            final(self).wf(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).one_rtt_forgotten(),
            final(self).conn_spec().keeps_later(old(self).conn_spec()),
            drained_kept(final(self).conn_spec(), old(self).conn_spec()),
    {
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
            final(self).wf(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            drained_kept(final(self).conn_spec(), old(self).conn_spec()),
    {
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
            final(self).wf(),
            crypto_held_ok(final(self).conn_spec()),
            final(self).one_rtt_forgotten(),
            app_grew(old(app)@, final(app)@),
            drained_kept(final(self).conn_spec(), old(self).conn_spec()),
    {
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

} // verus!
