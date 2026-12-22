//! The shell's public API (design §5.2, §9.2): `Server<U: Units>`, the only type the unverified adapter holds. Its
//! fields are private and its type invariant carries `wf` and the ghost run explaining the history (`compose`), so no
//! pub fn has a requires: unverified code can neither build a `Server` nor change one except through verified fns.
//! `turn` is one unit of work with §5.3's ensures (it mints `X_TURN` at its top); `run` is `loop { s = turn(s, io) }`.
//!
//! `turn` takes the server by value and returns it (S7 finding 3): Verus refuses a `&mut` borrow of a field of a
//! type-invariant struct unless the callee is `no_unwind`, which every `Units` fill below would then have to be.
use byteq::wipe::*;
use vstd::prelude::*;
use vstd::array::array_as_slice;
use vstd::slice::slice_subrange;

use crate::compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::rand_of;
use crate::io::{Io, RAND_POOL};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, config_of};
use loader::load::LoadErr;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::master::{cost_ok, mem_bounded};
#[cfg(verus_keep_ghost)]
use crate::outs::{accounted, lemma_accounted};
#[allow(unused_imports)]
use crate::master::Res;
#[cfg(verus_keep_ghost)]
use crate::master_proof::*;
#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cost::mem_shipped;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::requests::{at_rest, lemma_rested, rested, slept_at_rest};
use byteq::budget::{mint, Budget};
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_told;
#[cfg(verus_keep_ghost)]
use crate::wire::*;
pub use tls::config::ServerConfig;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::io::kept;

verus! {

pub struct Server<'a, U: Units<'a>> {
    u: U,
    /// The configuration the connections borrow (`Units::boot`'s `cfg`), held by the adapter.
    cfg: core::marker::PhantomData<&'a ServerConfig>,
    /// The monotone clock (`turn`: `now = max(last_now, io.clock())`), equal to the view's.
    last_now: u64,
    /// The units ticked in the last turn (T8's Verus half).
    used: Ghost<nat>,
    /// The steps of every turn so far (`master::cost_ok`).
    steps: Ghost<Seq<nat>>,
    /// The run explaining the history (`server_ok`'s witness), ending at the current view (`compose::explained`).
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    /// `recv`'s buffer, allocated once at boot (the server-wide tables of T7).
    rx: Box<[u8; MAX_RECV]>,
    /// A datagram received and not yet dispatched (its bytes are `rx[..len]`): `turn` waits for input before it reads
    /// the clock, so a datagram that arrives while a timer or backlog step is due waits one turn here.
    held: Option<(usize, Addr)>,
}

/// The datagram held between two turns, as `Io::got` lists it.
pub open spec fn waiting(held: Option<(usize, Addr)>, rx: Seq<u8>) -> Seq<Came> {
    match held {
        Some((len, from)) => seq![came(from, rx.take(len as int))],
        None => Seq::empty(),
    }
}

/// The history lists exactly what went through `io`: every datagram sent, with its result, and every one received but the
/// one the server still holds for its next turns.
pub open spec fn carried<'a, U: Units<'a>, I: Io>(s: Server<'a, U>, io: I) -> bool {
    tallies(io.seen(), s.hist(), s.held_spec())
}

impl<'a, U: Units<'a>> Server<'a, U> {
    /// The datagram received and not yet dispatched, if there is one.
    pub closed spec fn held_spec(&self) -> Seq<Came> {
        waiting(self.held, self.rx@)
    }

    pub proof fn lemma_held_one(&self)
        ensures
            self.held_spec().len() <= 1,
    {
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.u.wf()
        &&& self.last_now == self.u.view().last_now
        &&& explained(self.u.view(), self.run@, self.units@)
        &&& cost_ok(self.u.view().hist, Res { conns: Seq::empty(), mem: 0, steps: self.steps@ })
        &&& self.held matches Some((len, _)) ==> len <= MAX_RECV
    }

    pub closed spec fn view(&self) -> SpecServer {
        self.u.view()
    }

    pub closed spec fn hist(&self) -> Seq<Ev> {
        self.u.view().hist
    }

    pub closed spec fn cfg_spec(&self) -> SpecConfig {
        self.u.view().cfg
    }

    /// The monotone clock.
    pub closed spec fn now_spec(&self) -> u64 {
        self.u.view().last_now
    }

    /// T8's `n`.
    pub closed spec fn size(&self) -> nat {
        self.u.view().size
    }

    /// T7.
    pub closed spec fn mem_len(&self) -> nat {
        self.u.mem_len()
    }

    /// What the server measures of itself: the bytes each connection holds, the bytes it holds, the steps of each turn
    /// (`master::Res`).
    pub closed spec fn res(&self) -> Res {
        Res { conns: slot_bytes(self.u.view().slots), mem: self.u.mem_len(), steps: self.steps@ }
    }

    /// The units ticked in the last turn.
    pub closed spec fn last_used(&self) -> nat {
        self.used@
    }

    /// Builds the server from the operator's bytes and the result of the adapter's DF request (§5.5 item 4), then draws
    /// a random pool whose first 16 bytes key the route table's reset-token index (design §9.4, fill QR-2) and whose next
    /// 32 are the Retry token key (`initial_ok`). The history records both:
    /// `[Start { cfg }, DfRequested { ok: true }, Rand { bytes }]`, a history `server_ok` holds of.
    ///
    /// Without the DF bit there is no server: a failed request (`!df`) is refused here, so every history a turn extends
    /// has `DfRequested { ok: true }` (`turn` keeps the prefix). That the kernel then sets the bit on each datagram, and
    /// does not fragment, is TRUSTED.md premise (iii).4. quinn-udp keeps running and records `may_fragment`; refusing
    /// needs no second mode whose datagrams may be fragmented.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-14
    //# UDP datagrams MUST NOT be fragmented at the IP layer.
    //= https://www.rfc-editor.org/rfc/rfc9000#section-14
    //# In IPv4 [IPv4], the Don't Fragment (DF) bit MUST be set if possible, to
    //# prevent fragmentation on the path.
    pub fn boot<I: Io>(
        args: &[Vec<u8>],
        files: &[Vec<u8>],
        df: bool,
        io: &mut I,
        cfg: &'a mut Option<ServerConfig>,
    ) -> (r: Result<Self, Option<LoadErr>>)
        ensures
            r matches Ok(s) ==> {
                &&& exists|p: Seq<u8>|
                    s.hist() == seq![Ev::Start { cfg: s.cfg_spec() }, Ev::DfRequested { ok: true }, Ev::Rand { bytes: p }]
                        && s.cfg_spec().retry_key == p.subrange(16, 48)
                &&& server_ok(s.hist(), s.cfg_spec())
                &&& s.mem_len() <= MEM_TOTAL()
                &&& mem_shipped(s.view(), s.mem_len())
                &&& s.last_used() == 0
                // T, F and G of the master statement (`crate::master`)
                &&& accounted(s.hist(), s.cfg_spec())
                &&& mem_bounded(s.res())
                &&& cost_ok(s.hist(), s.res())
                &&& timers_armed(s.view())
                &&& s.cfg_spec().chains == config_of(
                    args@.map_values(|v: Vec<u8>| v@),
                    files@.map_values(|v: Vec<u8>| v@),
                )->Some_0.chains
            },
            // it runs exactly when the loader takes the bytes; a refusal is the loader's, with its reason, or is for the DF bit
            r is Ok ==> df && config_of(args@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) is Some,
            r matches Err(e) ==> match e {
                Some(e) => allowed_load_err(args@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
                None => !df,
            },
            // the process behind `io` is still the one that began
            kept(*old(io), *final(io)),
            // and one pool was drawn, nothing else done yet
            r matches Ok(s) ==> (old(io).seen() == Seen::none() ==> carried(s, *final(io))),
    {
        if !df {
            return Err(None);
        }
        let mut pool = [0u8; RAND_POOL];
        io.random(&mut pool);
        let mut key: [u8; 16] = [
            pool[0], pool[1], pool[2], pool[3], pool[4], pool[5], pool[6], pool[7],
            pool[8], pool[9], pool[10], pool[11], pool[12], pool[13], pool[14], pool[15],
        ];
        let ghost pool0 = pool@;
        let mut rkey = retry_key_of(&pool);
        let booted = U::boot(args, files, &key, &rkey, cfg);
        // the pool and the copies of the route and Retry keys are done with (tr-43)
        wipe579(&mut pool);
        wipe16(&mut key);
        wipe32(&mut rkey);
        assert(pool@ == zeroed(579) && key@ == zeroed(16) && rkey@ == zeroed(32));
        match booted {
            Err(e) => Err(Some(e)),
            Ok(u) => {
                let mut u = u;
                let ghost s0 = u.view();
                let ghost e = Ev::DfRequested { ok: df };
                u.record(Ghost(e));
                let ghost s1 = u.view();
                let ghost e2 = Ev::Rand { bytes: pool0 };
                u.record(Ghost(e2));
                let ghost s2 = u.view();
                let ghost run0 = seq![s0, s1, s2];
                let ghost units0 = seq![Unit::Observe { e }, Unit::Observe { e: e2 }];
                proof {
                    u.lemma_wf();
                    lemma_explained_boot(s0, e, s1);
                    lemma_unit_preserves_observe(s1, seq![s0, s1], seq![Unit::Observe { e }], e2, s2);
                    assert(seq![s0, s1].push(s2) =~= run0);
                    assert(seq![Unit::Observe { e }].push(Unit::Observe { e: e2 }) =~= units0);
                    lemma_explained_server_ok(s2, run0, units0);
                    lemma_accounted(s2, run0, units0);
                    assert(s2.hist =~= seq![Ev::Start { cfg: s0.cfg }, e, e2]);
                    lemma_cost_boot(s2.hist, Res { conns: Seq::empty(), mem: 0, steps: Seq::empty() });
                    lemma_mem_bounded(s2, u.mem_len(), u.tables_mem(), Seq::empty());
                    lemma_tally_boot(Ev::Start { cfg: s0.cfg }, e, pool0);
                }
                Ok(
                    Server {
                        u,
                        cfg: core::marker::PhantomData,
                        last_now: 0,
                        used: Ghost(0),
                        steps: Ghost(Seq::empty()),
                        run: Ghost(run0),
                        units: Ghost(units0),
                        rx: Box::new([0u8; MAX_RECV]),
                        held: None,
                    },
                )
            },
        }
    }

    /// One unit of work (§5.3): with no datagram held, no timer due and no backlog, wait for a datagram until the
    /// earliest deadline; then the clock and a random pool recorded (the clock read after the wait, so the unit runs at
    /// the time it runs: docs/rca/2026-12-03-turn-clock-before-wait.md); then a due timer's slot step, else a backlog
    /// step, else the held datagram; then `transmit` on the slot the unit touched. No requires: the type invariant
    /// carries `wf` and the run.
    pub fn turn<I: Io>(s: Self, io: &mut I) -> (r: Self)
        ensures
            kept(*old(io), *final(io)),
            carried(s, *old(io)) ==> carried(r, *final(io)),
            r.hist().len() >= s.hist().len(),
            r.hist().take(s.hist().len() as int) == s.hist(),
            server_ok(r.hist(), r.cfg_spec()),
            r.cfg_spec() == s.cfg_spec(),
            turn_events_ok(s.hist(), r.hist(), s.now_spec()),
            r.mem_len() <= MEM_TOTAL(),
            mem_shipped(r.view(), r.mem_len()),
            r.last_used() <= x_turn(turn_in(s.hist(), r.hist()), turn_out(s.hist(), r.hist()), s.size()),
            r.last_used() <= X_TURN(),
            // T, F and G of the master statement (`crate::master`), for every turn so far
            accounted(r.hist(), r.cfg_spec()),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
            // `crate::wake`: every connection's deadline is in the timer index, and a turn with a
            // timer due moves a due one past the turn's clock.
            timers_armed(r.view()),
            // `crate::requests`: once the backlog is empty, no request is owed an answer
            rested(r.view()),
            // `crate::requests`: the turn waits at most once, and only if it began with an empty backlog, no request owed an
            // answer and no timer due
            slept_at_rest(old(io).seen(), final(io).seen(), s.view()),
            r.now_spec() < u64::MAX && timer_due(s.view(), r.now_spec()) ==> woke_ok(s.view(), r.view()),
            // a turn waits only with no timer due and nothing backlogged, and no later than the earliest timer
            r.hist()[s.hist().len() as int] matches Ev::Clock { slept, .. } && slept_ok(s.view(), slept),
            // a stopping server: no new connection, and who was told or ended stays so
            told_kept(s.view(), r.view()),
            forall|c: ConnId| #[trigger] r.view().slots.contains_key(c) ==> c < MAX_CONNS,
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, used: _, steps, run, units, mut rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
        }
        let Tracked(mut b) = mint(Ghost(X_TURN()));
        // the wait comes first: the only `recv`, before the clock is read
        let (held, Ghost(slept)) = wait_turn(&u, last_now, held, &mut rx, io);
        let (now, mut pool, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2)) = observe(
            &mut u,
            last_now,
            io,
            Ghost(slept),
            run,
            units,
        );
        let ghost v2 = u.view();
        assert(clock_read(v2.hist)) by {
            assert(v2.hist[v0.hist.len() as int] is Clock);
        }
        let ghost p0 = pool@;
        let (touched, held, Ghost(run3), Ghost(units3), Ghost(din)) = one_unit(
            &mut u,
            now,
            &mut pool,
            &rx,
            held,
            io,
            Ghost(run2),
            Ghost(units2),
            Tracked(&mut b),
        );
        // the turn's randomness is done with (tr-43)
        wipe579(&mut pool);
        assert(pool@ == zeroed(579));
        let ghost v3 = u.view();
        let ghost b3 = b.n();
        proof {
            u.lemma_wf();
            lemma_x_turn_max(din, (MAX_POLLS * MAX_DATAGRAM) as nat, v0.size);
            lemma_units_fit_turn(din, (MAX_POLLS * MAX_DATAGRAM) as nat, v0.size, v3.size);
            assert(clock_read(v3.hist)) by {
                assert(v3.hist.take(v3.hist.len() as int) =~= v3.hist);
                lemma_turn_prefix(v0.hist, v2.hist, v3.hist, v3.hist, din, e1, e2);
                assert(v3.hist[v0.hist.len() as int] is Clock);
            }
        }
        let (Ghost(run4), Ghost(units4), Ghost(tout)) = transmit_touched(
            &mut u,
            touched,
            now,
            io,
            Ghost(run3),
            Ghost(units3),
            Tracked(&mut b),
        );
        let ghost v4 = u.view();
        let ghost used: nat = if X_TURN() >= b.n() {
            (X_TURN() - b.n()) as nat
        } else {
            0
        };
        proof {
            u.lemma_wf();
            lemma_turn_preserves(v0, v2, v3, v4, run4, units4, din, tout, e1, e2, b3, b.n());
            lemma_turn_events_prefix(v0.hist, v4.hist, v0.last_now);
            lemma_accounted(v4, run4, units4);
            lemma_x_turn_size(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size);
            let r0 = Res { conns: Seq::empty(), mem: 0, steps: steps@ };
            lemma_cost_turn(v0.hist, v4.hist, v0.last_now, r0, Res { steps: steps@.push(used), ..r0 }, used);
            lemma_mem_bounded(v4, u.mem_len(), u.tables_mem(), steps@.push(used));
            lemma_told_trans(v0, v2, v3);
            lemma_told_trans(v0, v3, v4);
            lemma_explained_held(v4, run4, units4);
            lemma_rested(v4);
            lemma_explained_held(v0, run@, units@);
            lemma_rested(v0);
            if now < u64::MAX && timer_due(v0, now) {
                let c = choose|c: ConnId| #[trigger] v0.timers.contains_key(c) && v0.timers[c] <= now;
                assert(v2.timers.contains_key(c) && v2.timers[c] <= now);
                assert(timer_due(v2, now));
                assert(e2 == (Ev::Rand { bytes: p0 }));
                lemma_turn_woke(v0, v2, v3, v4, din, e1, e2, now, touched);
            }
        }
        Server { u, cfg, last_now: now, used: Ghost(used), steps: Ghost(steps@.push(used)), run: Ghost(run4), units: Ghost(units4), rx, held }
    }

    /// The last turn's clock.
    pub fn now(&self) -> (r: u64)
        ensures
            r == self.now_spec(),
    {
        proof {
            use_type_invariant(self);
        }
        self.last_now
    }

    /// Whether slot `c` holds a connection; none is at or past `MAX_CONNS`.
    pub fn holds(&self, c: u64) -> (r: bool)
        ensures
            r == self.view().slots.contains_key(c),
            r ==> c < MAX_CONNS,
    {
        proof {
            use_type_invariant(self);
            self.u.lemma_wf();
        }
        self.u.holds(c)
    }

    /// Whether no slot holds a connection.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r ==> forall|c: ConnId| !(#[trigger] self.view().slots.contains_key(c)),
    {
        proof {
            use_type_invariant(self);
        }
        self.u.is_empty()
    }

    /// The operator asked the server to stop: `Ev::Stop` recorded, nothing else.
    pub fn stop(s: Self) -> (r: Self)
        ensures
            observe_ok(s.view(), Ev::Stop, r.view()),
            r.cfg_spec() == s.cfg_spec(),
            forall|a: Seen| #[trigger]
                tallies(a, s.hist(), s.held_spec()) ==> tallies(a, r.hist(), r.held_spec()),
            server_ok(r.hist(), r.cfg_spec()),
            told_kept(s.view(), r.view()),
            r.mem_len() <= MEM_TOTAL(),
            // T, F and G of the master statement
            accounted(r.hist(), r.cfg_spec()),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, used, steps, run, units, rx, held } = s;
        let ghost v0 = u.view();
        u.stop();
        let ghost v1 = u.view();
        proof {
            u.lemma_wf();
            lemma_unit_preserves_observe(v0, run@, units@, Ev::Stop, v1);
            assert forall|a: Seen| #[trigger] tallies(a, v0.hist, s.held_spec()) implies tallies(a, v1.hist, s.held_spec()) by {
                lemma_tally_seen(a, v0.hist, Ev::Stop, a);
            }
            lemma_explained_server_ok(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_accounted(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_cost_quiet(v0.hist, Ev::Stop, Res { conns: Seq::empty(), mem: 0, steps: steps@ });
            lemma_mem_bounded(v1, u.mem_len(), u.tables_mem(), steps@);
        }
        Server {
            u,
            cfg,
            last_now,
            used,
            steps,
            run: Ghost(run@.push(v1)),
            units: Ghost(units@.push(Unit::Observe { e: Ev::Stop })),
            rx,
            held,
        }
    }

    /// A stopping server's step on slot `c`, if it holds a connection: the client told, or with `end` its connection ended
    /// (`Unit::Part`), at the clock read first; then `transmit` on that slot. It is a turn as the history and the cost bound
    /// see it: one clock read, one pool.
    pub fn part<I: Io>(s: Self, c: u64, end: bool, io: &mut I) -> (r: Self)
        ensures
            kept(*old(io), *final(io)),
            carried(s, *old(io)) ==> carried(r, *final(io)),
            s.view().stop ==> told_kept(s.view(), r.view()) && r.view().stop,
            s.view().stop && r.view().slots.contains_key(c) ==> qs_told(r.view().slots[c].q) && (end ==> !conn_open(
                r.view().slots[c].q,
            )),
            r.hist() == s.hist() || turn_events_ok(s.hist(), r.hist(), s.now_spec()),
            server_ok(r.hist(), r.cfg_spec()),
            r.cfg_spec() == s.cfg_spec(),
            r.mem_len() <= MEM_TOTAL(),
            r.last_used() <= X_TURN(),
            // T, F and G of the master statement
            accounted(r.hist(), r.cfg_spec()),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
            timers_armed(r.view()),
            // `crate::requests`: once the backlog is empty, no request is owed an answer; and this step does not wait
            rested(r.view()),
            final(io).seen().waits == old(io).seen().waits,
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, used: _, steps, run, units, rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
            lemma_told_refl(v0);
        }
        if !u.stopping() || !u.holds(c) {
            proof {
                lemma_explained_server_ok(v0, run@, units@);
                lemma_explained_held(v0, run@, units@);
                lemma_rested(v0);
                lemma_accounted(v0, run@, units@);
                lemma_mem_bounded(v0, u.mem_len(), u.tables_mem(), steps@);
            }
            return Server { u, cfg, last_now, used: Ghost(0), steps, run, units, rx, held };
        }
        let Tracked(mut b) = mint(Ghost(X_TURN()));
        let (now, mut pool, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2)) = observe(
            &mut u,
            last_now,
            io,
            Ghost(None),
            run,
            units,
        );
        wipe579(&mut pool);
        assert(pool@ == zeroed(579));
        let ghost v2 = u.view();
        proof {
            assert(v2.hist[v0.hist.len() as int] is Clock);
            assert(clock_read(v2.hist));
        }
        let (t, Ghost(r3), Ghost(u3)) = one_part(&mut u, c, end, now, Ghost(run2), Ghost(units2), Tracked(&mut b));
        let ghost v3 = u.view();
        let ghost b3 = b.n();
        let (Ghost(run4), Ghost(units4), Ghost(tout)) = transmit_touched(
            &mut u,
            t,
            now,
            io,
            Ghost(r3),
            Ghost(u3),
            Tracked(&mut b),
        );
        let ghost v4 = u.view();
        let ghost used: nat = if X_TURN() >= b.n() {
            (X_TURN() - b.n()) as nat
        } else {
            0
        };
        proof {
            u.lemma_wf();
            lemma_told_trans(v0, v2, v3);
            lemma_told_trans(v0, v3, v4);
            lemma_told_slot(v0, v3, c);
            lemma_told_slot(v3, v4, c);
            lemma_turn_preserves(v0, v2, v3, v4, run4, units4, 0, tout, e1, e2, b3, b.n());
            lemma_explained_held(v4, run4, units4);
            lemma_rested(v4);
            lemma_accounted(v4, run4, units4);
            lemma_x_turn_size(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size);
            let r0 = Res { conns: Seq::empty(), mem: 0, steps: steps@ };
            lemma_cost_turn(v0.hist, v4.hist, v0.last_now, r0, Res { steps: steps@.push(used), ..r0 }, used);
            lemma_mem_bounded(v4, u.mem_len(), u.tables_mem(), steps@.push(used));
        }
        Server { u, cfg, last_now: now, used: Ghost(used), steps: Ghost(steps@.push(used)), run: Ghost(run4), units: Ghost(units4), rx, held }
    }

}

/// The Retry token key: bytes 16 to 47 of the pool drawn at boot.
fn retry_key_of(pool: &[u8; RAND_POOL]) -> (k: [u8; 32])
    ensures
        k@ == pool@.subrange(16, 48),
{
    let mut k = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> k@[j] == pool@[16 + j],
        decreases 32 - i,
    {
        k[i] = pool[16 + i];
        i += 1;
    }
    assert(k@ =~= pool@.subrange(16, 48));
    k
}

/// `turn_events_ok` extends the history.
proof fn lemma_turn_events_prefix(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64)
    requires
        turn_events_ok(h0, h1, last_now),
    ensures
        h1.len() >= h0.len(),
        h1.take(h0.len() as int) == h0,
{
}

/// The turn's timer clause from its parts: the two observations, the timer unit and the transmit unit.
proof fn lemma_turn_woke(
    v0: SpecServer,
    v2: SpecServer,
    v3: SpecServer,
    v4: SpecServer,
    din: nat,
    e1: Ev,
    e2: Ev,
    now: u64,
    touched: Option<ConnId>,
)
    requires
        now < u64::MAX,
        v2 == (SpecServer { hist: v0.hist.push(e1).push(e2), last_now: now, ..v0 }),
        e2 matches Ev::Rand { bytes } && (timer_ran(v2, now, touched, v3) || starved(bytes, v2.route, None)),
        unit_hist(v2.hist, v3.hist, din),
        v4.hist.len() >= v3.hist.len(),
        v4.hist.take(v3.hist.len() as int) == v3.hist,
        v4.last_now == now,
        touched matches Some(c) ==> sent_later(v3, c, now, v4),
    ensures
        woke_ok(v0, v4),
{
    let n = v0.hist.len() as int;
    lemma_turn_prefix(v0.hist, v2.hist, v3.hist, v4.hist, din, e1, e2);
    if timer_ran(v2, now, touched, v3) && v4.hist.len() < n + 2 + MAX_POLLS {
        assert(timer_served(v0, v4, touched->Some_0));
    }
}

/// The turn's wait: with nothing held, no timer due at `last_now` and no backlog, `recv` until the earliest deadline;
/// nothing is recorded here:
/// the datagram's `Recv` is the datagram unit's, in the turn that dispatches it, at that turn's clock.
fn wait_turn<'a, U: Units<'a>, I: Io>(
    u: &U,
    last_now: u64,
    held: Option<(usize, Addr)>,
    rx: &mut [u8; MAX_RECV],
    io: &mut I,
) -> (r: (Option<(usize, Addr)>, Ghost<Option<Option<u64>>>))
    requires
        u.wf(),
        last_now == u.view().last_now,
        held matches Some((len, _)) ==> len <= MAX_RECV,
    ensures
        kept(*old(io), *final(io)),
        forall|h: Seq<Ev>| #[trigger]
            tallies(old(io).seen(), h, waiting(held, old(rx)@)) ==> tallies(
                final(io).seen(),
                h,
                waiting(r.0, final(rx)@),
            ),
        r.0 matches Some((len, _)) ==> len <= MAX_RECV,
        slept_ok(u.view(), r.1@),
        final(io).seen().waits == old(io).seen().waits || final(io).seen().waits == old(io).seen().waits + 1
            && u.view().backlog.len() == 0 && !timer_due(u.view(), last_now),
{
    if held.is_some() {
        return (held, Ghost(None));
    }
    let dl = u.deadline();
    let due = match dl {
        Some(t) => t <= last_now,
        None => false,
    };
    if due || u.has_backlog() {
        return (None, Ghost(None));
    }
    let r = io.recv(rx, dl);
    proof {
        reveal(tallies);
        assert forall|h: Seq<Ev>| #[trigger]
            tallies(old(io).seen(), h, waiting(held, old(rx)@)) implies tallies(
            io.seen(),
            h,
            waiting(r, rx@),
        ) by {
            assert(io.seen().got =~= got_of(h) + waiting(r, rx@));
        }
    }
    (r, Ghost(Some(dl)))
}

/// The turn's two observations: the clock, made monotone, and the random pool.
fn observe<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    last_now: u64,
    io: &mut I,
    slept: Ghost<Option<Option<u64>>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
) -> (r: (u64, [u8; RAND_POOL], Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Ev>, Ghost<Ev>))
    requires
        old(u).wf(),
        last_now == old(u).view().last_now,
        explained(old(u).view(), run@, units@),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().waits == old(io).seen().waits,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(
                final(io).seen(),
                final(u).view().hist,
                w,
            ),
        final(u).wf(),
        explained(final(u).view(), r.2@, r.3@),
        r.4@ matches Ev::Clock { read, now, slept: w } && w == slept@ && now == r.0 && now == if read > last_now {
            read
        } else {
            last_now
        },
        r.5@ == (Ev::Rand { bytes: r.1@ }),
        told_kept(old(u).view(), final(u).view()),
        final(u).view() == (SpecServer {
            hist: old(u).view().hist.push(r.4@).push(r.5@),
            last_now: r.0,
            ..old(u).view()
        }),
{
    let ghost v0 = u.view();
    let read = io.clock();
    let now = if read > last_now {
        read
    } else {
        last_now
    };
    let ghost e1 = Ev::Clock { read, now, slept: slept@ };
    u.record(Ghost(e1));
    let ghost v1 = u.view();
    proof {
        lemma_unit_preserves_observe(v0, run@, units@, e1, v1);
    }
    let mut pool = [0u8; RAND_POOL];
    io.random(&mut pool);
    let ghost e2 = Ev::Rand { bytes: pool@ };
    u.record(Ghost(e2));
    let ghost v2 = u.view();
    proof {
        lemma_unit_preserves_observe(v1, run@.push(v1), units@.push(Unit::Observe { e: e1 }), e2, v2);
        lemma_told_trans(v0, v1, v2);
        lemma_tally_seen(old(io).seen(), v0.hist, e1, old(io).seen().read(read));
        lemma_tally_seen(old(io).seen().read(read), v1.hist, e2, io.seen());
    }
    (
        now,
        pool,
        Ghost(run@.push(v1).push(v2)),
        Ghost(units@.push(Unit::Observe { e: e1 }).push(Unit::Observe { e: e2 })),
        Ghost(e1),
        Ghost(e2),
    )
}

/// What `told_kept` says of slot `c`.
proof fn lemma_told_slot(a: SpecServer, b: SpecServer, c: ConnId)
    requires
        told_kept(a, b),
        a.stop,
    ensures
        b.stop,
        b.slots.contains_key(c) ==> a.slots.contains_key(c) && (qs_told(a.slots[c].q) ==> qs_told(b.slots[c].q)) && (!conn_open(
            a.slots[c].q,
        ) ==> !conn_open(b.slots[c].q)),
{
    reveal(told_kept);
}

/// A stopping server's unit on slot `c` (`Unit::Part`): the client told, or with `end` its connection ended.
fn one_part<'a, U: Units<'a>>(
    u: &mut U,
    c: ConnId,
    end: bool,
    now: u64,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        old(b).n() == X_TURN(),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        final(u).view().hist == old(u).view().hist,
        r.0 matches Some(x) ==> final(u).view().slots.contains_key(x),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().slots.contains_key(c) ==> qs_told(final(u).view().slots[c].q) && (end ==> !conn_open(
            final(u).view().slots[c].q,
        )),
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
        final(b).n() >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, final(u).view().size),
{
    let ghost v2 = u.view();
    proof {
        u.lemma_wf();
        lemma_x_turn_max(0, (MAX_POLLS * MAX_DATAGRAM) as nat, v2.size);
        lemma_units_fit_turn(0, (MAX_POLLS * MAX_DATAGRAM) as nat, v2.size, v2.size);
    }
    let (t, Ghost(tc), Ghost(vs)) = u.part(c, end, now, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut r3 = Seq::<SpecServer>::empty();
    let ghost mut u3 = Seq::<Unit>::empty();
    proof {
        u.lemma_wf();
        lemma_unit_preserves_part(v2, run@, units@, c, end, now, vs[0]);
        let (x, z) = lemma_unit_preserves_tail(run@.push(vs[0]), units@.push(Unit::Part { c, end, now }), tc, vs);
        r3 = x;
        u3 = z;
        lemma_told_slot(v2, vs[0], c);
        lemma_told_slot(vs[0], v3, c);
        lemma_told_trans(v2, vs[0], v3);
        lemma_units_fit_turn(0, (MAX_POLLS * MAX_DATAGRAM) as nat, v2.size, v3.size);
    }
    (t, Ghost(r3), Ghost(u3))
}

/// The unit: a due timer's slot step, else a backlog step, else the held datagram. `r.0` is the slot it touched,
/// `r.1` what stays held, `r.4` the bytes it received.
fn one_unit<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut [u8; RAND_POOL],
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Option<(usize, Addr)>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        pool_drawn(old(u).view().hist, old(pool)@),
        old(b).n() == X_TURN(),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().waits == old(io).seen().waits,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.1, rx@),
        ),
        final(u).wf(),
        explained(final(u).view(), r.2@, r.3@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        r.1 matches Some((len, _)) ==> len <= MAX_RECV,
        now < u64::MAX && timer_due(old(u).view(), now) ==> timer_ran(old(u).view(), now, r.0, final(u).view()) || starved(
            old(pool)@,
            old(u).view().route,
            None,
        ),
        unit_hist(old(u).view().hist, final(u).view().hist, r.4@),
        r.4@ <= MAX_RECV,
        told_kept(old(u).view(), final(u).view()),
        old(b).n() - final(b).n() <= x_datagram(r.4@, old(u).view().size),
{
    let ghost v2 = u.view();
    let ghost n0 = v2.size;
    proof {
        u.lemma_wf();
        lemma_x_turn_max(0, (MAX_POLLS * MAX_DATAGRAM) as nat, n0);
        lemma_units_fit_turn(0, (MAX_POLLS * MAX_DATAGRAM) as nat, n0, n0);
    }
    let dl = u.deadline();
    if let Some(t) = dl {
        if t <= now {
            let ghost p0 = pool@;
            let (c, Ghost(tc), Ghost(vs)) = u.on_timer(now, pool, Tracked(b));
            let ghost v3 = u.view();
            let ghost ran = unit_ok(v2, Unit::Timer { now, rnd: rand_of(pool@) }, vs[0]);
            let ghost u3 = if ran {
                Unit::Timer { now, rnd: rand_of(pool@) }
            } else {
                Unit::Deferred { pool: p0 }
            };
            let ghost mut rt = Seq::<SpecServer>::empty();
            let ghost mut ut = Seq::<Unit>::empty();
            proof {
                if ran {
                    lemma_unit_preserves_timer(v2, run@, units@, now, rand_of(pool@), vs[0]);
                } else {
                    lemma_unit_preserves_deferred(v2, run@, units@, p0, vs[0]);
                }
                let (a, z) = lemma_unit_preserves_tail(run@.push(vs[0]), units@.push(u3), tc, vs);
                lemma_told_trans(v2, vs[0], v3);
                rt = a;
                ut = z;
            }
            return (c, held, Ghost(rt), Ghost(ut), Ghost(0));
        }
    }
    if u.has_backlog() {
        let ghost p0 = pool@;
        let (c, Ghost(tc), Ghost(vs)) = u.pump(now, pool, Tracked(b));
        let ghost v3 = u.view();
        let ghost ran = unit_ok(v2, Unit::Pump { now, rnd: rand_of(pool@) }, vs[0]);
        let ghost u3 = if ran {
            Unit::Pump { now, rnd: rand_of(pool@) }
        } else {
            Unit::Deferred { pool: p0 }
        };
        let ghost mut rt = Seq::<SpecServer>::empty();
        let ghost mut ut = Seq::<Unit>::empty();
        proof {
            if ran {
                lemma_unit_preserves_pump(v2, run@, units@, now, rand_of(pool@), vs[0]);
            } else {
                lemma_unit_preserves_deferred(v2, run@, units@, p0, vs[0]);
            }
            let (a, z) = lemma_unit_preserves_tail(run@.push(vs[0]), units@.push(u3), tc, vs);
            lemma_told_trans(v2, vs[0], v3);
            rt = a;
            ut = z;
        }
        return (c, held, Ghost(rt), Ghost(ut), Ghost(0));
    }
    match held {
        Some((len, from)) => {
            let d = slice_subrange(array_as_slice(rx), 0, len);
            proof {
                lemma_x_turn_max(d@.len() as nat, (MAX_POLLS * MAX_DATAGRAM) as nat, n0);
                lemma_units_fit_turn(d@.len() as nat, (MAX_POLLS * MAX_DATAGRAM) as nat, n0, n0);
            }
            let ghost p0 = pool@;
            let (t, Ghost(tc), Ghost(vs)) = u.on_datagram(d, from, now, pool, io, Tracked(b));
            let ghost v3 = u.view();
            let ghost ran = dispatch_ok(v2, d@, from, now, rand_of(pool@), vs[0]);
            let ghost u3 = if ran {
                Unit::Datagram { d: d@, from, now, rnd: rand_of(pool@) }
            } else {
                Unit::Dropped { d: d@, from, now, pool: p0 }
            };
            let ghost mut rt = Seq::<SpecServer>::empty();
            let ghost mut ut = Seq::<Unit>::empty();
            proof {
                if ran {
                    lemma_unit_preserves_datagram(v2, run@, units@, d@, from, now, rand_of(pool@), vs[0]);
                } else {
                    lemma_unit_preserves_dropped(v2, run@, units@, d@, from, now, p0, vs[0]);
                }
                let (a, z) = lemma_unit_preserves_tail(run@.push(vs[0]), units@.push(u3), tc, vs);
                lemma_told_trans(v2, vs[0], v3);
                rt = a;
                ut = z;
                if tallies(old(io).seen(), v2.hist, waiting(held, rx@)) {
                    assert(d@ == rx@.take(len as int));
                    lemma_tally_taken(old(io).seen(), io.seen(), v2.hist, v3.hist, now, from, d@);
                }
            }
            (t, None, Ghost(rt), Ghost(ut), Ghost(d@.len() as nat))
        },
        None => {
            proof {
                lemma_told_refl(v2);
            }
            (None, None, run, units, Ghost(0))
        },
    }
}

/// `transmit` on the slot the unit touched, if any.
fn transmit_touched<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    touched: Option<ConnId>,
    now: u64,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(b).n() >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, old(u).view().size),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().waits == old(io).seen().waits,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(
                final(io).seen(),
                final(u).view().hist,
                w,
            ),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().hist.len() >= old(u).view().hist.len(),
        final(u).view().hist.take(old(u).view().hist.len() as int) == old(u).view().hist,
        all_sent(final(u).view().hist, old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        r.2@ == sent_bytes(
            final(u).view().hist.subrange(old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        ),
        touched matches Some(c) ==> sent_later(old(u).view(), c, now, final(u).view()),
        told_kept(old(u).view(), final(u).view()),
        old(b).n() - final(b).n() <= x_transmit(r.2@, old(u).view().size),
{
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
    }
    match touched {
        Some(slot) => {
            u.transmit(slot, now, io, Tracked(b));
            let ghost v4 = u.view();
            let ghost mut r4 = Seq::<SpecServer>::empty();
            let ghost mut u4 = Seq::<Unit>::empty();
            proof {
                let (a, c) = lemma_unit_preserves_transmit(v3, run@, units@, slot, now, v4);
                lemma_tally_sent(old(io).seen(), io.seen(), v3.hist, v4.hist);
                r4 = a;
                u4 = c;
            }
            (Ghost(r4), Ghost(u4), Ghost(sent_since(v3, v4)))
        },
        None => {
            proof {
                lemma_told_refl(v3);
                assert(v3.hist.take(v3.hist.len() as int) =~= v3.hist);
                assert(v3.hist.subrange(v3.hist.len() as int, v3.hist.len() as int) =~= Seq::<Ev>::empty());
            }
            (run, units, Ghost(0))
        },
    }
}

} // verus!
