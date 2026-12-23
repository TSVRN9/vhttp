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
#[allow(unused_imports)]
use crate::dry::*;
#[allow(unused_imports)]
use crate::fair::*;
#[cfg(verus_keep_ghost)]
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
#[cfg(verus_keep_ghost)]  // a ghost type: erased in a plain build
use quictls::api_spec::qs_view::SpecRand;
use crate::units::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cost::mem_shipped;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::requests::{lemma_rested, rested};
use byteq::budget::{mint, Budget};
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_told;
#[allow(unused_imports)]
use crate::wire::Ask;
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
    /// Whose turn it is when both the backlog and a datagram wait (`fair`): the datagrams', or the backlog's.
    dgrams_next: bool,
    /// The turns so far, as the schedule sees them.
    sched: Ghost<Run>,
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
    /// the clock, so a datagram that arrives while a timer is due waits here (its turns, then at most one backlog step: `fair`).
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
/// one the server still holds for its next turns. And its turns asked the socket when `io` was asked.
pub open spec fn carried<'a, U: Units<'a>, I: Io>(s: Server<'a, U>, io: I) -> bool {
    tallies(io.seen(), s.hist(), s.held_spec()) && asks_of(s.sched().ts) == io.seen().asks && placed(s.sched())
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
        &&& run_at(self.sched@, self.u.view(), self.dgrams_next)
        &&& woven(self.sched@, self.run@)
        &&& all_dry(self.u.view())
        &&& self.held matches Some((len, _)) ==> len <= MAX_RECV
    }

    pub closed spec fn view(&self) -> SpecServer {
        self.u.view()
    }

    pub open spec fn hist(&self) -> Seq<Ev> {
        self.view().hist
    }

    pub open spec fn cfg_spec(&self) -> SpecConfig {
        self.view().cfg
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

    /// It is the datagrams' turn (`fair`).
    pub closed spec fn next_spec(&self) -> bool {
        self.dgrams_next
    }

    /// The turns so far, as the schedule sees them (`fair::run_fair`).
    pub closed spec fn sched(&self) -> Run {
        self.sched@
    }

    /// Builds the server from the operator's bytes and the result of the adapter's DF request (§5.5 item 4), then draws
    /// a random pool whose first 16 bytes key the route table's reset-token index (design §9.4, fill QR-2) and whose next
    /// 32 are the Retry token key (`initial_ok`) and the 16 after those the static key of the stateless reset tokens
    /// (`unmatched_ok`). The history records both:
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
                        && s.cfg_spec().reset_key == p.subrange(48, 64)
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
            // the schedule's run begins here (`crate::fair`)
            r matches Ok(s) ==> s.sched() == run_new(s.view(), s.next_spec()) && run_at(s.sched(), s.view(), s.next_spec()) && sched_real(s.sched(), s.view()),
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
        let mut skey: [u8; 16] = [
            pool[48], pool[49], pool[50], pool[51], pool[52], pool[53], pool[54], pool[55],
            pool[56], pool[57], pool[58], pool[59], pool[60], pool[61], pool[62], pool[63],
        ];
        assert(skey@ =~= pool0.subrange(48, 64));
        let booted = U::boot(args, files, &key, &rkey, &skey, cfg);
        // the pool and the copies of the route, Retry and reset keys are done with (tr-43)
        wipe579(&mut pool);
        wipe16(&mut key);
        wipe32(&mut rkey);
        wipe16(&mut skey);
        assert(pool@ == zeroed(579) && key@ == zeroed(16) && rkey@ == zeroed(32) && skey@ == zeroed(16));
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
                    lemma_just_booted(s2, Ev::Start { cfg: s0.cfg }, e, e2);
                    lemma_sched_new(s2, false);
                    lemma_new_asks(s2, false);
                    lemma_placed_new(s2, false);
                    lemma_rested(s2);
                    lemma_dry_new(s2);
                    lemma_woven_new(s2, false, run0, units0);
                    lemma_tally_boot(Ev::Start { cfg: s0.cfg }, e, pool0);
                }
                Ok(
                    Server {
                        u,
                        cfg: core::marker::PhantomData,
                        last_now: 0,
                        dgrams_next: false,
                        sched: Ghost(run_new(s2, false)),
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
    /// earliest deadline (with a backlog, on the datagrams' turn, ask the socket without waiting); then the clock and a
    /// random pool recorded (the clock read after the wait, so the unit runs at the time it runs:
    /// docs/rca/2026-12-03-turn-clock-before-wait.md); then a due timer's slot step, else a backlog step or the held
    /// datagram, in turns when both wait (`fair`); then `transmit` on the slot the unit touched. No requires: the type
    /// invariant carries `wf` and the run.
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
            // `crate::dry`: it began, and ends, with every connection polled until it had nothing to send
            all_dry(s.view()) && all_dry(r.view()),
            r.now_spec() < u64::MAX && timer_due(s.view(), r.now_spec()) ==> woke_ok(s.view(), r.view()),
            // a turn waits only with no timer due and nothing backlogged, and no later than the earliest timer
            r.hist()[s.hist().len() as int] matches Ev::Clock { slept, .. } && slept_ok(s.view(), slept),
            // `crate::fair`: it waits only with an empty backlog, no request owed an answer and no timer due, and past no timer
            sleep_ok(s.view(), r.sched().ts.last().ask),
            // and never with a datagram held
            s.held_spec().len() > 0 ==> r.sched().ts.last().ask is None,
            // `crate::fair`: the backlog and the datagrams alternate, and over the whole run neither waits for the other
            run_step(s.sched(), r.sched(), timer_due(s.view(), r.now_spec())),
            turn_tied(s.view(), r.view(), r.sched().ts.last()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            socket_asked(r.sched()),
            // a stopping server: no new connection, and who was told or ended stays so
            told_kept(s.view(), r.view()),
            forall|c: ConnId| #[trigger] r.view().slots.contains_key(c) ==> c < MAX_CONNS,
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, sched, used: _, steps, run, units, mut rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
            lemma_explained_held(v0, run@, units@);
            lemma_rested(v0);
        }
        // the wait comes first: the only `recv`, before the clock is read
        let (held, Ghost(slept), Ghost(ask)) = wait_turn(&u, last_now, held, dgrams_next, &mut rx, io);
        let (now, held, dgrams_next2, Ghost(run4), Ghost(units4), Ghost(last), Ghost(used)) = turn_work(
            &mut u,
            last_now,
            &rx,
            held,
            dgrams_next,
            (Ghost(ask), Ghost(slept)),
            io,
            run,
            units,
        );
        let ghost v4 = u.view();
        proof {
            u.lemma_wf();
            lemma_turn_events_prefix(v0.hist, v4.hist, v0.last_now);
            lemma_turn_books(v0, v4, run4, units4, steps@, used, u.mem_len(), u.tables_mem());
        }
        let ghost mut sched2 = sched@;
        proof {
            sched2 = lemma_sched_push(sched@, v0, dgrams_next, last, v4, dgrams_next2);
            lemma_woven_push(sched@, sched2, run@, run4, units4, v4);
            if placed(sched@) && tallies(old(io).seen(), v0.hist, s.held_spec()) {
                lemma_turn_placed(sched@, sched2, timer_due(v0, now), v0, dgrams_next, old(io).seen(), s.held_spec());
            }
        }
        Server { u, cfg, last_now: now, dgrams_next: dgrams_next2, sched: Ghost(sched2), used: Ghost(used), steps: Ghost(steps@.push(used)), run: Ghost(run4), units: Ghost(units4), rx, held }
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
            asks_of(r.sched().ts) == asks_of(s.sched().ts),
            placed(s.sched()) ==> placed(r.sched()),
            server_ok(r.hist(), r.cfg_spec()),
            told_kept(s.view(), r.view()),
            r.mem_len() <= MEM_TOTAL(),
            // T, F and G of the master statement
            accounted(r.hist(), r.cfg_spec()),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
            // `crate::fair`: no turn, and the schedule stands where it stood
            run_aside(s.sched(), r.sched()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            socket_asked(r.sched()),
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, sched, used, steps, run, units, rx, held } = s;
        let ghost v0 = u.view();
        u.stop();
        let ghost v1 = u.view();
        let ghost mut sched2 = sched@;
        proof {
            u.lemma_wf();
            lemma_unit_preserves_observe(v0, run@, units@, Ev::Stop, v1);
            lemma_grew_same(v0.backlog);
            assert(v1.hist.take(v0.hist.len() as int) =~= v0.hist);
            sched2 = lemma_sched_aside(sched@, v0, dgrams_next, v0.backlog, v1);
            lemma_extends_push(run@, v1);
            lemma_explained_held(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_dry_later(v0, v1);
            lemma_rested(v1);
            lemma_woven_push(sched@, sched2, run@, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }), v1);
            if placed(sched@) {
                reveal(run_aside);
                lemma_placed_push(sched@, sched2, v0, dgrams_next);
            }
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
            dgrams_next,
            sched: Ghost(sched2),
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
            all_dry(r.view()),
            // `crate::fair`: no turn; the backlog only grows, so who waits in it waits no longer for this
            run_aside(s.sched(), r.sched()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            socket_asked(r.sched()),
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, sched, used: _, steps, run, units, rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
            lemma_told_refl(v0);
            lemma_explained_server_ok(v0, run@, units@);
            lemma_explained_held(v0, run@, units@);
            lemma_rested(v0);
            lemma_grew_same(v0.backlog);
        }
        let ghost mut sched2 = sched@;
        if !u.stopping() || !u.holds(c) {
            proof {
                assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
                lemma_extends_push(run@, v0);
                sched2 = lemma_aside(sched@, v0, dgrams_next, v0.backlog, v0, run@, run@, units@);
                lemma_accounted(v0, run@, units@);
                lemma_mem_bounded(v0, u.mem_len(), u.tables_mem(), steps@);
            }
            return Server { u, cfg, last_now, dgrams_next, sched: Ghost(sched2), used: Ghost(0), steps, run, units, rx, held };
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
        let (t, Ghost(r3), Ghost(u3)) = part_unit(&mut u, c, end, now, Ghost(run2), Ghost(units2), Tracked(&mut b));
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
            lemma_explained_server_ok(v4, run4, units4);
            lemma_explained_held(v4, run4, units4);
            lemma_dry_turn(v0, v2, t, v3, v4);
            lemma_rested(v4);
            lemma_accounted(v4, run4, units4);
            lemma_x_turn_size(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size);
            let r0 = Res { conns: Seq::empty(), mem: 0, steps: steps@ };
            lemma_cost_turn(v0.hist, v4.hist, v0.last_now, r0, Res { steps: steps@.push(used), ..r0 }, used);
            lemma_mem_bounded(v4, u.mem_len(), u.tables_mem(), steps@.push(used));
        }
        proof {
            lemma_part_events(v0, v2, v3, v4, e1, e2);
            lemma_extends_trans(run@, run2, r3);
            lemma_extends_trans(run@, r3, run4);
            sched2 = lemma_aside(sched@, v0, dgrams_next, v3.backlog, v4, run@, run4, units4);
        }
        Server { u, cfg, last_now: now, dgrams_next, sched: Ghost(sched2), used: Ghost(used), steps: Ghost(steps@.push(used)), run: Ghost(run4), units: Ghost(units4), rx, held }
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

/// The turn's clock read is in the history after its unit.
#[verifier::spinoff_prover]
proof fn lemma_turn_clock(h0: Seq<Ev>, h2: Seq<Ev>, h3: Seq<Ev>, din: nat, e1: Ev, e2: Ev)
    requires
        h2 == h0.push(e1).push(e2),
        e1 is Clock,
        unit_hist(h2, h3, din),
    ensures
        clock_read(h3),
{
    assert(h3.take(h3.len() as int) =~= h3);
    lemma_turn_prefix(h0, h2, h3, h3, din, e1, e2);
    assert(h3[h0.len() as int] is Clock);
}

/// The turn's ask came after the clock reads of the turns before.
#[verifier::spinoff_prover]
proof fn lemma_turn_placed(r: Run, q: Run, due: bool, v0: SpecServer, an: bool, seen: Seen, w: Seq<Came>)
    requires
        run_at(r, v0, an),
        placed(r),
        run_step(r, q, due),
        tallies(seen, v0.hist, w),
        q.ts.last().ask matches Some(a) ==> a.after == seen.reads.len(),
    ensures
        placed(q),
{
    reveal(run_step);
    reveal(tallies);
    lemma_placed_push(r, q, v0, an);
}

/// The master statement's T, F and G at the end of a turn, and `crate::requests`' answer to an empty backlog.
proof fn lemma_turn_books(
    v0: SpecServer,
    v4: SpecServer,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    steps: Seq<nat>,
    used: nat,
    mem: nat,
    tables: nat,
)
    requires
        explained(v4, run4, units4),
        units_inv(v4),
        cost_ok(v0.hist, Res { conns: Seq::empty(), mem: 0, steps }),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        v0.size <= n_max(),
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        crate::theorem::mem_ok(v4),
        v4.slots.dom().finite(),
        mem == slots_mem(v4.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
    ensures
        accounted(v4.hist, v4.cfg),
        cost_ok(v4.hist, Res { conns: Seq::empty(), mem: 0, steps: steps.push(used) }),
        mem_bounded(Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used) }),
        rested(v4),
{
    lemma_accounted(v4, run4, units4);
    lemma_x_turn_size(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size);
    let r0 = Res { conns: Seq::empty(), mem: 0, steps };
    lemma_cost_turn(v0.hist, v4.hist, v0.last_now, r0, Res { steps: steps.push(used), ..r0 }, used);
    lemma_mem_bounded(v4, mem, tables, steps.push(used));
    lemma_explained_held(v4, run4, units4);
    lemma_rested(v4);
}

/// Who was told or ended stays so over a turn, and every connection ends it with nothing to send.
proof fn lemma_turn_kept(v0: SpecServer, v2: SpecServer, touched: Option<ConnId>, v3: SpecServer, v4: SpecServer)
    requires
        told_kept(v0, v2),
        told_kept(v2, v3),
        told_kept(v3, v4),
        all_dry(v0),
        v2.slots == v0.slots,
        v0.last_now <= v2.last_now,
        others_kept(v2, touched, v3),
        v3.last_now == v2.last_now,
        drained(v3, touched, v4),
    ensures
        told_kept(v0, v4),
        all_dry(v4),
{
    lemma_told_trans(v0, v2, v3);
    lemma_told_trans(v0, v3, v4);
    lemma_dry_turn(v0, v2, touched, v3, v4);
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

/// One more aside of the schedule and of the run behind it (`mid`: the ring before its transmit).
#[verifier::spinoff_prover]
proof fn lemma_aside(r: Run, v0: SpecServer, an: bool, mid: Seq<ConnId>, v1: SpecServer, run0: Seq<SpecServer>, run: Seq<SpecServer>, units: Seq<Unit>) -> (q: Run)
    requires
        run_at(r, v0, an),
        woven(r, run0),
        ring_grew(v0.backlog, mid),
        ring_grew(mid, v1.backlog),
        aside_events(v0.hist, v1.hist, v0.last_now, v1.last_now),
        extends(run0, run),
        explained(v1, run, units),
        view_sound(v1),
    ensures
        run_at(q, v1, an),
        run_aside(r, q),
        asks_of(q.ts) == asks_of(r.ts),
        backlog_served(q),
        socket_asked(q),
        woven(q, run),
        sched_real(q, v1),
        placed(r) ==> placed(q),
{
    let q = lemma_sched_aside(r, v0, an, mid, v1);
    lemma_woven_push(r, q, run0, run, units, v1);
    if placed(r) {
        reveal(run_aside);
        lemma_placed_push(r, q, v0, an);
    }
    q
}

/// The events of a step of `Server::part`: the two observations, then the transmit's sends.
proof fn lemma_part_events(v0: SpecServer, v2: SpecServer, v3: SpecServer, v4: SpecServer, e1: Ev, e2: Ev)
    requires
        v2.hist == v0.hist.push(e1).push(e2),
        e1 matches Ev::Clock { now, .. } && now == v4.last_now && now >= v0.last_now,
        e2 is Rand,
        v3.hist == v2.hist,
        v4.hist.len() >= v3.hist.len(),
        v4.hist.take(v3.hist.len() as int) == v3.hist,
        all_sent(v4.hist, v3.hist.len() as int, v4.hist.len() as int),
    ensures
        aside_events(v0.hist, v4.hist, v0.last_now, v4.last_now),
{
    let n = v0.hist.len() as int;
    assert(v4.hist.take(n) =~= v4.hist.take(n + 2).take(n));
    assert(v4.hist.take(n) =~= v0.hist);
    assert(v4.hist[n] == v4.hist.take(n + 2)[n] && v4.hist[n + 1] == v4.hist.take(n + 2)[n + 1]);
}

/// The clock's observation leaves the timers as they are, and a timer due before it is due after it.
proof fn lemma_due_same(v0: SpecServer, v2: SpecServer, last_now: u64, now: u64)
    requires
        v2.timers == v0.timers,
        last_now <= now,
    ensures
        timer_due(v2, now) == timer_due(v0, now),
        timer_due(v0, last_now) ==> timer_due(v0, now),
{
    if timer_due(v0, last_now) {
        let c = choose|c: ConnId| #[trigger] v0.timers.contains_key(c) && v0.timers[c] <= last_now;
        assert(v0.timers.contains_key(c) && v0.timers[c] <= now);
    }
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
/// with a backlog, on the datagrams' turn, `recv` too but without waiting (its deadline is 0, past at any clock read);
/// `r.1`: the wait, as `Ev::Clock` records it; `r.2`: what the socket was asked. Nothing is recorded here:
/// the datagram's `Recv` is the datagram unit's, in the turn that dispatches it, at that turn's clock.
fn wait_turn<'a, U: Units<'a>, I: Io>(
    u: &U,
    last_now: u64,
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    rx: &mut [u8; MAX_RECV],
    io: &mut I,
) -> (r: (Option<(usize, Addr)>, Ghost<Option<Option<u64>>>, Ghost<Option<Ask>>))
    requires
        u.wf(),
        last_now == u.view().last_now,
        rested(u.view()),
        held matches Some((len, _)) ==> len <= MAX_RECV,
    ensures
        r.2@ matches Some(a) ==> a.after == old(io).seen().reads.len(),
        kept(*old(io), *final(io)),
        forall|h: Seq<Ev>| #[trigger]
            tallies(old(io).seen(), h, waiting(held, old(rx)@)) ==> tallies(
                final(io).seen(),
                h,
                waiting(r.0, final(rx)@),
            ),
        r.0 matches Some((len, _)) ==> len <= MAX_RECV,
        slept_ok(u.view(), r.1@),
        !timer_due(u.view(), last_now) && (dgrams_next || u.view().backlog.len() == 0) ==> r.0 is Some || nothing_came(r.2@),
        final(io).seen().asks == old(io).seen().asks + ask_seq(r.2@),
        // it waits only with an empty backlog, no request owed an answer and no timer due, and past no timer
        sleep_ok(u.view(), r.2@),
        held is Some ==> r.2@ is None,
{
    proof {
        reveal(sleep_ok);
        assert(io.seen().asks =~= io.seen().asks + ask_seq(None));
    }
    if held.is_some() {
        return (held, Ghost(None), Ghost(None));
    }
    let dl = u.deadline();
    let due = match dl {
        Some(t) => t <= last_now,
        None => false,
    };
    let backlog = u.has_backlog();
    if due || backlog && !dgrams_next {
        return (None, Ghost(None), Ghost(None));
    }
    // a deadline gone at any clock read: the socket is asked, and nothing is waited for
    let until = if backlog {
        Some(0)
    } else {
        dl
    };
    let r = io.recv(rx, until);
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
        lemma_sleep_ok(u.view(), dl, until, io.seen().asks.last());
        assert(io.seen().asks =~= old(io).seen().asks + ask_seq(Some(io.seen().asks.last())));
    }
    let ghost ask = Some(io.seen().asks.last());
    let ghost slept = if backlog {
        None
    } else {
        Some(dl)
    };
    (r, Ghost(slept), Ghost(ask))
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
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(
                final(io).seen(),
                final(u).view().hist,
                w,
            ),
        final(u).wf(),
        explained(final(u).view(), r.2@, r.3@),
        extends(run@, r.2@),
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
        lemma_extends_push(run@, v1);
        lemma_extends_push(run@.push(v1), v2);
        lemma_extends_trans(run@, run@.push(v1), run@.push(v1).push(v2));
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

/// `Server::part`'s unit: `Units::part` and the shell's calls on the slot after it, explained, with budget left for the
/// `transmit` that follows.
fn part_unit<'a, U: Units<'a>>(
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
        explained(old(u).view(), run@, units@),
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        old(b).n() == X_TURN(),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        extends(run@, r.1@),
        final(u).view().stop,
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        told_kept(old(u).view(), final(u).view()),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        final(u).view().slots.contains_key(c) ==> qs_told(final(u).view().slots[c].q) && (end ==> !conn_open(
            final(u).view().slots[c].q,
        )),
        final(u).view().size <= old(u).view().size + size_step(),
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
        others_kept(old(u).view(), r.0, final(u).view()),
        r.0 matches Some(t) ==> final(u).view().slots.contains_key(t),
        final(b).n() >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, final(u).view().size),
{
    let ghost v0 = u.view();
    proof {
        u.lemma_wf();
        lemma_step_room(u, 0);
    }
    let (t, Ghost(tc), Ghost(vs)) = u.part(c, end, now, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut r3 = Seq::<SpecServer>::empty();
    let ghost mut u3 = Seq::<Unit>::empty();
    proof {
        u.lemma_wf();
        lemma_others_kept(v0, tc, t, v3);
        let (x, z) = lemma_part_run(v0, run@, units@, c, end, now, tc, vs);
        r3 = x;
        u3 = z;
        lemma_transmit_budget(v0, v3, 0, b.n());
        reveal(told_kept);
    }
    (t, Ghost(r3), Ghost(u3))
}

/// A fresh turn's budget covers its unit.
proof fn lemma_unit_budget(v: SpecServer, din: nat)
    requires
        units_inv(v),
        din <= MAX_RECV,
    ensures
        x_datagram(din, v.size) <= X_TURN(),
        x_timer(v.size) <= x_datagram(0, v.size) <= X_TURN(),
        x_pump(v.size) <= x_datagram(0, v.size),
{
    let out = (MAX_POLLS * MAX_DATAGRAM) as nat;
    lemma_x_turn_max(din, out, v.size);
    lemma_units_fit_turn(din, out, v.size, v.size);
    lemma_x_turn_max(0, out, v.size);
    lemma_units_fit_turn(0, out, v.size, v.size);
}

/// The same for `u`'s own size, and nothing else of `Units::lemma_wf`.
proof fn lemma_step_room<'a, U: Units<'a>>(u: &U, din: nat)
    requires
        u.wf(),
        din <= MAX_RECV,
    ensures
        u.size() == u.view().size,
        x_datagram(din, u.view().size) <= X_TURN(),
        x_timer(u.view().size) <= x_datagram(0, u.view().size) <= X_TURN(),
        x_pump(u.view().size) <= x_datagram(0, u.view().size),
{
    u.lemma_wf();
    lemma_unit_budget(u.view(), din);
}

/// What the unit left of a turn's budget covers the transmit.
proof fn lemma_transmit_budget(v0: SpecServer, v3: SpecServer, din: nat, b3: nat)
    requires
        units_inv(v0),
        din <= MAX_RECV,
        v3.size <= v0.size + size_step(),
        X_TURN() - b3 <= x_datagram(din, v0.size),
    ensures
        b3 >= x_transmit((MAX_POLLS * MAX_DATAGRAM) as nat, v3.size),
{
    let out = (MAX_POLLS * MAX_DATAGRAM) as nat;
    lemma_x_turn_max(din, out, v0.size);
    lemma_units_fit_turn(din, out, v0.size, v3.size);
}

/// A timer unit's run and history, its slot tail included.
#[verifier::spinoff_prover]
proof fn lemma_timer_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, rnd: SpecRand, p0: Seq<u8>, c: ConnId, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Timer { now, rnd }, vs[0]) && rnd_drawn(v.hist, rnd) || unit_ok(v, Unit::Deferred { pool: p0 }, vs[0]),
        now == v.last_now,
        clock_read(v.hist),
        pool_drawn(v.hist, p0),
        slot_tail(c, vs),
    ensures
        explained(vs.last(), r.0, r.1),
        extends(run, r.0),
        told_kept(v, vs.last()),
        vs.last().hist == v.hist,
{
    let r = if unit_ok(v, Unit::Timer { now, rnd }, vs[0]) && rnd_drawn(v.hist, rnd) {
        lemma_unit_preserves_timer(v, run, units, now, rnd, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Timer { now, rnd }), c, vs)
    } else {
        lemma_unit_preserves_deferred(v, run, units, p0, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Deferred { pool: p0 }), c, vs)
    };
    lemma_told_trans(v, vs[0], vs.last());
    lemma_extends_push(run, vs[0]);
    lemma_extends_trans(run, run.push(vs[0]), r.0);
    r
}

/// The same for a stopping server's step on `c`.
#[verifier::spinoff_prover]
proof fn lemma_part_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, end: bool, now: u64, tc: ConnId, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Part { c, end, now }, vs[0]),
        slot_tail(tc, vs),
        now == v.last_now,
        clock_read(v.hist),
    ensures
        explained(vs.last(), r.0, r.1),
        extends(run, r.0),
        told_kept(v, vs.last()),
        told_kept(v, vs[0]),
        told_kept(vs[0], vs.last()),
        vs.last().hist == vs[0].hist,
{
    lemma_unit_preserves_part(v, run, units, c, end, now, vs[0]);
    let r = lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Part { c, end, now }), tc, vs);
    lemma_told_trans(v, vs[0], vs.last());
    lemma_extends_push(run, vs[0]);
    lemma_extends_trans(run, run.push(vs[0]), r.0);
    r
}

/// The same for a backlog step.
#[verifier::spinoff_prover]
proof fn lemma_pump_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, rnd: SpecRand, p0: Seq<u8>, c: ConnId, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        unit_ok(v, Unit::Pump { now, rnd }, vs[0]) && rnd_drawn(v.hist, rnd) || unit_ok(v, Unit::Deferred { pool: p0 }, vs[0]),
        now == v.last_now,
        clock_read(v.hist),
        pool_drawn(v.hist, p0),
        slot_tail(c, vs),
    ensures
        explained(vs.last(), r.0, r.1),
        extends(run, r.0),
        told_kept(v, vs.last()),
        vs.last().hist == v.hist,
{
    let r = if unit_ok(v, Unit::Pump { now, rnd }, vs[0]) && rnd_drawn(v.hist, rnd) {
        lemma_unit_preserves_pump(v, run, units, now, rnd, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Pump { now, rnd }), c, vs)
    } else {
        lemma_unit_preserves_deferred(v, run, units, p0, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Deferred { pool: p0 }), c, vs)
    };
    lemma_told_trans(v, vs[0], vs.last());
    lemma_extends_push(run, vs[0]);
    lemma_extends_trans(run, run.push(vs[0]), r.0);
    r
}

/// The same for a datagram.
#[verifier::spinoff_prover]
proof fn lemma_dgram_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, p0: Seq<u8>, c: ConnId, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        dispatch_ok(v, d, from, now, rnd, vs[0]) && rnd_drawn(v.hist, rnd) || unit_ok(v, Unit::Dropped { d, from, now, pool: p0 }, vs[0]),
        now == v.last_now,
        clock_read(v.hist),
        pool_drawn(v.hist, p0),
        last_drawn(v.hist, rnd),
        slot_tail(c, vs),
        d.len() <= MAX_RECV,
        admitted_ok(v, vs[0]),
    ensures
        explained(vs.last(), r.0, r.1),
        extends(run, r.0),
        told_kept(v, vs.last()),
        unit_hist(v.hist, vs.last().hist, d.len()),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, vs.last().hist),
{
    let r = if dispatch_ok(v, d, from, now, rnd, vs[0]) && rnd_drawn(v.hist, rnd) {
        lemma_unit_preserves_datagram(v, run, units, d, from, now, rnd, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Datagram { d, from, now, rnd }), c, vs)
    } else {
        lemma_unit_preserves_dropped(v, run, units, d, from, now, p0, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Dropped { d, from, now, pool: p0 }), c, vs)
    };
    lemma_told_trans(v, vs[0], vs.last());
    lemma_extends_push(run, vs[0]);
    lemma_extends_trans(run, run.push(vs[0]), r.0);
    r
}

/// A due timer's slot step.
#[verifier::spinoff_prover]
fn timer_step<'a, U: Units<'a>>(
    u: &mut U,
    now: u64,
    pool: &mut [u8; RAND_POOL],
    dgrams_next: Ghost<bool>,
    ask: Ghost<Option<Ask>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        pool_drawn(old(u).view().hist, old(pool)@),
        old(b).n() == X_TURN(),
        timer_due(old(u).view(), now),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        extends(run@, r.1@),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        now < u64::MAX ==> timer_ran(old(u).view(), now, r.0, final(u).view()) || starved(old(pool)@, old(u).view().route, None),
        turn_fair(old(u).view().backlog, dgrams_next@, true, r.3@, final(u).view().backlog, dgrams_next@),
        r.3@.mid == final(u).view().backlog,
        r.3@.ask == ask@,
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        others_kept(old(u).view(), r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, 0),
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
{
    let ghost v2 = u.view();
    proof {
        lemma_step_room(u, 0);
    }
    let ghost p0 = pool@;
    let (c, Ghost(tc), Ghost(vs)) = u.on_timer(now, pool, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    proof {
        let (a, z) = lemma_timer_run(v2, run@, units@, now, rand_of(pool@), p0, tc, vs);
        rt = a;
        ut = z;
    }
    let ghost tn = turn_of_unit(Src::Timer, true, tc, v3.backlog, ask@);
    proof {
        lemma_others_kept(v2, tc, c, v3);
        lemma_unit_fair(v2.backlog, dgrams_next@, true, false, ask@, Src::Timer, true, tc, v3.backlog);
        lemma_unit_tied(v2, now, p0, rand_of(pool@), Src::Timer, true, (c, Ghost(tc), Ghost(vs)), v3, ask@);
    }
    (c, Ghost(rt), Ghost(ut), Ghost(tn))
}

/// A backlog step (`held`: a datagram waits too).
#[verifier::spinoff_prover]
fn backlog_step<'a, U: Units<'a>>(
    u: &mut U,
    now: u64,
    pool: &mut [u8; RAND_POOL],
    Ghost(held): Ghost<bool>,
    dgrams_next: Ghost<bool>,
    ask: Ghost<Option<Ask>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        pool_drawn(old(u).view().hist, old(pool)@),
        old(b).n() == X_TURN(),
        old(u).view().backlog.len() > 0,
        !(dgrams_next@ && held),
        dgrams_next@ ==> nothing_came(ask@),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        extends(run@, r.1@),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        turn_fair(old(u).view().backlog, dgrams_next@, false, r.3@, final(u).view().backlog, true),
        r.3@.mid == final(u).view().backlog,
        r.3@.ask == ask@,
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        others_kept(old(u).view(), r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, 0),
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
{
    let ghost v2 = u.view();
    proof {
        lemma_step_room(u, 0);
    }
    let ghost p0 = pool@;
    let (c, Ghost(tc), Ghost(vs)) = u.pump(now, pool, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    proof {
        let (a, z) = lemma_pump_run(v2, run@, units@, now, rand_of(pool@), p0, tc, vs);
        rt = a;
        ut = z;
    }
    let ghost ran = head_pumped(v2, now, rand_of(pool@), tc, vs[0]) && ring_popped(v2.backlog, v3.backlog, tc);
    let ghost tn = turn_of_unit(Src::Backlog, ran, tc, v3.backlog, ask@);
    proof {
        lemma_others_kept(v2, tc, c, v3);
        lemma_unit_fair(v2.backlog, dgrams_next@, false, held, ask@, Src::Backlog, ran, tc, v3.backlog);
        lemma_unit_tied(v2, now, p0, rand_of(pool@), Src::Backlog, ran, (c, Ghost(tc), Ghost(vs)), v3, ask@);
    }
    (c, Ghost(rt), Ghost(ut), Ghost(tn))
}

/// The held datagram.
#[verifier::spinoff_prover]
fn datagram_step<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut [u8; RAND_POOL],
    rx: &[u8; MAX_RECV],
    len: usize,
    from: Addr,
    io: &mut I,
    dgrams_next: Ghost<bool>,
    ask: Ghost<Option<Ask>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        pool_drawn(old(u).view().hist, old(pool)@),
        old(b).n() == X_TURN(),
        len <= MAX_RECV,
        dgrams_next@ || old(u).view().backlog.len() == 0,
        // The turn's draw is the last thing done.
        old(u).view().hist.len() > 0 && old(u).view().hist.last() == (Ev::Rand { bytes: old(pool)@ }),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        extends(run@, r.1@),
        told_kept(old(u).view(), final(u).view()),
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(Some((len, from)), rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            Seq::empty(),
        ),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        turn_fair(old(u).view().backlog, dgrams_next@, false, r.3@, final(u).view().backlog, false),
        r.3@.mid == final(u).view().backlog,
        r.3@.ask == ask@,
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        others_kept(old(u).view(), r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, len as nat),
        old(b).n() - final(b).n() <= x_datagram(len as nat, old(u).view().size),
{
    let ghost v2 = u.view();
    let d = slice_subrange(array_as_slice(rx), 0, len);
    proof {
        lemma_step_room(u, len as nat);
    }
    let ghost p0 = pool@;
    let (t, Ghost(tc), Ghost(vs)) = u.on_datagram(d, from, now, pool, io, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    proof {
        lemma_last_drawn(v2.hist, p0, pool@);
        let (a, z) = lemma_dgram_run(v2, run@, units@, d@, from, now, rand_of(pool@), p0, tc, vs);
        rt = a;
        ut = z;
        if tallies(old(io).seen(), v2.hist, waiting(Some((len, from)), rx@)) {
            assert(d@ == rx@.take(len as int));
            lemma_tally_taken(old(io).seen(), io.seen(), v2.hist, v3.hist, now, from, d@);
        }
    }
    let ghost tn = turn_of_unit(Src::Datagram, true, tc, v3.backlog, ask@);
    proof {
        lemma_others_kept(v2, tc, t, v3);
        lemma_unit_fair(v2.backlog, dgrams_next@, false, true, ask@, Src::Datagram, true, tc, v3.backlog);
        assert(unit_tied(v2, now, p0, tn, t, v3)) by {
            reveal(unit_tied);
            assert(dispatch_hist(v2.hist, Ev::Recv { now, from, bytes: d@ }, v3.hist));
        }
    }
    (t, Ghost(rt), Ghost(ut), Ghost(tn))
}

/// The unit: a due timer's slot step, else a backlog step or the held datagram, whose turn it is when both wait. `r.0` is
/// the slot it touched, `r.1` what stays held, `r.4` the bytes it received, `r.5` whose turn is next, `r.6` the turn.
#[verifier::spinoff_prover]
fn one_unit<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut [u8; RAND_POOL],
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    Ghost(ask): Ghost<Option<Ask>>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (
    Option<ConnId>,
    Option<(usize, Addr)>,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
    Ghost<nat>,
    bool,
    Ghost<Turn>,
))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        old(u).view().hist.len() > 0 && old(u).view().hist.last() == (Ev::Rand { bytes: old(pool)@ }),
        explained(old(u).view(), run@, units@),
        now == old(u).view().last_now,
        clock_read(old(u).view().hist),
        pool_drawn(old(u).view().hist, old(pool)@),
        old(b).n() == X_TURN(),
        !timer_due(old(u).view(), now) && (dgrams_next || old(u).view().backlog.len() == 0) ==> held is Some || nothing_came(ask),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.1, rx@),
        ),
        final(u).wf(),
        explained(final(u).view(), r.2@, r.3@),
        extends(run@, r.2@),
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
        turn_fair(
            old(u).view().backlog,
            dgrams_next,
            timer_due(old(u).view(), now),
            r.6@,
            final(u).view().backlog,
            r.5,
        ),
        r.6@.mid == final(u).view().backlog,
        r.6@.ask == ask,
        unit_tied(old(u).view(), now, old(pool)@, r.6@, r.0, final(u).view()),
        others_kept(old(u).view(), r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, r.4@),
        r.4@ <= MAX_RECV,
        told_kept(old(u).view(), final(u).view()),
        old(b).n() - final(b).n() <= x_datagram(r.4@, old(u).view().size),
{
    let ghost v2 = u.view();
    proof {
        u.lemma_wf();
    }
    let dl = u.deadline();
    if let Some(t) = dl {
        if t <= now {
            let (c, rt, ut, tn) = timer_step(u, now, pool, Ghost(dgrams_next), Ghost(ask), run, units, Tracked(b));
            return (c, held, rt, ut, Ghost(0), dgrams_next, tn);
        }
    }
    assert(!timer_due(v2, now));
    if u.has_backlog() && !(dgrams_next && held.is_some()) {
        let (c, rt, ut, tn) = backlog_step(
            u,
            now,
            pool,
            Ghost(held is Some),
            Ghost(dgrams_next),
            Ghost(ask),
            run,
            units,
            Tracked(b),
        );
        return (c, held, rt, ut, Ghost(0), true, tn);
    }
    match held {
        Some((len, from)) => {
            let (t, rt, ut, tn) = datagram_step(
                u,
                now,
                pool,
                rx,
                len,
                from,
                io,
                Ghost(dgrams_next),
                Ghost(ask),
                run,
                units,
                Tracked(b),
            );
            (t, None, rt, ut, Ghost(len as nat), false, tn)
        },
        None => {
            let ghost tn = turn_of_unit(Src::Nothing, true, 0, v2.backlog, ask);
            proof {
                lemma_others_same(v2, v2);
                lemma_told_refl(v2);
                lemma_extends_push(run@, v2);
                lemma_grew_same(v2.backlog);
                lemma_unit_fair(v2.backlog, dgrams_next, false, false, ask, Src::Nothing, true, 0, v2.backlog);
                reveal(unit_tied);
            }
            (None, None, run, units, Ghost(0), dgrams_next, Ghost(tn))
        },
    }
}

/// A turn after its wait: the clock and the pool recorded, one unit of work, and the sends of the slot it touched. What it
/// ensures is over the turn as a whole. `r.0`: its clock; `r.1`: what stays held; `r.2`: whose turn is next; `r.5`: the turn;
/// `r.6`: what it spent.
#[verifier::spinoff_prover]
fn turn_work<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    last_now: u64,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    asked: (Ghost<Option<Ask>>, Ghost<Option<Option<u64>>>),
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
) -> (r: (u64, Option<(usize, Addr)>, bool, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>, Ghost<nat>))
    requires
        old(u).wf(),
        last_now == old(u).view().last_now,
        explained(old(u).view(), run@, units@),
        all_dry(old(u).view()),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        !timer_due(old(u).view(), last_now) && (dgrams_next || old(u).view().backlog.len() == 0) ==> held is Some
            || nothing_came(asked.0@),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.1, rx@),
        ),
        final(u).wf(),
        explained(final(u).view(), r.3@, r.4@),
        extends(run@, r.3@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == r.0,
        r.1 matches Some((len, _)) ==> len <= MAX_RECV,
        server_ok(final(u).view().hist, final(u).view().cfg),
        turn_events_ok(old(u).view().hist, final(u).view().hist, last_now),
        final(u).view().hist[old(u).view().hist.len() as int] matches Ev::Clock { slept, .. } && slept == asked.1@,
        turn_tied(old(u).view(), final(u).view(), r.5@),
        turn_fair(old(u).view().backlog, dgrams_next, timer_due(old(u).view(), r.0), r.5@, r.5@.mid, r.2),
        ring_grew(r.5@.mid, final(u).view().backlog),
        r.5@.ask == asked.0@,
        r.0 < u64::MAX && timer_due(old(u).view(), r.0) ==> woke_ok(old(u).view(), final(u).view()),
        told_kept(old(u).view(), final(u).view()),
        all_dry(final(u).view()),
        r.6@ <= x_turn(
            turn_in(old(u).view().hist, final(u).view().hist),
            turn_out(old(u).view().hist, final(u).view().hist),
            old(u).view().size,
        ),
        r.6@ <= X_TURN(),
{
    let ghost v0 = u.view();
    proof {
        u.lemma_wf();
    }
    let Tracked(mut b) = mint(Ghost(X_TURN()));
    let (Ghost(ask), slept) = asked;
    let (now, mut pool, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2)) = observe(u, last_now, io, slept, run, units);
    let ghost v2 = u.view();
    assert(clock_read(v2.hist)) by {
        assert(v2.hist[v0.hist.len() as int] is Clock);
    }
    let ghost p0 = pool@;
    proof {
        lemma_due_same(v0, v2, last_now, now);
    }
    let (touched, held, Ghost(run3), Ghost(units3), Ghost(din), dgrams_next2, Ghost(last)) = one_unit(
        u,
        now,
        &mut pool,
        rx,
        held,
        dgrams_next,
        Ghost(ask),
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
        lemma_transmit_budget(v0, v3, din, b3);
        lemma_turn_clock(v0.hist, v2.hist, v3.hist, din, e1, e2);
    }
    let (Ghost(run4), Ghost(units4), Ghost(tout)) = transmit_touched(u, touched, now, io, Ghost(run3), Ghost(units3), Tracked(&mut b));
    let ghost v4 = u.view();
    let ghost used: nat = if X_TURN() >= b.n() {
        (X_TURN() - b.n()) as nat
    } else {
        0
    };
    proof {
        lemma_turn_preserves(v0, v2, v3, v4, run4, units4, din, tout, e1, e2, b3, b.n());
        lemma_turn_kept(v0, v2, touched, v3, v4);
        if now < u64::MAX && timer_due(v0, now) {
            lemma_turn_woke(v0, v2, v3, v4, din, e1, e2, now, touched);
        }
        lemma_turn_tied(v0, v2, v3, v4, e1, e2, now, p0, last, touched);
        lemma_extends_trans(run@, run2, run3);
        lemma_extends_trans(run@, run3, run4);
    }
    (now, held, dgrams_next2, Ghost(run4), Ghost(units4), Ghost(last), Ghost(used))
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
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(
                final(io).seen(),
                final(u).view().hist,
                w,
            ),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        extends(run@, r.0@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().hist.len() >= old(u).view().hist.len(),
        final(u).view().hist.take(old(u).view().hist.len() as int) == old(u).view().hist,
        all_sent(final(u).view().hist, old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        r.2@ == sent_bytes(
            final(u).view().hist.subrange(old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        ),
        drained(old(u).view(), touched, final(u).view()),
        touched matches Some(c) ==> sent_later(old(u).view(), c, now, final(u).view()),
        told_kept(old(u).view(), final(u).view()),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        match touched {
            Some(c) => sent_ok(old(u).view(), c, now, final(u).view()),
            None => final(u).view() == old(u).view(),
        },
        old(b).n() - final(b).n() <= x_transmit(r.2@, old(u).view().size),
{
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        reveal(drained);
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
                lemma_extends_push(run@, v3);
                lemma_grew_same(v3.backlog);
                assert(v3.hist.take(v3.hist.len() as int) =~= v3.hist);
                assert(v3.hist.subrange(v3.hist.len() as int, v3.hist.len() as int) =~= Seq::<Ev>::empty());
            }
            (run, units, Ghost(0))
        },
    }
}

} // verus!
