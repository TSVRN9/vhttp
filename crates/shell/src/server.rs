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
use crate::fair::*;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::{Io, Pool, OPEN_LEN, RAND_POOL};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, args::files_of, config_of};
use loader::load::LoadErr;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::assembly::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::master::{cost_ok, df_asked, held_for, key_drawn, master, mem_bounded, params_ok, peak_ok};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::sized;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[cfg(verus_keep_ghost)]
use crate::outs::accounted;
#[cfg(verus_keep_ghost)]
use crate::peak::*;
#[cfg(verus_keep_ghost)]
use crate::story::*;
#[allow(unused_imports)]
use crate::wrote::Led;
#[cfg(verus_keep_ghost)]
use crate::tp_ids::{params_plain, params_wide};
#[allow(unused_imports)]
use crate::master::Res;
#[cfg(verus_keep_ghost)]
use crate::master_proof::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::draws::*;
use quictls::api_spec::qs_view::SpecRand;
use crate::units::*;
use crate::units_g::draw::{again, ahead, clash};
#[cfg(verus_keep_ghost)]
use crate::units_g::costs::x_drain;
#[cfg(verus_keep_ghost)]
use crate::units_g::transmit::drain_ok;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::flushed::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cost::mem_shipped;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::settled::{clocked_ok, lemma_clocked};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::*;
#[cfg(verus_keep_ghost)]
use crate::served_paths::may_send;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::requests::{lemma_rested, rested};
use byteq::budget::{mint, Budget};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::Live;
#[cfg(verus_keep_ghost)]
use crate::host::MAX_FILE;
#[allow(unused_imports)]
use quic::conn::{MAX_POLL_DGRAMS, RAND_LEN};
#[allow(unused_imports)]
use quic::datagram::MAX_DATAGRAM;
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quic::route::{find_key, SpecTable};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_told;
#[allow(unused_imports)]
use crate::wire::Ask;
#[cfg(verus_keep_ghost)]
use crate::wire::*;
pub use tls::config::ServerConfig;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::dropped::{ended_dropped, ended_ok, half_left, left_kept, lemma_ended_ok, lemma_half_left_on, none_new, pump_less, slots_sound};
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
    /// The slot whose timer the next turn looks at first (`fair::slot_at`): each in its turn, so that no due timer waits behind
    /// others for ever.
    timer_at: u64,
    /// The turns so far, as the schedule sees them.
    sched: Ghost<Run>,
    /// The units ticked in the last turn (T8's Verus half).
    used: Ghost<nat>,
    /// The steps of every turn so far (`master::cost_ok`).
    steps: Ghost<Seq<nat>>,
    /// The bytes every turn so far asked of the allocator (`master::peak_ok`).
    asked: Ghost<Seq<nat>>,
    /// The most bytes the start held at any moment (`mem_ask::BOOT_MEM`).
    boot: Ghost<nat>,
    /// The run explaining the history (`server_ok`'s witness), ending at the current view (`compose::explained`).
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    /// The lives of its connections (`story`), and where each drew what it sent: the run's own (`story::led_ok`, `exact::led_of`).
    led: Ghost<Led>,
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
        &&& led_ok(self.run@, self.units@, self.led@)
        &&& cost_ok(self.u.view().hist, Res { conns: Seq::empty(), mem: 0, steps: self.steps@, asked: Seq::empty(), boot: 0 })
        &&& U::capped()
        &&& peak_ok(self.u.view().hist, self.asked@)
        &&& self.boot@ <= BOOT_MEM()
        &&& run_at(self.sched@, self.u.view(), self.dgrams_next)
        &&& self.timer_at == slot_at(self.sched@.ts)
        &&& woven(self.sched@, self.run@, self.units@)
        &&& flushed(self.run@, self.units@, self.run@.len() - 1)
        // RFC 9000 §10.3.1: every connection a datagram left due was told of it
        &&& crate::told_token::all_told(self.run@, self.units@)
        &&& self.held matches Some((len, _)) ==> len <= MAX_RECV
        &&& key_drawn(self.u.view().hist, self.u.view().cfg)
        &&& df_asked(self.u.view().hist)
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
    /// and the bytes it asked for (`master::Res`).
    pub closed spec fn res(&self) -> Res {
        Res { conns: slot_bytes(self.u.view().slots), mem: self.u.mem_len(), steps: self.steps@, asked: self.asked@, boot: self.boot@ }
    }

    /// The units ticked in the last turn.
    pub closed spec fn last_used(&self) -> nat {
        self.used@
    }

    /// It is the datagrams' turn (`fair`).
    pub closed spec fn next_spec(&self) -> bool {
        self.dgrams_next
    }

    /// The run and the lives so far: the server's own account, which each turn goes on with.
    pub closed spec fn story(&self) -> Story {
        Story { run: self.run@, units: self.units@, ls: self.led@.0.ls }
    }

    /// The turns so far, as the schedule sees them (`fair::run_fair`).
    pub closed spec fn sched(&self) -> Run {
        self.sched@
    }

    /// Builds the server from the operator's bytes and the result of the adapter's DF request (§5.5 item 4), then draws
    /// a random pool whose first 16 secret bytes key the route table's reset token index (design §9.4, fill QR-2) and whose next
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
        cert: &[u8],
        key: &[u8],
        df: bool,
        io: &mut I,
        cfg: &'a mut Option<ServerConfig>,
        Tracked(lv): Tracked<&mut Live>,
    ) -> (r: Result<Self, Option<LoadErr>>)
        requires
            // the files as `host::start` read them, on the meter that counted their buffers
            cert@.len() <= MAX_FILE && key@.len() <= MAX_FILE,
            old(lv).live() <= 2 * MAX_FILE && old(lv).peak() <= 2 * MAX_FILE,
            U::laid(),
            // what the compiler answers (`sizes_ok`, asked by `host::serve_keyed`): the caps of a turn's bytes rest on it
            sized(),
        ensures
            r matches Ok(s) ==> {
                &&& exists|p: Seq<u8>|
                    s.hist() == seq![Ev::Start { cfg: s.cfg_spec() }, Ev::DfRequested { ok: true }, Ev::Rand { bytes: p }]
                        && s.cfg_spec().retry_key == p.subrange(OPEN_LEN + 16, OPEN_LEN + 48)
                        && s.cfg_spec().reset_key == p.subrange(OPEN_LEN + 48, OPEN_LEN + 64)
                &&& server_ok(s.hist(), s.cfg_spec())
                &&& s.mem_len() <= MEM_TOTAL()
                &&& mem_shipped(s.view(), s.mem_len())
                &&& s.last_used() == 0
                // T, F and G of the master statement (`crate::master`)
                &&& accounted(s.hist(), s.cfg_spec())
                &&& accounted_by(s.hist(), s.cfg_spec(), s.story()) && s.story().run.last() == s.view()
                &&& mem_bounded(s.res())
                &&& params_ok(s.cfg_spec()) && params_plain(s.cfg_spec()) && params_wide(s.cfg_spec())
                &&& key_drawn(s.hist(), s.cfg_spec())
                &&& df_asked(s.hist())
                &&& cost_ok(s.hist(), s.res())
                &&& peak_ok(s.hist(), s.res().asked)
                &&& s.res().boot == final(lv).peak()
                // the master statement itself
                &&& master(s.hist(), s.cfg_spec(), s.story().whole(), s.res())
                &&& timers_armed(s.view())
                &&& s.cfg_spec().chains == config_of(
                    args@.map_values(|v: Vec<u8>| v@),
                    files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@),
                )->Some_0.chains
            },
            // it runs exactly when the loader takes the bytes; a refusal is the loader's, with its reason, or is for the DF bit
            r is Ok ==> df && config_of(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@)) is Some,
            r matches Err(e) ==> match e {
                Some(e) => allowed_load_err(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@), e),
                None => !df,
            },
            // booted or refused, the start held no more than this at any moment
            final(lv).peak() <= BOOT_MEM(),
            // the process behind `io` is still the one that began
            kept(*old(io), *final(io)),
            // the schedule's run begins here (`crate::fair`)
            r matches Ok(s) ==> s.sched() == run_new(s.view(), s.next_spec()) && run_at(s.sched(), s.view(), s.next_spec()) && sched_real(s.sched(), s.view()),
            // and one draw was made, nothing else done yet
            r matches Ok(s) ==> (old(io).seen() == Seen::none() ==> carried(s, *final(io))),
    {
        proof {
            lemma_boot_mem(cert@.len(), key@.len());
        }
        if !df {
            return Err(None);
        }
        // the route, Retry and reset keys: here alone, lent to who fills them and to who uses and zeroes them
        let mut sip = [0u8; 16];
        let mut rkey = [0u8; 32];
        let mut skey = [0u8; 16];
        let Ghost(pool0) = boot_keys(io, &mut sip, &mut rkey, &mut skey);
        let booted = boot_units::<U>(args, cert, key, &mut sip, &mut rkey, &mut skey, cfg, Tracked(lv));
        match booted {
            Err(e) => Err(Some(e)),
            Ok(u) => {
                let mut u = u;
                proof {
                    // `recv`'s buffer
                    Live::ask(lv, MAX_RECV as nat);
                }
                let ghost s0 = u.view();
                let ghost e = Ev::DfRequested { ok: df };
                u.record(Ghost(e));
                let ghost s1 = u.view();
                let ghost e2 = Ev::Rand { bytes: pool0 };
                u.record(Ghost(e2));
                let ghost s2 = u.view();
                let ghost run0 = seq![s0, s1, s2];
                let ghost units0 = seq![Unit::Observe { e }, Unit::Observe { e: e2 }];
                let ghost led0: Led;
                proof {
                    u.lemma_wf();
                    lemma_explained_boot(s0, e, s1);
                    lemma_unit_preserves_observe(s1, seq![s0, s1], seq![Unit::Observe { e }], e2, s2);
                    assert(seq![s0, s1].push(s2) =~= run0);
                    assert(seq![Unit::Observe { e }].push(Unit::Observe { e: e2 }) =~= units0);
                    lemma_explained_server_ok(s2, run0, units0);
                    led0 = lemma_story_boot(s2, run0, units0);
                    lemma_flushed_new(run0, units0, 2);
                    assert(one_opener_a_turn(units0)) by {
                        reveal(crate::fair::one_opener_a_turn);
                    }
                    assert(s2.hist =~= seq![Ev::Start { cfg: s0.cfg }, e, e2]);
                    lemma_told_boot(s0, run0, units0);
                    lemma_story_told(s2, run0, units0, led0);
                    lemma_cost_boot(s2.hist, Res { conns: Seq::empty(), mem: 0, steps: Seq::empty(), asked: Seq::empty(), boot: 0 });
                    lemma_peak_boot(s2.hist);
                    U::lemma_capped();
                    lemma_mem_bounded(s2, u.mem_len(), u.tables_mem(), Seq::empty(), Seq::empty());
                    lemma_just_booted(s2, Ev::Start { cfg: s0.cfg }, e, e2);
                    lemma_sched_new(s2, false);
                    lemma_new_asks(s2, false);
                    lemma_slot_new(s2, false);
                    lemma_placed_new(s2, false);
                    lemma_rested(s2);
                    crate::marks::lemma_marked_boot(s2, run0, units0);
                    lemma_woven_new(s2, false, run0, units0);
                    lemma_key_boot(s2.hist, s2.cfg);
                    lemma_tally_boot(Ev::Start { cfg: s0.cfg }, e, pool0);
                    crate::held::lemma_held_for(s2, run0, units0, led0, Res { conns: slot_bytes(s2.slots), mem: u.mem_len(), steps: Seq::empty(), asked: Seq::empty(), boot: lv.peak() });
                    lemma_boot_master(run_new(s2, false), s2, false, run0, units0, led0, Res { conns: slot_bytes(s2.slots), mem: u.mem_len(), steps: Seq::empty(), asked: Seq::empty(), boot: lv.peak() });
                }
                Ok(
                    Server {
                        u,
                        cfg: core::marker::PhantomData,
                        last_now: 0,
                        dgrams_next: false,
                        timer_at: 0,
                        sched: Ghost(run_new(s2, false)),
                        used: Ghost(0),
                        steps: Ghost(Seq::empty()),
                        asked: Ghost(Seq::empty()),
                        boot: Ghost(lv.peak()),
                        run: Ghost(run0),
                        units: Ghost(units0),
                        led: Ghost(led0),
                        rx: Box::new([0u8; MAX_RECV]),
                        held: None,
                    },
                )
            },
        }
    }

    /// One turn (§5.3): with no datagram held, no timer due and no backlog, wait for a datagram until the earliest
    /// deadline (with a backlog, on the datagrams' turn, or with a timer due, ask the socket without waiting); then the
    /// clock and one draw of two random pools recorded (the clock read after the wait, so the units run at the time they run:
    /// docs/rca/2026-12-03-turn-clock-before-wait.md); then, if a timer is due, its slot's step and `transmit` on that slot;
    /// then a backlog step or the held datagram, in turns when both wait (`fair`), and `transmit` on the slot it touched. If
    /// that is the slot whose timer was served and it is due again, its timer is served again before the transmit. A draw
    /// whose two pools have a connection ID in common serves the timer alone. No requires: the type invariant carries `wf`
    /// and the run.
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
            // by an account that goes on with the last one's (`crate::story`) and ends at this server's state
            accounted_by(r.hist(), r.cfg_spec(), r.story()) && goes_on(s.story(), r.story()),
            r.story().run.last() == r.view(),
            mem_bounded(r.res()),
            params_ok(r.cfg_spec()) && params_plain(r.cfg_spec()) && params_wide(r.cfg_spec()),
            key_drawn(r.hist(), r.cfg_spec()),
            df_asked(r.hist()),
            cost_ok(r.hist(), r.res()),
            peak_ok(r.hist(), r.res().asked),
            r.res().boot == s.res().boot && r.res().boot <= BOOT_MEM(),
            // the master statement itself, but for what `assembly::unproved` names
            mastered(r.sched(), r.hist(), r.cfg_spec(), r.story(), r.res()),
            // what was held before this turn and all it asked for (`crate::peak`): the bytes held at any moment of it, if every
            // buffer is reported at its size, which is not proved (carryover mem-ask-sites)
            s.mem_len() + r.res().asked.last() <= MEM_TOTAL() + TURN_MEM(),
            // `crate::wake`: every connection's deadline is in the timer index, and a turn with a
            // timer due moves a due one past the turn's clock.
            timers_armed(r.view()),
            // `crate::requests`: once the backlog is empty, no request is owed an answer
            rested(r.view()),
            r.now_spec() < u64::MAX && timer_due(s.view(), r.now_spec()) ==> woke_ok(s.view(), r.view()),
            // a turn waits only with no timer due and nothing backlogged, and no later than the earliest timer
            r.hist()[s.hist().len() as int] matches Ev::Clock { slept, .. } && slept_ok(s.view(), slept),
            // and it goes without waiting only with a datagram held, something backlogged or a timer due
            r.hist()[s.hist().len() as int] matches Ev::Clock { slept, .. } && unslept_why(s.view(), s.held_spec().len() > 0, slept),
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
            // `crate::dropped`: a connection that has ended is dropped
            ended_dropped(r.sched()),
            socket_asked(r.sched()),
            // a stopping server: no new connection, and who was told or ended stays so
            told_kept(s.view(), r.view()),
            forall|c: ConnId| #[trigger] r.view().slots.contains_key(c) ==> c < MAX_CONNS,
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, timer_at, sched, used: _, steps, asked: _, boot, run, units, led: _, mut rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
            lemma_explained_held(v0, run@, units@);
            lemma_rested(v0);
        }
        let Tracked(mut b) = mint(Ghost(X_TURN()));
        // the wait comes first: the only `recv`, before the clock is read
        let (held, slept, Ghost(ask)) = wait_turn(&u, last_now, held, dgrams_next, &mut rx, io);
        proof {
            lemma_clocked(v0, run@, units@, slept@);
        }
        let (now, mut pool, mut more, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2)) = observe(&mut u, last_now, io, slept, run, units);
        let ghost v2 = u.view();
        proof {
            lemma_others_same(v0, v2);
            lemma_flushed_on(v0, run@, units@, v2, run2, units2, None, None);
        }
        let ghost (p0, q0) = (pool@, more@);
        proof {
            crate::told_token::lemma_told_ran(run@, units@, run2, units2, None);
        }
        // a due timer first, then the backlog's or a datagram's unit, at the same clock
        let (held, Ghost(run4), Ghost(units4), (dgrams_next2, late), Ghost(last), Ghost(vt), Ghost(runt), Ghost(unitst)) = halves(
            &mut u,
            timer_at,
            now,
            &mut pool,
            &mut more,
            &rx,
            held,
            dgrams_next,
            Ghost(v0),
            Ghost(e1),
            Ghost(e2),
            Ghost(ask),
            io,
            Ghost(run2),
            Ghost(units2),
            Tracked(&mut b),
        );
        // the turn's randomness is done with (tr-43)
        pool.wipe();
        more.wipe();
        assert(pool@ == zeroed(RAND_POOL as nat) && more@ == zeroed(RAND_POOL as nat));
        let ghost used: nat = if X_TURN() >= b.n() {
            (X_TURN() - b.n()) as nat
        } else {
            0
        };
        proof {
            lemma_reads_tied(old(io).seen(), v0.hist, s.held_spec());
        }
        Self::turned(
            Ghost(s), u, cfg, now, dgrams_next2, late, timer_at, Ghost(used), Ghost(b.asked()), Ghost(run2), Ghost(runt), Ghost(run4), Ghost(units2), Ghost(unitst), Ghost(units4),
            Ghost(v2), Ghost(vt), Ghost(e1), Ghost(e2), Ghost(p0), Ghost(q0), Ghost(last), rx, held,
        )
    }

    /// A turn's end: the server after its two halves, and what the turn did, each clause as `turn` has it.
    #[verifier::spinoff_prover]
    fn turned(
        Ghost(s): Ghost<Self>,
        u: U,
        cfg: core::marker::PhantomData<&'a ServerConfig>,
        now: u64,
        dgrams_next2: bool,
        late: bool,
        timer_at: u64,
        Ghost(used): Ghost<nat>,
        Ghost(asked): Ghost<nat>,
        Ghost(run2): Ghost<Seq<SpecServer>>,
        Ghost(runt): Ghost<Seq<SpecServer>>,
        Ghost(run4): Ghost<Seq<SpecServer>>,
        Ghost(units2): Ghost<Seq<Unit>>,
        Ghost(unitst): Ghost<Seq<Unit>>,
        Ghost(units4): Ghost<Seq<Unit>>,
        Ghost(v2): Ghost<SpecServer>,
        Ghost(vt): Ghost<SpecServer>,
        Ghost(e1): Ghost<Ev>,
        Ghost(e2): Ghost<Ev>,
        Ghost(p0): Ghost<Seq<u8>>,
        Ghost(q0): Ghost<Seq<u8>>,
        Ghost(last): Ghost<Turn>,
        rx: Box<[u8; MAX_RECV]>,
        held: Option<(usize, Addr)>,
    ) -> (r: Self)
        requires
            s.inv(),
            timer_at == s.timer_at,
            u.wf(),
            held matches Some((len, _)) ==> len <= MAX_RECV,
            // the run through the turn's two halves
            ran(s.run@, s.units@, run2, units2, None) && ran(run2, units2, runt, unitst, None),
            clocked_first(s.units@, units2),
            ran(runt, unitst, run4, units4, Some(last)),
            explained(u.view(), run4, units4),
            run2.len() == s.run@.len() + 2 && run2.last() == v2,
            crate::redue::turn_left(run4, units4, s.run@.len() - 1, units4.len() as int, now),
            flushed(run4, units4, run4.len() - 1),
            crate::told_token::all_told(run4, units4),
            v2 == (SpecServer { hist: s.view().hist.push(e1).push(e2), last_now: now, ..s.view() }),
            e1 matches Ev::Clock { now: at, .. } && at == now,
            e1 matches Ev::Clock { slept, .. } && slept_ok(s.view(), slept),
            e2 == (Ev::Rand { bytes: p0 + q0 }),
            p0.len() == RAND_POOL && q0.len() == RAND_POOL,
            timer_half(v2, vt),
            half_left(v2, vt),
            cids_after(v2.route, vt.route, p0),
            if last.src is Timer {
                u.view() == vt && last.pumped is None && !last.starved && (last.late || pools_clash(p0, q0))
            } else {
                work_tied(vt, u.view(), now, p0, q0, last, timer_due(v2, now))
            },
            // what they keep
            told_kept(s.view(), u.view()),
            u.view().cfg == s.view().cfg,
            u.view().last_now == now,
            turn_fair(s.view().backlog, s.dgrams_next, timer_due(s.view(), now), last, u.view().backlog, dgrams_next2),
            timer_due(s.view(), now) && now < u64::MAX ==> woke_ok(s.view(), u.view()),
            late == last.late,
            late ==> starved(p0, v2.route, None),
            late || slot_looked(s.view(), u.view(), timer_at),
            server_ok(u.view().hist, u.view().cfg),
            turn_events_ok(s.view().hist, u.view().hist, s.view().last_now),
            u.view().hist[s.view().hist.len() as int] == e1,
            sleep_ok(s.view(), last.ask),
            used <= x_turn(turn_in(s.view().hist, u.view().hist), turn_out(s.view().hist, u.view().hist), s.view().size),
            used <= X_TURN(),
            U::capped() ==> turn_asked(s.view().hist, u.view().hist, asked),
        ensures
            r.hist().len() >= s.hist().len(),
            r.hist().take(s.hist().len() as int) == s.hist(),
            server_ok(r.hist(), r.cfg_spec()),
            r.cfg_spec() == s.cfg_spec(),
            turn_events_ok(s.hist(), r.hist(), s.now_spec()),
            r.mem_len() <= MEM_TOTAL(),
            mem_shipped(r.view(), r.mem_len()),
            r.last_used() <= x_turn(turn_in(s.hist(), r.hist()), turn_out(s.hist(), r.hist()), s.size()),
            r.last_used() <= X_TURN(),
            accounted(r.hist(), r.cfg_spec()),
            // by an account that goes on with the last one's (`crate::story`) and ends at this server's state
            accounted_by(r.hist(), r.cfg_spec(), r.story()) && goes_on(s.story(), r.story()),
            r.story().run.last() == r.view(),
            mem_bounded(r.res()),
            params_ok(r.cfg_spec()) && params_plain(r.cfg_spec()) && params_wide(r.cfg_spec()),
            key_drawn(r.hist(), r.cfg_spec()),
            df_asked(r.hist()),
            cost_ok(r.hist(), r.res()),
            peak_ok(r.hist(), r.res().asked),
            r.res().boot == s.res().boot && r.res().boot <= BOOT_MEM(),
            // the master statement itself, but for what `assembly::unproved` names
            mastered(r.sched(), r.hist(), r.cfg_spec(), r.story(), r.res()),
            s.mem_len() + r.res().asked.last() <= MEM_TOTAL() + TURN_MEM(),
            timers_armed(r.view()),
            rested(r.view()),
            r.now_spec() < u64::MAX && timer_due(s.view(), r.now_spec()) ==> woke_ok(s.view(), r.view()),
            r.hist()[s.hist().len() as int] matches Ev::Clock { slept, .. } && slept_ok(s.view(), slept),
            sleep_ok(s.view(), r.sched().ts.last().ask),
            run_step(s.sched(), r.sched(), timer_due(s.view(), r.now_spec())),
            turn_tied(s.view(), r.view(), r.sched().ts.last()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            ended_dropped(r.sched()),
            socket_asked(r.sched()),
            told_kept(s.view(), r.view()),
            forall|c: ConnId| #[trigger] r.view().slots.contains_key(c) ==> c < MAX_CONNS,
            // what `turn` says of `io` rests on these
            r.view() == u.view(),
            r.held_spec() == waiting(held, rx@),
            r.sched().ts.last() == last,
            asks_of(r.sched().ts) == asks_of(s.sched().ts) + ask_seq(last.ask),
            placed(s.sched()) && (last.ask matches Some(a) ==> a.after == reads_of(s.hist()).len()) ==> placed(r.sched()),
    {
        let ghost (v0, v4) = (s.view(), u.view());
        let ghost mut sched2 = s.sched@;
        let ghost mut led4 = s.led@;
        proof {
            led4 = lemma_story_turn(v0, s.run@, s.units@, s.led@, run2, units2, runt, unitst, v4, run4, units4, None, None, Some(last));
            u.lemma_wf();
            s.u.lemma_wf();
            lemma_slot_push(s.sched@.ts, last);
            lemma_turn_kept(v0, v4, run4, units4, s.steps@, used, u.mem_len(), u.tables_mem(), s.asked@.push(asked));
            lemma_peak_turn(v0.hist, v4.hist, v0.last_now, s.asked@, asked);
            lemma_turn_peak(v0, v4.hist, s.u.mem_len(), s.u.tables_mem(), s.asked@.push(asked));
            sched2 = lemma_sched_turn(
                s.sched@, s.run@, run2, runt, run4, s.units@, units2, unitst, units4, v0, v2, vt, v4, e1, e2, now, p0, q0, last, s.dgrams_next, dgrams_next2,
            );
            lemma_one_opener(sched2, v4, run4, units4);
            lemma_story_told(v4, run4, units4, led4);
            lemma_turn_src(v0.backlog, s.dgrams_next, timer_due(v0, now), last, v4.backlog, dgrams_next2);
            theorem_master_led(
                sched2, v4, dgrams_next2, run4, units4, led4,
                Res { conns: slot_bytes(v4.slots), mem: u.mem_len(), steps: s.steps@.push(used), asked: s.asked@.push(asked), boot: s.boot@ },
            );
        }
        // a draw that left the due timer unserved leaves its slot the next turn
        let timer_at2 = if late {
            timer_at
        } else if timer_at + 1 >= MAX_CONNS as u64 {
            0
        } else {
            timer_at + 1
        };
        Self::seated(u, cfg, now, dgrams_next2, timer_at2, Ghost(sched2), Ghost(used), Ghost(s.steps@.push(used)), Ghost(s.asked@.push(asked)), Ghost(s.boot@), Ghost(run4), Ghost(units4), Ghost(led4), rx, held)
    }

    /// The server of these parts: the type invariant, proved apart from what a turn says of them.
    fn seated(
        u: U,
        cfg: core::marker::PhantomData<&'a ServerConfig>,
        now: u64,
        dgrams_next: bool,
        timer_at: u64,
        sched: Ghost<Run>,
        used: Ghost<nat>,
        steps: Ghost<Seq<nat>>,
        asked: Ghost<Seq<nat>>,
        boot: Ghost<nat>,
        run: Ghost<Seq<SpecServer>>,
        units: Ghost<Seq<Unit>>,
        led: Ghost<Led>,
        rx: Box<[u8; MAX_RECV]>,
        held: Option<(usize, Addr)>,
    ) -> (r: Self)
        requires
            u.wf(),
            now == u.view().last_now,
            explained(u.view(), run@, units@),
            led_ok(run@, units@, led@),
            cost_ok(u.view().hist, Res { conns: Seq::empty(), mem: 0, steps: steps@, asked: Seq::empty(), boot: 0 }),
            U::capped(),
            peak_ok(u.view().hist, asked@),
            boot@ <= BOOT_MEM(),
            run_at(sched@, u.view(), dgrams_next),
            timer_at == slot_at(sched@.ts),
            woven(sched@, run@, units@),
            flushed(run@, units@, run@.len() - 1),
            crate::told_token::all_told(run@, units@),
            held matches Some((len, _)) ==> len <= MAX_RECV,
            key_drawn(u.view().hist, u.view().cfg),
            df_asked(u.view().hist),
        ensures
            r.view() == u.view(),
            r.now_spec() == now,
            r.mem_len() == u.mem_len(),
            r.res() == (Res { conns: slot_bytes(u.view().slots), mem: u.mem_len(), steps: steps@, asked: asked@, boot: boot@ }),
            r.last_used() == used@,
            r.sched() == sched@,
            r.story() == (Story { run: run@, units: units@, ls: led@.0.ls }),
            r.next_spec() == dgrams_next,
            r.held_spec() == waiting(held, rx@),
    {
        Server { u, cfg, last_now: now, dgrams_next, timer_at, sched, used, steps, asked, boot, run, units, led, rx, held }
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

    /// The schedule and the account the server keeps are of one run, and the master statement holds of both, but for what is left. It computes nothing.
    pub fn one_run(&self)
        ensures
            woven(self.sched(), self.story().run, self.story().units),
            accounted_by(self.hist(), self.cfg_spec(), self.story()) && self.story().run.last() == self.view(),
            // the bytes counted are those of the connections that are not over, by either account
            held_for(self.story().ls, self.res()) && held_for(self.story().whole(), self.res()),
            // the master statement itself, but for what `assembly::unproved` names
            asides_few(self.sched().ts) && unproved(self.sched(), self.hist(), self.cfg_spec(), self.story()) ==> master(self.hist(), self.cfg_spec(), self.story().whole(), self.res()),
    {
        proof {
            use_type_invariant(self);
            self.u.lemma_wf();
            lemma_one_opener(self.sched@, self.u.view(), self.run@, self.units@);
            lemma_story_told(self.u.view(), self.run@, self.units@, self.led@);
            crate::held::lemma_held_for(self.u.view(), self.run@, self.units@, self.led@, self.res());
            let v = self.u.view();
            lemma_mem_bounded(v, self.u.mem_len(), self.u.tables_mem(), self.steps@, self.asked@);
            reveal(mastered);
            theorem_master(
                self.sched@, v, self.dgrams_next, Story { run: self.run@, units: self.units@, ls: self.led@.0.ls },
                Res { conns: slot_bytes(v.slots), mem: self.u.mem_len(), steps: self.steps@, asked: self.asked@, boot: self.boot@ },
            );
        }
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
            // by an account that goes on with the last one's (`crate::story`) and ends at this server's state
            accounted_by(r.hist(), r.cfg_spec(), r.story()) && goes_on(s.story(), r.story()),
            r.story().run.last() == r.view(),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
            peak_ok(r.hist(), r.res().asked),
            r.res().boot == s.res().boot && r.res().boot <= BOOT_MEM(),
            // the master statement itself, but for what `assembly::unproved` names
            mastered(r.sched(), r.hist(), r.cfg_spec(), r.story(), r.res()),
            key_drawn(r.hist(), r.cfg_spec()),
            df_asked(r.hist()),
            // `crate::fair`: no turn, and the schedule stands where it stood
            run_aside(s.sched(), r.sched()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            // `crate::dropped`: a connection that has ended is dropped
            ended_dropped(r.sched()),
            socket_asked(r.sched()),
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, timer_at, sched, used, steps, asked, boot, run, units, led, rx, held } = s;
        let ghost v0 = u.view();
        u.stop();
        let ghost v1 = u.view();
        let ghost mut sched2 = sched@;
        let ghost mut led2 = led@;
        proof {
            u.lemma_wf();
            lemma_unit_preserves_observe(v0, run@, units@, Ev::Stop, v1);
            lemma_grew_same(v0.backlog);
            assert(v1.hist.take(v0.hist.len() as int) =~= v0.hist);
            assert(ended_ok(v0, v1)) by {
                reveal(told_kept);
                lemma_ended_ok(v0, v1);
            }
            sched2 = lemma_sched_aside(sched@, v0, dgrams_next, v0.backlog, v1);
            assert(sched2.ts.last().src is Aside) by {
                reveal(run_aside);
            }
            lemma_ran_push(v0, run@, units@, Unit::Observe { e: Ev::Stop }, v1, Some(sched2.ts.last()));
            lemma_others_same(v0, v1);
            lemma_flushed_on(v0, run@, units@, v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }), None, Some(sched2.ts.last()));
            lemma_explained_held(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_rested(v1);
            lemma_key_kept(v0.hist, v1.hist, v0.cfg);
            lemma_stop_marked(sched@, v0, run@, units@, v1);
            lemma_woven_push(
                sched@, sched2, run@, units@, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }), v1, sched2.ts.last(),
            );
            if placed(sched@) {
                reveal(run_aside);
                lemma_placed_push(sched@, sched2, v0, dgrams_next);
            }
            assert forall|a: Seen| #[trigger] tallies(a, v0.hist, s.held_spec()) implies tallies(a, v1.hist, s.held_spec()) by {
                lemma_tally_seen(a, v0.hist, Ev::Stop, a);
            }
            lemma_explained_server_ok(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_told_observe(v0, run@, units@, Unit::Observe { e: Ev::Stop }, v1);
            led2 = lemma_story_on(v0, run@, units@, led@, v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_one_opener(sched2, v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }));
            lemma_story_told(v1, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }), led2);
            lemma_cost_quiet(v0.hist, Ev::Stop, Res { conns: Seq::empty(), mem: 0, steps: steps@, asked: Seq::empty(), boot: 0 });
            lemma_mem_bounded(v1, u.mem_len(), u.tables_mem(), steps@, asked@);
            lemma_peak_quiet(v0.hist, asked@);
            theorem_master_led(
                sched2, v1, dgrams_next, run@.push(v1), units@.push(Unit::Observe { e: Ev::Stop }), led2,
                Res { conns: slot_bytes(v1.slots), mem: u.mem_len(), steps: steps@, asked: asked@, boot: boot@ },
            );
        }
        Server {
            u,
            cfg,
            last_now,
            dgrams_next,
            timer_at,
            sched: Ghost(sched2),
            used,
            steps,
            asked,
            boot,
            run: Ghost(run@.push(v1)),
            units: Ghost(units@.push(Unit::Observe { e: Ev::Stop })),
            led: Ghost(led2),
            rx,
            held,
        }
    }

    /// A stopping server's step on slot `c`, if it holds a connection: the client told, or with `end` its connection ended
    /// (`Unit::Part`), at the clock read first; then `transmit` on that slot. It is a turn as the history and the cost bound
    /// see it: one clock read, one draw.
    #[verifier::spinoff_prover]
    pub fn part<I: Io>(s: Self, c: u64, end: bool, io: &mut I) -> (r: Self)
        requires
            end && s.view().stop && s.view().slots.contains_key(c) ==> qs_told(s.view().slots[c].q),
        ensures
            kept(*old(io), *final(io)),
            carried(s, *old(io)) ==> carried(r, *final(io)),
            s.view().stop ==> told_kept(s.view(), r.view()) && r.view().stop,
            s.view().stop && r.view().slots.contains_key(c) ==> qs_told(r.view().slots[c].q) && (end ==> !conn_open(
                r.view().slots[c].q,
            )),
            r.hist() == s.hist() || turn_events_ok(s.hist(), r.hist(), s.now_spec()),
            // It receives nothing: after the clock and the draw there are sends alone; and the clock is the one it read.
            part_quiet(s.hist(), r.hist(), s.now_spec(), r.now_spec()),
            server_ok(r.hist(), r.cfg_spec()),
            r.cfg_spec() == s.cfg_spec(),
            r.mem_len() <= MEM_TOTAL(),
            r.last_used() <= X_TURN(),
            // T, F and G of the master statement
            accounted(r.hist(), r.cfg_spec()),
            // by an account that goes on with the last one's (`crate::story`) and ends at this server's state
            accounted_by(r.hist(), r.cfg_spec(), r.story()) && goes_on(s.story(), r.story()),
            r.story().run.last() == r.view(),
            mem_bounded(r.res()),
            cost_ok(r.hist(), r.res()),
            peak_ok(r.hist(), r.res().asked),
            r.res().boot == s.res().boot && r.res().boot <= BOOT_MEM(),
            // the master statement itself, but for what `assembly::unproved` names
            mastered(r.sched(), r.hist(), r.cfg_spec(), r.story(), r.res()),
            key_drawn(r.hist(), r.cfg_spec()),
            df_asked(r.hist()),
            timers_armed(r.view()),
            // `crate::requests`: once the backlog is empty, no request is owed an answer; and this step does not wait
            rested(r.view()),
            // `crate::fair`: no turn; the backlog only grows, so who waits in it waits no longer for this
            run_aside(s.sched(), r.sched()),
            run_at(r.sched(), r.view(), r.next_spec()),
            sched_real(r.sched(), r.view()),
            backlog_served(r.sched()),
            // `crate::dropped`: a connection that has ended is dropped
            ended_dropped(r.sched()),
            socket_asked(r.sched()),
    {
        proof {
            use_type_invariant(&s);
        }
        let Server { mut u, cfg, last_now, dgrams_next, timer_at, sched, used: _, steps, asked, boot, run, units, led, rx, held } = s;
        let ghost v0 = u.view();
        proof {
            u.lemma_wf();
            lemma_told_refl(v0);
            assert(ended_ok(v0, v0)) by {
                reveal(told_kept);
                lemma_ended_ok(v0, v0);
            }
            lemma_explained_server_ok(v0, run@, units@);
            lemma_explained_held(v0, run@, units@);
            lemma_rested(v0);
            lemma_grew_same(v0.backlog);
        }
        let ghost mut sched2 = sched@;
        if !u.stopping() || !u.holds(c) {
            proof {
                sched2 = lemma_part_none(v0, run@, units@, led@, sched@, dgrams_next, u.mem_len(), u.tables_mem(), steps@, asked@, boot@);
            }
            return Server { u, cfg, last_now, dgrams_next, timer_at, sched: Ghost(sched2), used: Ghost(0), steps, asked, boot, run, units, led, rx, held };
        }
        let (now, Ghost(run2), Ghost(units2), Ghost(run3), Ghost(units3), Ghost(run4), Ghost(units4), Ghost(mid), Ghost(used), Ghost(more)) = part_work(
            &mut u,
            c,
            end,
            last_now,
            io,
            run,
            units,
        );
        let ghost v4 = u.view();
        let ghost mut led4 = led@;
        proof {
            u.lemma_wf();
            crate::told_token::lemma_told_ran(run@, units@, run3, units3, Some(aside()));
            crate::told_token::lemma_told_ran(run3, units3, run4, units4, None);
            let (q, l) = lemma_part_end(
                v0, v4, run@, units@, run3, units3, run4, units4, led@, sched@, dgrams_next, mid, used, more, u.mem_len(), u.tables_mem(), steps@, asked@, boot@,
            );
            sched2 = q;
            led4 = l;
        }
        Server { u, cfg, last_now: now, dgrams_next, timer_at, sched: Ghost(sched2), used: Ghost(used), steps: Ghost(steps@.push(used)), asked: Ghost(asked@.push(more)), boot, run: Ghost(run4), units: Ghost(units4), led: Ghost(led4), rx, held }
    }

}

/// `Server::stop`'s one unit keeps the grounds (`redue::marked`).
#[verifier::spinoff_prover]
proof fn lemma_stop_marked(sched: Run, v0: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, v1: SpecServer)
    requires
        woven(sched, run, units),
        explained(v0, run, units),
        v0.last_now == v1.last_now,
        explained(v1, run.push(v1), units.push(Unit::Observe { e: Ev::Stop })),
    ensures
        crate::redue::marked(run.push(v1), units.push(Unit::Observe { e: Ev::Stop }), run.len() as int),
{
    let (r, u) = (run.push(v1), units.push(Unit::Observe { e: Ev::Stop }));
    lemma_woven_last(sched, run, units);
    assert(run.len() == units.len() + 1 && run.last() == v0) by {
        reveal(explained);
    }
    assert(r.take(run.len() as int) =~= run);
    assert(u.take(units.len() as int) =~= units);
    assert(crate::compose::stretch(r, u, run.len() - 1, r.len() - 1, Some(aside())));
    assert(crate::redue::no_issue(r, u, units.len() as int, u.len() as int)) by {
        reveal(crate::redue::no_issue);
        reveal(explained);
        assert(r[units.len() as int] == v0);
    }
    crate::marks::lemma_asided_marked(run, units, r, u, v0, v1);
}

/// The boot's draw holds the Retry key.
proof fn lemma_key_boot(h: Seq<Ev>, cfg: SpecConfig)
    requires
        h.len() == 3 && h[1] == (Ev::DfRequested { ok: true }) && !(h[2] is Clock),
        h[2] matches Ev::Rand { bytes } && bytes.len() >= RAND_POOL && cfg.retry_key == bytes.subrange(OPEN_LEN + 16, OPEN_LEN + 48) && cfg.reset_key
            == bytes.subrange(OPEN_LEN + 48, OPEN_LEN + 64),
    ensures
        key_drawn(h, cfg),
        df_asked(h),
{
    reveal_with_fuel(crate::master::tick_of, 3);
    assert(crate::master::tick_of(h, 2) == 0);
}

/// A longer history keeps `key_drawn`.
proof fn lemma_key_kept(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig)
    requires
        key_drawn(h, cfg),
        df_asked(h),
        h.len() <= h2.len() && h2.take(h.len() as int) == h,
    ensures
        key_drawn(h2, cfg),
        df_asked(h2),
{
    let q = choose|q: int| 0 <= q < h.len() && crate::master::tick_of(h, q) == 0 && ((#[trigger] h[q]) matches Ev::Rand { bytes } && bytes.len() >= RAND_POOL
        && cfg.retry_key == bytes.subrange(OPEN_LEN + 16, OPEN_LEN + 48) && cfg.reset_key == bytes.subrange(OPEN_LEN + 48, OPEN_LEN + 64));
    assert(h2[q] == h[q]);
    assert(h2[1] == h2.take(h.len() as int)[1]);
    lemma_tick_prefix(h, h2, q);
}

/// `part_work`'s clock and draw (split off for the rlimit). No unit of this step draws, so both pools are wiped here.
#[verifier::spinoff_prover]
fn part_seen<'a, U: Units<'a>, I: Io>(u: &mut U, last_now: u64, io: &mut I, run: Ghost<Seq<SpecServer>>, units: Ghost<Seq<Unit>>)
    -> (r: (u64, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Ev>, Ghost<Ev>, Pool, Ghost<Seq<u8>>))
    requires
        old(u).wf(),
        last_now == old(u).view().last_now,
        explained(old(u).view(), run@, units@),
        flushed(run@, units@, run@.len() - 1),
        old(u).view().stop,
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, None),
        clocked_first(units@, r.2@),
        crate::redue::no_issue(r.1@, r.2@, units@.len() as int, r.2@.len() as int),
        r.3@ matches Ev::Clock { read, now, slept: w } && w is None && now == r.0 && now == if read > last_now {
            read
        } else {
            last_now
        },
        r.4@ is Rand,
        // nothing of the step's draw is taken
        at_draw(final(u).view().hist, r.1@, r.2@, 0, r.5@, r.6@),
        clock_read(final(u).view().hist),
        stop_read(final(u).view().hist),
        told_kept(old(u).view(), final(u).view()),
        final(u).view() == (SpecServer {
            hist: old(u).view().hist.push(r.3@).push(r.4@),
            last_now: r.0,
            ..old(u).view()
        }),
{
    let ghost v0 = u.view();
    proof {
        u.lemma_wf();
        lemma_clocked(v0, run@, units@, None);
    }
    let (now, mut pool, mut more, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2)) = observe(u, last_now, io, Ghost(None), run, units);
    proof {
        lemma_draw_seen(u.view().hist, run2, units2, 0, pool@, more@);
        crate::compose::lemma_stop_asked(v0, run@, units@);
        lemma_stop_first(v0.hist, e1, e2);
        reveal(explained);
        assert forall|i: int| units@.len() <= i < units2.len() implies #[trigger] units2[i] is Observe by {
            assert(i == run2.len() - 3 || i == run2.len() - 2);
        }
        crate::marks::lemma_quiet_no_issue(u.view(), run2, units2, units@.len() as int);
    }
    let ghost m = more@;
    more.wipe();
    assert(more@ == zeroed(RAND_POOL as nat));
    (now, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2), pool, Ghost(m))
}

/// What the unit of `Server::part` says, one atom for `part_work`: from view `v1` to `v2`, with `b3` left of the budget.
#[verifier::opaque]
pub closed spec fn unit_said(
    v1: SpecServer, v2: SpecServer, run2: Seq<SpecServer>, units2: Seq<Unit>, run3: Seq<SpecServer>, units3: Seq<Unit>,
    t: Option<ConnId>, c: ConnId, end: bool, b3: nat, asked: nat, capped: bool,
) -> bool {
    &&& (ran(run2, units2, run3, units3, Some(aside())))
    &&& (crate::redue::no_issue(run3, units3, units2.len() as int, units3.len() as int))
    &&& (v2.stop)
    &&& (v2.hist == v1.hist)
    &&& (v2.cfg == v1.cfg)
    &&& (v2.last_now == v1.last_now)
    &&& (told_kept(v1, v2))
    &&& (ring_grew(v1.backlog, v2.backlog))
    &&& (v2.slots.contains_key(c) ==> qs_told(v2.slots[c].q) && (end ==> !conn_open(v2.slots[c].q)))
    &&& (t matches Some(x) ==> v2.slots.contains_key(x))
    &&& (others_kept(v1, t, v2))
    &&& (v2.size <= v1.size + size_step())
    &&& (X_TURN() - b3 <= x_datagram(0, v1.size))
    &&& (capped ==> asked <= m_unit_part())
}

/// What the transmit of its slot says, likewise: `vd` after the drain and `v4` after it.
#[verifier::opaque]
pub closed spec fn sent_said(
    v2: SpecServer, vd: SpecServer, v4: SpecServer, run3: Seq<SpecServer>, units3: Seq<Unit>, run4: Seq<SpecServer>,
    units4: Seq<Unit>, t: Option<ConnId>, now: u64, out: nat, b3: nat, bz: nat, asked: nat, asked4: nat, capped: bool,
) -> bool {
    &&& (ran(run3, units3, run4, units4, None))
    &&& (crate::redue::no_issue(run4, units4, units3.len() as int, units4.len() as int))
    &&& (v4.cfg == v2.cfg)
    &&& (v4.last_now == v2.last_now)
    &&& (v4.hist.len() >= v2.hist.len())
    &&& (v4.hist.take(v2.hist.len() as int) == v2.hist)
    &&& (all_sent(v4.hist, v2.hist.len() as int, v4.hist.len() as int))
    &&& (out == sent_since(v2, v4))
    &&& (t matches Some(x) ==> drain_ok(v2, x, vd) && told_kept(v2, vd))
    &&& (t matches Some(x) ==> units4.len() > 1 && swept_at(run4, units4, units4.len() - 2, x))
    &&& (t is None ==> vd == v2)
    &&& (told_kept(vd, v4))
    &&& (ring_grew(vd.backlog, v4.backlog))
    &&& (ring_grew(v2.backlog, v4.backlog))
    &&& (sent_quiet(vd, t, now, v4))
    &&& (match t { Some(x) => sent_polled(vd, x, now, v4), None => v4 == v2, })
    &&& (b3 - bz <= x_drain() + x_transmit(out, v2.size))
    &&& (capped ==> asked4 <= asked + m_drain() + m_unit_transmit(grown(v2.hist, v4.hist)))
}

/// `part_unit`, with what it says of the run as one atom (`unit_said`).
#[verifier::spinoff_prover]
fn unit_atom<'a, U: Units<'a>>(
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
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        end ==> qs_told(old(u).view().slots[c].q),
        clock_read(old(u).view().hist),
        stop_read(old(u).view().hist),
        old(b).n() == X_TURN(),
        old(b).asked() == 0,
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().hist == old(u).view().hist,
        r.0 matches Some(t) ==> final(u).view().slots.contains_key(t),
        final(b).n() >= x_drain() + x_transmit(out_max(), final(u).view().size),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        unit_said(old(u).view(), final(u).view(), run@, units@, r.1@, r.2@, r.0, c, end, final(b).n(), final(b).asked(), U::capped()),
{
    let r = part_unit(u, c, end, now, run, units, Tracked(b));
    proof {
        reveal(unit_said);
    }
    r
}

/// `transmit_touched`, likewise (`sent_said`).
#[verifier::spinoff_prover]
fn sent_atom<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    touched: Option<ConnId>,
    now: u64,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, Ghost<SpecServer>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        old(u).view().last_now == now,
        clock_read(old(u).view().hist),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(b).n() >= x_drain() + x_transmit(out_max(), old(u).view().size),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        sent_said(old(u).view(), r.3@, final(u).view(), run@, units@, r.0@, r.1@, touched, now, r.2@, old(b).n(), final(b).n(),
            old(b).asked(), final(b).asked(), U::capped()),
{
    let r = transmit_touched(u, touched, now, io, run, units, Tracked(b));
    proof {
        reveal(sent_said);
    }
    r
}

/// What `part_work` says of the server and the run, from what its clock's read, its unit and its transmit say: the views `v.0`
/// before, `v.1` after the clock and the draw, `v.2` after the unit, `v.3` after the drain and `v.4` after the transmit.
#[verifier::spinoff_prover]
proof fn lemma_part_whole(
    v: (SpecServer, SpecServer, SpecServer, SpecServer, SpecServer),
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    t: Option<ConnId>,
    c: ConnId,
    end: bool,
    now: u64,
    last_now: u64,
    out: nat,
    e1: Ev,
    e2: Ev,
    bs: (nat, nat, nat),
    asked: (nat, bool, nat),
)
    requires
        units_inv(v.0),
        units_inv(v.4),
        slots_sound(v.4),
        flushed(run, units, run.len() - 1),
        explained(v.0, run, units),
        explained(v.4, run4, units4),
        v.0.stop,
        last_now == v.0.last_now,
        // the clock's read and the draw
        ran(run, units, run2, units2, None),
        clocked_first(units, units2),
        crate::redue::no_issue(run2, units2, units.len() as int, units2.len() as int),
        e1 matches Ev::Clock { read, now: w, slept } && slept is None && w == now && now == if read > last_now {
            read
        } else {
            last_now
        },
        e2 is Rand,
        told_kept(v.0, v.1),
        v.1 == (SpecServer { hist: v.0.hist.push(e1).push(e2), last_now: now, ..v.0 }),
        unit_said(v.1, v.2, run2, units2, run3, units3, t, c, end, bs.0, asked.0, asked.1),
        sent_said(v.2, v.3, v.4, run3, units3, run4, units4, t, now, out, bs.0, bs.1, asked.0, asked.2, asked.1),
        bs.2 == if X_TURN() >= bs.1 { (X_TURN() - bs.1) as nat } else { 0 },
    ensures
        ran(run, units, run3, units3, Some(aside())),
        ran(run3, units3, run4, units4, None),
        clocked_first(units, units4),
        crate::redue::no_issue(run4, units4, units.len() as int, units4.len() as int),
        flushed(run4, units4, run4.len() - 1),
        told_kept(v.0, v.4),
        ended_ok(v.0, v.4),
        v.4.stop,
        v.4.slots.contains_key(c) ==> qs_told(v.4.slots[c].q) && (end ==> !conn_open(v.4.slots[c].q)),
        aside_events(v.0.hist, v.4.hist, last_now, now),
        part_quiet(v.0.hist, v.4.hist, last_now, now),
        server_ok(v.4.hist, v.4.cfg),
        turn_events_ok(v.0.hist, v.4.hist, last_now),
        bs.2 <= x_turn(turn_in(v.0.hist, v.4.hist), turn_out(v.0.hist, v.4.hist), v.0.size),
        bs.2 <= X_TURN(),
        asked.1 ==> turn_asked(v.0.hist, v.4.hist, asked.2),
{
    reveal(unit_said);
    reveal(sent_said);
    let (v0, v2, v3, vd, v4) = v;
    reveal(crate::units_g::transmit::drain_ok);
    lemma_told_slot(v3, vd, c);
    if t is Some {
        lemma_told_trans(v2, v3, vd);
        lemma_drained_others(v2, v3, vd, t->Some_0);
    }
    lemma_part_told(v0, v2, vd, v4, now, t, c);
    lemma_part_runs((v0, v2, vd, v4), run, units, run2, units2, run3, units3, run4, units4, t, now);
    lemma_part_events(v0, v2, vd, v4, e1, e2);
    lemma_part_done((v0, v2, vd, v4), run4, units4, now, out, e1, e2, bs.0, bs.1, bs.2);
    if asked.1 {
        lemma_part_peak(v0.hist, vd, v4, t, now, e1, e2, asked.2);
    }
    crate::marks::lemma_ran_prefix(run, units, run2, units2, None);
    crate::marks::lemma_ran_prefix(run2, units2, run3, units3, Some(aside()));
    crate::marks::lemma_ran_prefix(run3, units3, run4, units4, None);
    crate::marks::lemma_no_issue_join(run2, units2, run3, units3, run4, units4);
    lemma_ran_trans(run2, units2, run3, units3, run4, units4, Some(aside()), None);
    crate::marks::lemma_ran_prefix(run2, units2, run4, units4, Some(aside()));
    crate::marks::lemma_no_issue_join(run, units, run2, units2, run4, units4);
}

/// `Server::part` on a slot that holds a connection: the clock and the draw recorded, its unit, and the slot's transmit. `r.0`:
/// its clock; `r.1` to `r.6`: the run after each; `r.7`: the backlog ring before the transmit; `r.8`: what it spent.
#[verifier::spinoff_prover]
fn part_work<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    c: ConnId,
    end: bool,
    last_now: u64,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
) -> (r: (
    u64,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
    Ghost<Seq<ConnId>>,
    Ghost<nat>,
    Ghost<nat>,
))
    requires
        old(u).wf(),
        last_now == old(u).view().last_now,
        explained(old(u).view(), run@, units@),
        flushed(run@, units@, run@.len() - 1),
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        end ==> qs_told(old(u).view().slots[c].q),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        final(u).view().last_now == r.0,
        final(u).view().cfg == old(u).view().cfg,
        explained(final(u).view(), r.5@, r.6@),
        ran(run@, units@, r.3@, r.4@, Some(aside())) && ran(r.3@, r.4@, r.5@, r.6@, None),
        clocked_first(units@, r.6@),
        crate::redue::no_issue(r.5@, r.6@, units@.len() as int, r.6@.len() as int),
        flushed(r.5@, r.6@, r.5@.len() - 1),
        told_kept(old(u).view(), final(u).view()),
        ended_ok(old(u).view(), final(u).view()),
        final(u).view().stop,
        final(u).view().slots.contains_key(c) ==> qs_told(final(u).view().slots[c].q) && (end ==> !conn_open(
            final(u).view().slots[c].q,
        )),
        ring_grew(old(u).view().backlog, r.7@) && ring_grew(r.7@, final(u).view().backlog),
        aside_events(old(u).view().hist, final(u).view().hist, last_now, r.0),
        part_quiet(old(u).view().hist, final(u).view().hist, last_now, r.0),
        server_ok(final(u).view().hist, final(u).view().cfg),
        turn_events_ok(old(u).view().hist, final(u).view().hist, last_now),
        r.8@ <= x_turn(
            turn_in(old(u).view().hist, final(u).view().hist),
            turn_out(old(u).view().hist, final(u).view().hist),
            old(u).view().size,
        ),
        r.8@ <= X_TURN(),
        U::capped() ==> turn_asked(old(u).view().hist, final(u).view().hist, r.9@),
{
    let ghost v0 = u.view();
    proof {
        u.lemma_wf();
    }
    let Tracked(mut b) = mint(Ghost(X_TURN()));
    let (now, Ghost(run2), Ghost(units2), Ghost(e1), Ghost(e2), pool, Ghost(m)) = part_seen(u, last_now, io, run, units);
    let ghost v2 = u.view();
    proof {
        u.lemma_wf();
        lemma_x_mono(v2.size, n_max());
        lemma_half_left(v2.size, 0, 0);
    }
    let (t, Ghost(vp), Ghost(runa), Ghost(unitsa), Ghost(r3), Ghost(u3)) = part_steps(
        u,
        c,
        end,
        now,
        pool,
        Ghost(v0),
        Ghost(m),
        Ghost((run@, units@)),
        Ghost((run2, units2)),
        Tracked(&mut b),
    );
    let ghost v3 = u.view();
    let ghost b3 = b.n();
    let ghost asked3 = b.asked();
    let (Ghost(run4), Ghost(units4), Ghost(tout), Ghost(vd)) = sent_atom(u, t, now, io, Ghost(r3), Ghost(u3), Tracked(&mut b));
    let ghost v4 = u.view();
    let ghost used: nat = if X_TURN() >= b.n() {
        (X_TURN() - b.n()) as nat
    } else {
        0
    };
    proof {
        u.lemma_wf();
        lemma_told_trans(vp, v3, vd);
        lemma_drained_others(vp, v3, vd, t->Some_0);
        lemma_part_told(v0, vp, vd, v4, now, t, c);
        lemma_part_runs((v0, vp, vd, v4), run@, units@, runa, unitsa, r3, u3, run4, units4, t, now);
        lemma_part_events(v0, v2, vd, v4, e1, e2);
        lemma_part_done((v0, v2, vd, v4), run4, units4, now, tout, e1, e2, b3, b.n(), used);
        if U::capped() {
            lemma_part_peak(v0.hist, vd, v4, t, now, e1, e2, b.asked());
        }
    }
    (now, Ghost(run2), Ghost(units2), Ghost(r3), Ghost(u3), Ghost(run4), Ghost(units4), Ghost(v3.backlog), Ghost(used), Ghost(b.asked()))
}

/// `Server::part`'s two units on slot `c`: its due timer on the step's whole first pool (`serve_first`), then its own
/// (`part_unit`). A pool with no IDs for the timer (two draws met) leaves it to the turn: the step goes on, since what
/// `Server::part` tells its connection cannot be put off. `r.1`: the view between the two; `r.2`, `r.3`: the run to it.
#[verifier::spinoff_prover]
fn part_steps<'a, U: Units<'a>>(
    u: &mut U,
    c: ConnId,
    end: bool,
    now: u64,
    mut pool: Pool,
    Ghost(v0): Ghost<SpecServer>,
    Ghost(m): Ghost<Seq<u8>>,
    Ghost(r0): Ghost<(Seq<SpecServer>, Seq<Unit>)>,
    Ghost(r2): Ghost<(Seq<SpecServer>, Seq<Unit>)>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<SpecServer>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        now == old(u).view().last_now,
        old(u).view().slots == v0.slots,
        old(u).view().backlog == v0.backlog,
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        end ==> qs_told(old(u).view().slots[c].q),
        told_kept(v0, old(u).view()),
        explained(old(u).view(), r2.0, r2.1),
        ran(r0.0, r0.1, r2.0, r2.1, None),
        clocked_first(r0.1, r2.1),
        clock_read(old(u).view().hist),
        stop_read(old(u).view().hist),
        at_draw(old(u).view().hist, r2.0, r2.1, 0, pool@, m),
        old(b).n() == X_TURN(),
    ensures
        final(u).wf(),
        r.0 == Some(c),
        // the unit ahead
        told_kept(v0, r.1@),
        none_new(r.1@, v0),
        others_kept(v0, r.0, r.1@),
        r.1@.hist == old(u).view().hist,
        r.1@.last_now == now,
        r.1@.cfg == old(u).view().cfg,
        r.1@.size <= old(u).view().size + size_step(),
        ran(r0.0, r0.1, r.2@, r.3@, None),
        clocked_first(r0.1, r.3@),
        // the step's own
        explained(final(u).view(), r.4@, r.5@),
        ran(r.2@, r.3@, r.4@, r.5@, Some(aside())),
        final(u).view().stop,
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == now,
        final(u).view().size <= r.1@.size + size_step(),
        told_kept(r.1@, final(u).view()),
        others_kept(r.1@, r.0, final(u).view()),
        ring_grew(v0.backlog, final(u).view().backlog),
        final(u).view().slots.contains_key(c),
        now < u64::MAX ==> crate::served_paths::may_send(final(u).view().slots[c].q, now),
        qs_told(final(u).view().slots[c].q),
        end ==> !conn_open(final(u).view().slots[c].q),
        X_TURN() - final(b).n() <= x_spare() + x_timer(old(u).view().size) + x_datagram(0, old(u).view().size + size_step()),
        final(b).n() >= x_drain() + x_transmit(out_max(), final(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_timer() + m_unit_part(),
{
    let ghost v2 = u.view();
    proof {
        lemma_wf_sized(u);
        lemma_x_mono(v2.size, n_max());
        lemma_half_left(v2.size, 0, 0);
    }
    // a validation that is over is acted on before anything is sent for this slot
    let (_, ahead_ran_it, Ghost(vs)) = serve_first(u, c, now, &pool, Tracked(b));
    let ghost vp = u.view();
    let ghost p = pool@;
    pool.wipe();
    let ghost mut runa = r2.0;
    let ghost mut unitsa = r2.1;
    proof {
        lemma_wf_sized(u);
        let (x, z) = lemma_part_ahead(v0, v2, vp, r0.0, r0.1, r2.0, r2.1, now, p, m, c, ahead_ran_it is Some, vs);
        runa = x;
        unitsa = z;
        lemma_x_mono(vp.size, v2.size + size_step());
    }
    let (t, Ghost(r3), Ghost(u3)) = part_unit(u, c, end, now, Ghost(runa), Ghost(unitsa), Tracked(b));
    proof {
        lemma_wf_sized(u);
        lemma_part_ring(v0, vp, u.view(), c);
        if now < u64::MAX {
            lemma_part_may(vp, runa, unitsa, u.view(), r3, u3, c, now, Some(aside()));
        }
    }
    (t, Ghost(vp), Ghost(runa), Ghost(unitsa), Ghost(r3), Ghost(u3))
}

/// The connection, its timers served ahead of the work, may still be sent from after it.
proof fn lemma_part_may(
    vp: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    w: SpecServer,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    c: ConnId,
    now: u64,
    t: Option<Turn>,
)
    requires
        now < u64::MAX,
        explained(vp, run, units),
        explained(w, run2, units2),
        ran(run, units, run2, units2, t),
        crate::served_run::dry(run2, units, units2),
        slots_sound(vp),
        timers_run(vp, c, now),
        vp.slots.contains_key(c),
        w.slots.contains_key(c),
    ensures
        crate::served_paths::may_send(w.slots[c].q, now),
{
    crate::served_paths::lemma_run_may_send(vp, c, now);
    lemma_explained_len(vp, run, units);
    assert(run.last() == vp) by {
        reveal(explained);
    }
    assert(run.len() <= run2.len() && run2.take(run.len() as int) == run) by {
        reveal(ran);
        reveal(ran_part);
    }
    crate::served_run::lemma_may_after(run, units, w, run2, units2, c, now);
}

/// The run over `Server::part`'s unit ahead, if it ran (`ran_it`): from the step's observations (`v2`) to `w`, on the
/// step's own draw.
proof fn lemma_part_ahead(
    v0: SpecServer,
    v2: SpecServer,
    w: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    now: u64,
    p: Seq<u8>,
    m: Seq<u8>,
    c: ConnId,
    ran_it: bool,
    vs: Seq<SpecServer>,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v2.last_now,
        v2.slots == v0.slots,
        v2.backlog == v0.backlog,
        v2.stop,
        v2.slots.contains_key(c),
        told_kept(v0, v2),
        explained(v2, run2, units2),
        ran(run, units, run2, units2, None),
        clocked_first(units, units2),
        slots_sound(v2),
        p.len() == RAND_POOL,
        at_draw(v2.hist, run2, units2, 0, p, m),
        ran_it ==> ahead_ran(v2, w, now, p, c, vs),
        !ran_it ==> w == v2,
    ensures
        explained(w, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        clocked_first(units, r.1),
        told_kept(v0, w),
        none_new(w, v0),
        others_kept(v0, Some(c), w),
        ring_grew(v0.backlog, w.backlog),
        units_frame(v2, w, Some(c)) || w == v2,
        w.backlog == v0.backlog || backlog_kept(v0.backlog, w.backlog, Some(c)),
        w.hist == v2.hist,
        w.stop,
        w.slots.contains_key(c),
        w.last_now == now,
        w.cfg == v2.cfg,
        w.size <= v2.size + size_step(),
        qs_told(v2.slots[c].q) ==> qs_told(w.slots[c].q),
{
    reveal(others_kept);
    reveal(crate::fair::ring_grew);
    lemma_told_refl(v2);
    if ran_it {
        let (x, z) = lemma_timer_run(v2, run2, units2, now, p, p, m, 0, c, vs);
        lemma_drawn_refl(p);
        lemma_ran_trans(run, units, run2, units2, x, z, None, None);
        lemma_clocked_on(units, run2, units2, x, z, None);
        assert(none_new(w, v2));
        lemma_told_trans(v0, v2, w);
        lemma_told_slot(v2, w, c);
        (x, z)
    } else {
        (run2, units2)
    }
}

/// `Server::part`'s unit ahead and its own queue slot `c` once between them: the ring holds no slot twice.
proof fn lemma_part_ring(a: SpecServer, b: SpecServer, d: SpecServer, c: ConnId)
    requires
        ring_grew(a.backlog, b.backlog),
        ring_grew(b.backlog, d.backlog),
        others_kept(a, Some(c), b),
        b.backlog == a.backlog || backlog_kept(a.backlog, b.backlog, Some(c)),
        d.backlog == b.backlog || backlog_kept(b.backlog, d.backlog, Some(c)),
        d.backlog.no_duplicates(),
    ensures
        ring_grew(a.backlog, d.backlog),
{
    reveal(crate::fair::ring_grew);
    reveal(crate::theorem::backlog_kept);
    if a.backlog != b.backlog && b.backlog != d.backlog {
        let n = a.backlog.len() as int;
        let x = b.backlog.last();
        let y = d.backlog.last();
        assert(b.backlog =~= a.backlog.push(x));
        assert(d.backlog =~= b.backlog.push(y));
        // a slot queued that is not `c` was in the ring already
        if x != c {
            assert(b.backlog.contains(x)) by {
                assert(b.backlog[n] == x);
            }
            let i = choose|i: int| 0 <= i < n && a.backlog[i] == x;
            assert(d.backlog[i] == x && d.backlog[n] == x);
        }
        if y != c {
            assert(d.backlog.contains(y)) by {
                assert(d.backlog[n + 1] == y);
            }
            assert(b.backlog.contains(y));
            let i = choose|i: int| 0 <= i < n + 1 && b.backlog[i] == y;
            assert(d.backlog[i] == y && d.backlog[n + 1] == y);
        }
        assert(x == c && y == c);
        assert(d.backlog[n] == c && d.backlog[n + 1] == c);
        assert(false);
    }
}

/// What is told of the connections over `Server::part`'s step.
proof fn lemma_part_told(v0: SpecServer, v2: SpecServer, v3: SpecServer, v4: SpecServer, now: u64, t: Option<ConnId>, c: ConnId)
    requires
        none_new(v2, v0),
        told_kept(v0, v2),
        told_kept(v2, v3),
        told_kept(v3, v4),
        v0.stop,
        match t {
            Some(c) => sent_polled(v3, c, now, v4),
            None => v4 == v3,
        },
        units_inv(v4),
        slots_sound(v4),
    ensures
        told_kept(v0, v4),
        ended_ok(v0, v4),
        v4.stop,
        v4.slots.contains_key(c) ==> v3.slots.contains_key(c) && (qs_told(v3.slots[c].q) ==> qs_told(v4.slots[c].q)) && (!conn_open(
            v3.slots[c].q,
        ) ==> !conn_open(v4.slots[c].q)),
{
    lemma_told_trans(v0, v2, v3);
    lemma_told_slot(v0, v3, c);
    lemma_told_slot(v3, v4, c);
    lemma_part_kept(v0, v3, v4, now, t);
}

/// The run over `Server::part`'s step: after the clock and the draw, after its unit and after its transmit.
proof fn lemma_part_runs(
    v: (SpecServer, SpecServer, SpecServer, SpecServer),
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    t: Option<ConnId>,
    now: u64,
)
    requires
        flushed(run, units, run.len() - 1),
        explained(v.0, run, units),
        explained(v.3, run4, units4),
        clocked_first(units, units2),
        ran(run, units, run2, units2, None),
        ran(run2, units2, run3, units3, Some(aside())),
        ran(run3, units3, run4, units4, None),
        t is Some,
        others_kept(v.0, t, v.1),
        others_kept(v.1, t, v.2),
        match t {
            Some(c) => sent_polled(v.2, c, now, v.3) && units4.len() > 1 && swept_at(run4, units4, units4.len() - 2, c),
            None => v.3 == v.2,
        },
    ensures
        ran(run, units, run3, units3, Some(aside())),
        clocked_first(units, units4),
        flushed(run4, units4, run4.len() - 1),
{
    lemma_ran_trans(run, units, run2, units2, run3, units3, None, Some(aside()));
    lemma_clocked_on(units, run2, units2, run3, units3, Some(aside()));
    lemma_clocked_on(units, run3, units3, run4, units4, None);
    assert(others_kept(v.0, t, v.2)) by {
        reveal(others_kept);
    }
    lemma_part_flushed((v.0, v.2, v.3), run, units, run3, units3, run4, units4, t, now);
}

/// A turn that begins after the request to stop.
proof fn lemma_stop_first(h: Seq<Ev>, e1: Ev, e2: Ev)
    requires
        exists|i: int| 0 <= i < h.len() && #[trigger] h[i] is Stop,
        e1 is Clock,
        e2 is Rand,
    ensures
        stop_read(h.push(e1).push(e2)),
{
    let h2 = h.push(e1).push(e2);
    let i = choose|i: int| 0 <= i < h.len() && #[trigger] h[i] is Stop;
    assert(h2[i] is Stop);
}

/// The history and the cost of `Server::part`'s step: a turn with no timer's half.
#[verifier::spinoff_prover]
proof fn lemma_part_done(
    v: (SpecServer, SpecServer, SpecServer, SpecServer),
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    now: u64,
    out: nat,
    e1: Ev,
    e2: Ev,
    b3: nat,
    bz: nat,
    used: nat,
)
    requires
        units_inv(v.0) && units_inv(v.3),
        v.1 == (SpecServer { hist: v.0.hist.push(e1).push(e2), last_now: now, ..v.0 }),
        e1 matches Ev::Clock { read, now: at, .. } && at == now && now == if read > v.0.last_now {
            read
        } else {
            v.0.last_now
        },
        e2 is Rand,
        explained(v.3, run, units),
        v.2.hist == v.1.hist,
        v.2.size <= v.1.size + 2 * size_step(),
        v.3.hist.len() >= v.2.hist.len(),
        v.3.hist.take(v.2.hist.len() as int) == v.2.hist,
        all_sent(v.3.hist, v.2.hist.len() as int, v.3.hist.len() as int),
        out == sent_since(v.2, v.3),
        used == if X_TURN() >= bz { (X_TURN() - bz) as nat } else { 0 },
        X_TURN() - b3 <= x_spare() + x_timer(v.1.size) + x_datagram(0, v.1.size + size_step()),
        b3 - bz <= x_drain() + x_transmit(out, v.2.size),
    ensures
        server_ok(v.3.hist, v.3.cfg),
        turn_events_ok(v.0.hist, v.3.hist, v.0.last_now),
        used <= x_turn(turn_in(v.0.hist, v.3.hist), turn_out(v.0.hist, v.3.hist), v.0.size),
        used <= X_TURN(),
{
    let (v0, v2, v3, v4) = v;
    let due = timer_due(v2, now);
    assert(timer_half(v2, v2)) by {
        reveal(timer_half);
        assert(units_frame(v2, v2, None));
        assert(v2.hist.take(v2.hist.len() as int) =~= v2.hist);
    }
    assert(v2.hist.subrange(v2.hist.len() as int, v2.hist.len() as int) =~= Seq::<Ev>::empty());
    lemma_half_hist(v2.hist, v3.hist, v4.hist, 0);
    lemma_x_mono(v2.size, v2.size + size_step());
    lemma_x_mono(v3.size, v2.size + 2 * size_step());
    lemma_turn_done(v0, v2, v2, v4, run, units, now, 0, 0, out, e1, e2, X_TURN(), bz, used);
}

/// `Server::part`'s two steps, its unit on slot `t` (`v.0` to `v.1`) and `t`'s transmit (to `v.2`), leave no output behind.
proof fn lemma_part_flushed(
    v: (SpecServer, SpecServer, SpecServer),
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    t: Option<ConnId>,
    now: u64,
)
    requires
        flushed(run0, units0, run0.len() - 1),
        explained(v.0, run0, units0),
        explained(v.2, run4, units4),
        ran(run0, units0, run3, units3, Some(aside())),
        ran(run3, units3, run4, units4, None),
        others_kept(v.0, t, v.1),
        match t {
            Some(c) => sent_polled(v.1, c, now, v.2) && units4.len() > 1 && swept_at(run4, units4, units4.len() - 2, c),
            None => v.2 == v.1,
        },
    ensures
        flushed(run4, units4, run4.len() - 1),
{
    lemma_others_sent(v.0, v.1, v.1, v.2, t, now);
    lemma_ran_trans(run0, units0, run3, units3, run4, units4, Some(aside()), None);
    lemma_flushed_on(v.0, run0, units0, v.2, run4, units4, t, Some(aside()));
}

/// The one draw of boot, and the route, Retry and reset keys copied from it into the caller's arrays: none is returned by
/// value, which would leave copies in the frames between. The pools are zeroed (tr-43); it cannot fail.
fn boot_keys<I: Io>(io: &mut I, sip: &mut [u8; 16], rkey: &mut [u8; 32], skey: &mut [u8; 16]) -> (r: Ghost<Seq<u8>>)
    ensures
        final(sip)@ == r@.subrange(OPEN_LEN as int, OPEN_LEN + 16),
        final(rkey)@ == r@.subrange(OPEN_LEN + 16, OPEN_LEN + 48),
        final(skey)@ == r@.subrange(OPEN_LEN + 48, OPEN_LEN + 64),
        kept(*old(io), *final(io)),
        final(io).seen() == old(io).seen().drew(r@),
        r@.len() == 2 * RAND_POOL,
{
    let mut pool = Pool::zero();
    let mut more = Pool::zero();
    io.random(&mut pool, &mut more);
    let ghost pool0 = pool@ + more@;
    key16_of(&pool, 0, sip);
    retry_key_of(&pool, rkey);
    key16_of(&pool, 48, skey);
    assert(sip@ =~= pool0.subrange(OPEN_LEN as int, OPEN_LEN + 16));
    assert(rkey@ =~= pool0.subrange(OPEN_LEN + 16, OPEN_LEN + 48));
    assert(skey@ =~= pool0.subrange(OPEN_LEN + 48, OPEN_LEN + 64));
    pool.wipe();
    more.wipe();
    assert(pool@ == zeroed(RAND_POOL as nat) && more@ == zeroed(RAND_POOL as nat));
    Ghost(pool0)
}

/// 16 octets of the secret part of the pool drawn at boot, from `at` on.
fn key16_of(pool: &Pool, at: usize, k: &mut [u8; 16])
    requires
        at <= 48,
    ensures
        final(k)@ == pool@.subrange(OPEN_LEN + at, OPEN_LEN + at + 16),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            at <= 48,
            forall|j: int| 0 <= j < i ==> k@[j] == pool.sec@[at + j],
        decreases 16 - i,
    {
        k[i] = pool.sec[at + i];
        i += 1;
    }
    assert(k@ =~= pool@.subrange(OPEN_LEN + at, OPEN_LEN + at + 16));
}

/// `U::boot` over boot's copies of the route, Retry and reset keys: booted or refused, the copies are zeroed (tr-43).
fn boot_units<'a, U: Units<'a>>(
    args: &[Vec<u8>],
    cert: &[u8],
    key: &[u8],
    sip: &mut [u8; 16],
    rkey: &mut [u8; 32],
    skey: &mut [u8; 16],
    cfg: &'a mut Option<ServerConfig>,
    Tracked(lv): Tracked<&mut Live>,
) -> (r: Result<U, LoadErr>)
    requires
        U::laid(),
    ensures
        within(*old(lv), *final(lv), m_units_boot(cert@.len(), key@.len()), m_units_boot(cert@.len(), key@.len())),
        final(sip)@ == zeroed(16),
        final(rkey)@ == zeroed(32),
        final(skey)@ == zeroed(16),
        r matches Ok(u) ==> u.view().cfg.retry_key == old(rkey)@ && u.view().cfg.reset_key == old(skey)@,
        r matches Ok(u) ==> u.wf() && booted(u.view()),
        r is Ok ==> config_of(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@)) is Some,
        r matches Err(e) ==> allowed_load_err(args@.map_values(|v: Vec<u8>| v@), files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@), e),
        r matches Ok(u) ==> u.view().cfg.chains == config_of(
            args@.map_values(|v: Vec<u8>| v@),
            files_of(args@.map_values(|v: Vec<u8>| v@), cert@, key@),
        )->Some_0.chains,
{
    let r = U::boot(args, cert, key, sip, rkey, skey, cfg, Tracked(lv));
    wipe16(sip);
    wipe32(rkey);
    wipe16(skey);
    r
}

/// The Retry token key: bytes 16 to 47 of the secret part of the pool drawn at boot.
fn retry_key_of(pool: &Pool, k: &mut [u8; 32])
    ensures
        final(k)@ == pool@.subrange(OPEN_LEN + 16, OPEN_LEN + 48),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            forall|j: int| 0 <= j < i ==> k@[j] == pool.sec@[16 + j],
        decreases 32 - i,
    {
        k[i] = pool.sec[16 + i];
        i += 1;
    }
    assert(k@ =~= pool@.subrange(OPEN_LEN + 16, OPEN_LEN + 48));
}

/// `lemma_ended_ok` from what a turn's halves keep of who was told.
proof fn lemma_told_ended(v0: SpecServer, v4: SpecServer)
    requires
        told_kept(v0, v4),
        units_inv(v4),
        crate::dropped::slots_sound(v4),
    ensures
        ended_ok(v0, v4),
{
    reveal(told_kept);
    lemma_ended_ok(v0, v4);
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
    asked: Seq<nat>,
)
    requires
        explained(v4, run4, units4),
        units_inv(v4),
        cost_ok(v0.hist, Res { conns: Seq::empty(), mem: 0, steps, asked: Seq::empty(), boot: 0 }),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        v0.size <= n_max(),
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        crate::theorem::mem_ok(v4),
        v4.slots.dom().finite(),
        mem == slots_mem(v4.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
    ensures
        cost_ok(v4.hist, Res { conns: Seq::empty(), mem: 0, steps: steps.push(used), asked: Seq::empty(), boot: 0 }),
        mem_bounded(Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used), asked, boot: 0 }),
        rested(v4),
{
    lemma_x_turn_size(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size);
    let r0 = Res { conns: Seq::empty(), mem: 0, steps, asked: Seq::empty(), boot: 0 };
    lemma_cost_turn(v0.hist, v4.hist, v0.last_now, r0, Res { steps: steps.push(used), ..r0 }, used);
    lemma_mem_bounded(v4, mem, tables, steps.push(used), asked);
    lemma_explained_held(v4, run4, units4);
    lemma_rested(v4);
}

/// `Server::part` with nothing to do: the server as it was, one aside later.
proof fn lemma_part_none(
    v0: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    led: Led,
    sched: Run,
    an: bool,
    mem: nat,
    tables: nat,
    steps: Seq<nat>,
    asked: Seq<nat>,
    boot: nat,
) -> (q: Run)
    requires
        crate::told_token::all_told(run, units),
        run_at(sched, v0, an),
        woven(sched, run, units),
        explained(v0, run, units),
        led_ok(run, units, led),
        flushed(run, units, run.len() - 1),
        units_inv(v0),
        crate::theorem::ids_own(v0),
        slots_sound(v0),
        ended_ok(v0, v0),
        view_sound(v0),
        crate::theorem::mem_ok(v0),
        v0.slots.dom().finite(),
        mem == slots_mem(v0.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
        params_ok(v0.cfg) && params_plain(v0.cfg) && params_wide(v0.cfg),
        key_drawn(v0.hist, v0.cfg),
        df_asked(v0.hist),
        cost_ok(v0.hist, Res { conns: Seq::empty(), mem: 0, steps, asked: Seq::empty(), boot: 0 }),
        peak_ok(v0.hist, asked),
        boot <= BOOT_MEM(),
    ensures
        run_at(q, v0, an) && run_aside(sched, q) && slot_at(q.ts) == slot_at(sched.ts) && asks_of(q.ts) == asks_of(sched.ts),
        backlog_served(q) && ended_dropped(q) && socket_asked(q) && woven(q, run, units) && sched_real(q, v0),
        placed(sched) ==> placed(q),
        part_quiet(v0.hist, v0.hist, v0.last_now, v0.last_now),
        accounted(v0.hist, v0.cfg),
        accounted_by(v0.hist, v0.cfg, Story { run, units, ls: led.0.ls }),
        goes_on(Story { run, units, ls: led.0.ls }, Story { run, units, ls: led.0.ls }),
        run.last() == v0,
        mem_bounded(Res { conns: slot_bytes(v0.slots), mem, steps, asked, boot }),
        cost_ok(v0.hist, Res { conns: slot_bytes(v0.slots), mem, steps, asked, boot }),
        mastered(q, v0.hist, v0.cfg, Story { run, units, ls: led.0.ls }, Res { conns: slot_bytes(v0.slots), mem, steps, asked, boot }),
{
    assert(v0.hist.take(v0.hist.len() as int) =~= v0.hist);
    lemma_grew_same(v0.backlog);
    lemma_ran_refl(v0, run, units);
    lemma_ran_idle(run, units, run, units, aside());
    lemma_part_quiet_same(v0.hist, v0.last_now);
    assert(crate::redue::no_issue(run, units, units.len() as int, units.len() as int)) by {
        reveal(crate::redue::no_issue);
    }
    let q = lemma_sched_part(sched, run, units, run, units, run, units, v0, an, v0.backlog, v0);
    lemma_one_opener(q, v0, run, units);
    lemma_story_told(v0, run, units, led);
    lemma_goes_refl(Story { run, units, ls: led.0.ls });
    lemma_mem_bounded(v0, mem, tables, steps, asked);
    theorem_master_led(q, v0, an, run, units, led, Res { conns: slot_bytes(v0.slots), mem, steps, asked, boot });
    q
}

/// `Server::part`'s books after its step (`part_work`): the schedule one aside later, the account gone on, and what the master says of both.
#[verifier::spinoff_prover]
proof fn lemma_part_end(
    v0: SpecServer,
    v4: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    led: Led,
    sched: Run,
    an: bool,
    mid: Seq<ConnId>,
    used: nat,
    more: nat,
    mem: nat,
    tables: nat,
    steps: Seq<nat>,
    asked: Seq<nat>,
    boot: nat,
) -> (r: (Run, Led))
    requires
        crate::told_token::all_told(run4, units4),
        // before
        run_at(sched, v0, an),
        woven(sched, run, units),
        explained(v0, run, units),
        led_ok(run, units, led),
        v0.size <= n_max(),
        key_drawn(v0.hist, v0.cfg),
        df_asked(v0.hist),
        cost_ok(v0.hist, Res { conns: Seq::empty(), mem: 0, steps, asked: Seq::empty(), boot: 0 }),
        peak_ok(v0.hist, asked),
        boot <= BOOT_MEM(),
        // the step
        ran(run, units, run3, units3, Some(aside())) && ran(run3, units3, run4, units4, None),
        clocked_first(units, units4),
        crate::redue::no_issue(run4, units4, units.len() as int, units4.len() as int),
        ring_grew(v0.backlog, mid) && ring_grew(mid, v4.backlog),
        aside_events(v0.hist, v4.hist, v0.last_now, v4.last_now),
        crate::fair::clocked(v0, v4) || v4.timers == v0.timers,
        ended_ok(v0, v4),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        turn_asked(v0.hist, v4.hist, more),
        v4.cfg == v0.cfg,
        // after
        explained(v4, run4, units4),
        flushed(run4, units4, run4.len() - 1),
        units_inv(v4),
        crate::theorem::ids_own(v4),
        timers_armed(v4) && slots_sound(v4) && slots_named(v4),
        crate::theorem::mem_ok(v4),
        v4.slots.dom().finite(),
        mem == slots_mem(v4.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
        params_ok(v4.cfg) && params_plain(v4.cfg) && params_wide(v4.cfg),
    ensures
        run_at(r.0, v4, an) && run_aside(sched, r.0) && slot_at(r.0.ts) == slot_at(sched.ts) && asks_of(r.0.ts) == asks_of(sched.ts),
        backlog_served(r.0) && ended_dropped(r.0) && socket_asked(r.0) && woven(r.0, run4, units4) && sched_real(r.0, v4),
        placed(sched) ==> placed(r.0),
        led_ok(run4, units4, r.1),
        accounted(v4.hist, v4.cfg),
        accounted_by(v4.hist, v4.cfg, Story { run: run4, units: units4, ls: r.1.0.ls }),
        goes_on(Story { run, units, ls: led.0.ls }, Story { run: run4, units: units4, ls: r.1.0.ls }),
        run4.last() == v4,
        rested(v4),
        key_drawn(v4.hist, v4.cfg),
        df_asked(v4.hist),
        cost_ok(v4.hist, Res { conns: Seq::empty(), mem: 0, steps: steps.push(used), asked: Seq::empty(), boot: 0 }),
        peak_ok(v4.hist, asked.push(more)),
        mem_bounded(Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used), asked: asked.push(more), boot }),
        mastered(r.0, v4.hist, v4.cfg, Story { run: run4, units: units4, ls: r.1.0.ls }, Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used), asked: asked.push(more), boot }),
{
    lemma_ran_prefix(run, units, run3, units3, Some(aside()));
    lemma_ran_prefix(run3, units3, run4, units4, None);
    let led4 = lemma_story_on(v0, run, units, led, v4, run4, units4);
    lemma_turn_books(v0, v4, run4, units4, steps, used, mem, tables, asked.push(more));
    lemma_peak_turn(v0.hist, v4.hist, v0.last_now, asked, more);
    lemma_turn_events_prefix(v0.hist, v4.hist, v0.last_now);
    lemma_key_kept(v0.hist, v4.hist, v0.cfg);
    let q = lemma_sched_part(sched, run, units, run3, units3, run4, units4, v0, an, mid, v4);
    lemma_one_opener(q, v4, run4, units4);
    lemma_story_told(v4, run4, units4, led4);
    theorem_master_led(q, v4, an, run4, units4, led4, Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used), asked: asked.push(more), boot });
    (q, led4)
}

/// The peak of the last turn, begun at `v0` with `mem` bytes held.
proof fn lemma_turn_peak(v0: SpecServer, h: Seq<Ev>, mem: nat, tables: nat, asked: Seq<nat>)
    requires
        crate::theorem::mem_ok(v0),
        v0.slots.dom().finite(),
        mem == slots_mem(v0.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
        peak_ok(h, asked),
        asked.len() > 0,
    ensures
        mem + asked.last() <= MEM_TOTAL() + TURN_MEM(),
{
    lemma_mem_bounded(v0, mem, tables, Seq::empty(), Seq::empty());
    let before = Res { conns: slot_bytes(v0.slots), mem, steps: Seq::empty(), asked: Seq::empty(), boot: 0 };
    let r = Res { conns: Seq::empty(), mem: 0, steps: Seq::empty(), asked, boot: 0 };
    theorem_peak_shipped(h, r, before, asked.len() - 1, asked.last());
}

/// What a whole turn keeps and what it cost, from its two halves.
proof fn lemma_turn_kept(
    v0: SpecServer,
    v4: SpecServer,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    steps: Seq<nat>,
    used: nat,
    mem: nat,
    tables: nat,
    asked: Seq<nat>,
)
    requires
        key_drawn(v0.hist, v0.cfg),
        df_asked(v0.hist),
        told_kept(v0, v4),
        crate::dropped::slots_sound(v4),
        explained(v4, run4, units4),
        units_inv(v4),
        cost_ok(v0.hist, Res { conns: Seq::empty(), mem: 0, steps, asked: Seq::empty(), boot: 0 }),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        v0.size <= n_max(),
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        crate::theorem::mem_ok(v4),
        v4.slots.dom().finite(),
        mem == slots_mem(v4.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
    ensures
        v4.hist.len() >= v0.hist.len(),
        v4.hist.take(v0.hist.len() as int) == v0.hist,
        key_drawn(v4.hist, v0.cfg),
        df_asked(v4.hist),
        ended_ok(v0, v4),
        cost_ok(v4.hist, Res { conns: Seq::empty(), mem: 0, steps: steps.push(used), asked: Seq::empty(), boot: 0 }),
        mem_bounded(Res { conns: slot_bytes(v4.slots), mem, steps: steps.push(used), asked, boot: 0 }),
        rested(v4),
{
    lemma_turn_books(v0, v4, run4, units4, steps, used, mem, tables, asked);
    lemma_turn_events_prefix(v0.hist, v4.hist, v0.last_now);
    lemma_key_kept(v0.hist, v4.hist, v0.cfg);
    lemma_told_ended(v0, v4);
}

/// A stopping server's step in the history: the clock read, the pool, then sends alone.
#[verifier::opaque]
pub open spec fn part_quiet(h0: Seq<Ev>, h1: Seq<Ev>, last0: u64, last1: u64) -> bool {
    if h1 == h0 {
        last1 == last0
    } else {
        &&& h1[h0.len() as int] matches Ev::Clock { now, .. } && now == last1
        &&& all_sent(h1, (h0.len() + 2) as int, h1.len() as int)
    }
}

proof fn lemma_part_quiet_same(h: Seq<Ev>, last: u64)
    ensures
        part_quiet(h, h, last, last),
{
    reveal(part_quiet);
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
        part_quiet(v0.hist, v4.hist, v0.last_now, v4.last_now),
{
    reveal(part_quiet);
    let n = v0.hist.len() as int;
    assert(v4.hist.take(n) =~= v4.hist.take(n + 2).take(n));
    assert(v4.hist.take(n) =~= v0.hist);
    assert(v4.hist[n] == v4.hist.take(n + 2)[n] && v4.hist[n + 1] == v4.hist.take(n + 2)[n + 1]);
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

/// `turn_events_ok` extends the history.
proof fn lemma_turn_events_prefix(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64)
    requires
        turn_events_ok(h0, h1, last_now),
    ensures
        h1.len() >= h0.len(),
        h1.take(h0.len() as int) == h0,
{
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

/// The turn's timer clause from its parts: the two observations, and what became of the timer the first half served.
proof fn lemma_turn_woke(v0: SpecServer, v2: SpecServer, v4: SpecServer, e1: Ev, now: u64, p: Seq<u8>, q: Seq<u8>, served: Option<ConnId>, at: ConnId)
    requires
        now < u64::MAX,
        v2 == (SpecServer { hist: v0.hist.push(e1).push(Ev::Rand { bytes: p + q }), last_now: now, ..v0 }),
        p.len() == RAND_POOL,
        match served {
            Some(c) => slot_due(v2, c, now) && !slot_due(v4, c, now),
            None => starved(p, v2.route, None),
        },
        v4.hist.len() >= v2.hist.len(),
        v4.hist.take(v2.hist.len() as int) == v2.hist,
        v4.last_now == now,
        slot_due(v2, at, now) && served is Some ==> served == Some(at),
    ensures
        woke_ok(v0, v4),
        served is Some ==> slot_looked(v0, v4, at),
{
    let n = v0.hist.len() as int;
    assert(v4.hist[n + 1] == v4.hist.take(n + 2)[n + 1]);
    if let Some(c) = served {
        assert(timer_served(v0, v4, c));
    } else {
        lemma_starved_first(p, q, v2.route, None);
    }
}

/// What `Server::part` keeps of the connections told and of those ended: its unit goes to `v3`, and its transmit to `v4` adds none.
proof fn lemma_part_kept(v0: SpecServer, v3: SpecServer, v4: SpecServer, now: u64, touched: Option<ConnId>)
    requires
        told_kept(v0, v3),
        told_kept(v3, v4),
        match touched {
            Some(c) => sent_polled(v3, c, now, v4),
            None => v4 == v3,
        },
        units_inv(v4),
        slots_sound(v4),
    ensures
        told_kept(v0, v4),
        ended_ok(v0, v4),
{
    if let Some(c) = touched {
        lemma_sent_polled(v3, c, now, v4);
    }
    assert(none_new(v3, v4));
    lemma_told_trans(v0, v3, v4);
    reveal(told_kept);
    lemma_ended_ok(v0, v4);
}

/// A draw's first pool is `starved` exactly when the draw is, read as one pool: every candidate lies in the first.
proof fn lemma_starved_first(p: Seq<u8>, q: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>)
    requires
        p.len() == RAND_POOL,
    ensures
        starved(p + q, t, od) == starved(p, t, od),
{
    assert forall|c: int| 0 <= c < n_cands() implies #[trigger] cand(p + q, c) == cand(p, c) by {
        assert(cand(p + q, c) =~= cand(p, c));
    }
    let all = vstd::set_lib::set_int_range(0, n_cands());
    assert forall|c: int| 0 <= c < n_cands() implies bad_cand(p + q, t, od, c) == bad_cand(p, t, od, c) by {
        assert(cand(p + q, c) == cand(p, c));
        if exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c) {
            let c2 = choose|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c);
            assert(cand(p + q, c2) == cand(p + q, c));
        }
        if exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p + q, c2) == cand(p + q, c) {
            let c2 = choose|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p + q, c2) == cand(p + q, c);
            assert(cand(p, c2) == cand(p, c));
        }
    }
    assert(all.filter(|c: int| bad_cand(p + q, t, od, c)) =~= all.filter(|c: int| bad_cand(p, t, od, c)));
}

/// The turn's history, its run and its cost, from its halves'.
#[verifier::spinoff_prover]
proof fn lemma_turn_done(
    v0: SpecServer,
    v2: SpecServer,
    vt: SpecServer,
    v4: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    now: u64,
    din: nat,
    out1: nat,
    out2: nat,
    e1: Ev,
    e2: Ev,
    bt: nat,
    bz: nat,
    used: nat,
)
    requires
        units_inv(v0),
        v2 == (SpecServer { hist: v0.hist.push(e1).push(e2), last_now: now, ..v0 }),
        e1 matches Ev::Clock { read, now: at, .. } && at == now && now == if read > v0.last_now {
            read
        } else {
            v0.last_now
        },
        e2 is Rand,
        explained(v4, run, units),
        timer_half(v2, vt),
        half_hist(vt.hist, v4.hist, din),
        din <= MAX_RECV,
        out1 == sent_since(v2, vt),
        out2 == sent_since(vt, v4),
        vt.size <= v2.size + 2 * size_step(),
        used == if X_TURN() >= bz { (X_TURN() - bz) as nat } else { 0 },
        X_TURN() - bt <= half_cost(timer_due(v2, now), v2.size, out1),
        bt - bz <= work_cost(vt.size, din, out2),
    ensures
        server_ok(v4.hist, v4.cfg),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        v4.hist.len() >= v2.hist.len(),
        v4.hist.take(v2.hist.len() as int) == v2.hist,
        v4.hist.take(v0.hist.len() as int) == v0.hist,
        used <= x_turn(turn_in(v0.hist, v4.hist), turn_out(v0.hist, v4.hist), v0.size),
        used <= X_TURN(),
{
    let due = timer_due(v2, now);
    let s = size_step();
    reveal(timer_half);
    assert(half_hist(v2.hist, vt.hist, 0));
    if !due {
        assert(vt.hist.subrange(v2.hist.len() as int, vt.hist.len() as int) =~= Seq::<Ev>::empty());
    }
    lemma_two_sum(due, din, out1, out2, v0.size, v0.size + s, vt.size, vt.size + 2 * s);
    lemma_turn_preserves(v0, v2, vt, v4, run, units, due, din, e1, e2, used);
    lemma_turn_events_prefix(v0.hist, v4.hist, v0.last_now);
}

/// The turn's wait: with nothing held, no timer due at `last_now` and no backlog, `recv` until the earliest deadline;
/// with a timer due, or with a backlog on the datagrams' turn, `recv` too but without waiting (its deadline is 0, past at any clock read);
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
        unslept_why(u.view(), held is Some, r.1@),
        dgrams_next || u.view().backlog.len() == 0 ==> r.0 is Some || nothing_came(r.2@),
        final(io).seen().asks == old(io).seen().asks + ask_seq(r.2@),
        // it waits only with an empty backlog, no request owed an answer and no timer due, and past no timer
        sleep_ok(u.view(), r.2@),
        held is Some ==> r.2@ is None,
{
    proof {
        reveal(sleep_ok);
        reveal(unslept_why);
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
    if backlog && !dgrams_next {
        return (None, Ghost(None), Ghost(None));
    }
    // a deadline gone at any clock read: the socket is asked, and nothing is waited for
    let until = if backlog || due {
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
    let ghost slept = if backlog || due {
        None
    } else {
        Some(dl)
    };
    (r, Ghost(slept), Ghost(ask))
}

/// `Server::part`'s unit: `Units::part` and the shell's calls on the slot after it, explained, with budget left for the
/// `transmit` that follows.
#[verifier::spinoff_prover]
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
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        old(u).view().stop,
        old(u).view().slots.contains_key(c),
        end ==> qs_told(old(u).view().slots[c].q),
        clock_read(old(u).view().hist),
        stop_read(old(u).view().hist),
        old(b).n() >= x_half_max(),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(aside())),
        // no transmit and no timer among the units it added
        crate::served_run::dry(r.1@, units@, r.2@),
        final(u).view().stop,
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        told_kept(old(u).view(), final(u).view()),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        final(u).view().slots.contains_key(c) ==> qs_told(final(u).view().slots[c].q) && (end ==> !conn_open(
            final(u).view().slots[c].q,
        )),
        r.0 == Some(c) && final(u).view().slots.contains_key(c),
        others_kept(old(u).view(), r.0, final(u).view()),
        units_frame(old(u).view(), final(u).view(), Some(c)),
        final(u).view().backlog.no_duplicates(),
        final(u).view().size <= old(u).view().size + size_step(),
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
        final(b).n() >= x_drain() + x_transmit(out_max(), final(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_unit_part(),
        crate::order::kept(run@, units@, r.1@, r.2@),
{
    let ghost v0 = u.view();
    proof {
        u.lemma_wf();
        lemma_unit_budget(v0, 0);
        lemma_x_mono(v0.size, n_max());
        assert(u.size() == v0.size);
    }
    let (t, Ghost(tc), Ghost(vs)) = u.part(c, end, now, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut r3 = Seq::<SpecServer>::empty();
    let ghost mut u3 = Seq::<Unit>::empty();
    proof {
        u.lemma_wf();
        lemma_others_frame(v0, t, v3);
        let (x, z) = lemma_part_run(v0, run@, units@, c, end, now, tc, vs);
        r3 = x;
        u3 = z;
        lemma_x_mono(v0.size, n_max());
        lemma_x_mono(v3.size, n_max());
        reveal(told_kept);
    }
    (t, Ghost(r3), Ghost(u3))
}

/// The turn's two observations: the clock, made monotone, and the random pool.
fn observe<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    last_now: u64,
    io: &mut I,
    slept: Ghost<Option<Option<u64>>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
) -> (r: (u64, Pool, Pool, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Ev>, Ghost<Ev>))
    requires
        old(u).wf(),
        last_now == old(u).view().last_now,
        explained(old(u).view(), run@, units@),
        clocked_ok(old(u).view(), slept@),
        slept@ is Some ==> crate::requests::at_rest(old(u).view()),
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
        explained(final(u).view(), r.3@, r.4@),
        ran(run@, units@, r.3@, r.4@, None),
        clocked_first(units@, r.4@),
        r.5@ matches Ev::Clock { read, now, slept: w } && w == slept@ && now == r.0 && now == if read > last_now {
            read
        } else {
            last_now
        },
        r.6@ == (Ev::Rand { bytes: r.1@ + r.2@ }),
        at_draw(final(u).view().hist, r.3@, r.4@, 0, r.1@, r.2@),
        told_kept(old(u).view(), final(u).view()),
        final(u).view() == (SpecServer {
            hist: old(u).view().hist.push(r.5@).push(r.6@),
            last_now: r.0,
            ..old(u).view()
        }),
        crate::marks::turn_start(r.3@, r.4@, old(u).view()),
        r.3@.len() == run@.len() + 2,
        r.3@.len() > 0 && r.3@.last() == final(u).view(),
        crate::order::clean(r.3@, r.4@),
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
    let mut pool = Pool::zero();
    let mut more = Pool::zero();
    io.random(&mut pool, &mut more);
    let ghost e2 = Ev::Rand { bytes: pool@ + more@ };
    u.record(Ghost(e2));
    let ghost v2 = u.view();
    proof {
        lemma_unit_preserves_observe(v1, run@.push(v1), units@.push(Unit::Observe { e: e1 }), e2, v2);
        assert(v2.hist.take(v2.hist.len() - 1) =~= v1.hist && v1.hist.last() == e1);
        lemma_draw_start(v2.hist, run@.push(v1).push(v2), units@.push(Unit::Observe { e: e1 }).push(Unit::Observe { e: e2 }), pool@, more@);
        lemma_told_trans(v0, v1, v2);
        let (r1, u1) = (run@.push(v1), units@.push(Unit::Observe { e: e1 }));
        lemma_ran_push(v0, run@, units@, Unit::Observe { e: e1 }, v1, None);
        lemma_ran_push(v1, r1, u1, Unit::Observe { e: e2 }, v2, None);
        lemma_ran_trans(run@, units@, r1, u1, r1.push(v2), u1.push(Unit::Observe { e: e2 }), None, None);
        lemma_tally_seen(old(io).seen(), v0.hist, e1, old(io).seen().read(read));
        lemma_tally_seen(old(io).seen().read(read), v1.hist, e2, io.seen());
        reveal(crate::compose::explained);
        assert(v1.slots == v0.slots);
    }
    (
        now,
        pool,
        more,
        Ghost(run@.push(v1).push(v2)),
        Ghost(units@.push(Unit::Observe { e: e1 }).push(Unit::Observe { e: e2 })),
        Ghost(e1),
        Ghost(e2),
    )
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

/// What the second half may need covers its unit.
proof fn lemma_step_room<'a, U: Units<'a>>(u: &U, din: nat)
    requires
        u.wf(),
        din <= MAX_RECV,
    ensures
        u.size() == u.view().size,
        x_datagram(din, u.view().size) <= x_datagram(MAX_RECV as nat, n_max()) <= x_half_max(),
        x_pump(u.view().size) <= x_datagram(0, u.view().size) <= x_datagram(din, u.view().size),
{
    u.lemma_wf();
    let n = u.view().size;
    lemma_x_mono(n, n_max());
    let c = c_turn_byte();
    assert(c * (din + 1) <= c * (MAX_RECV as nat + 1) && c * (0nat + 1) <= c * (din + 1)) by (nonlinear_arith)
        requires
            din <= MAX_RECV,
    ;
}

/// A timer unit's run and history, its slot tail included, by the part of the draw it takes (`drew_at`): 0, on the draw's first
/// pool `p0`, as redrawn (`p`); 3, ahead of the work, and 2, served again after it, on a later part of what the first left.
#[verifier::spinoff_prover]
proof fn lemma_timer_run(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    now: u64,
    p0: Seq<u8>,
    p: Seq<u8>,
    m: Seq<u8>,
    part: int,
    c: ConnId,
    vs: Seq<SpecServer>,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        slots_sound(v),
        part == 0 || part == 2 || part == 3,
        at_draw(v.hist, run, units, if part == 0 { 0int } else if part == 3 { 1int } else { 3 }, p0, m),
        if part != 0 {
            p == p0 && unit_ok(v, Unit::Timer { now, rnd: rand_of(if part == 2 { again_of(p) } else { ahead_of(p) }) }, vs[0])
        } else {
            drawn_pool(p, p0) && (unit_ok(v, Unit::Timer { now, rnd: rand_of(p) }, vs[0]) && part_fresh(p, v.route) || unit_ok(
                v, Unit::Deferred { pool: p0 }, vs[0]))
        },
        put ==> !again && unit_ok(v, Unit::Deferred { pool: p0 }, vs[0]),
        unit_served(v, c, vs),
        slot_tail(c, vs),
        crate::order::clean(run, units),
    ensures
        explained(vs.last(), r.0, r.1),
        ran(run, units, r.0, r.1, None),
        at_draw(vs.last().hist, r.0, r.1, part_ord(part) + 1, p, m),
        told_kept(v, vs.last()),
        vs.last().hist == v.hist,
        put ==> units.len() < r.1.len() && units.len()
            < r.0.len() && r.0[units.len() as int] == v && r.1[units.len() as int] == (Unit::Deferred { pool: p0 }),
{
    let z = if part == 0 { 0int } else if part == 3 { 1int } else { 3 };
    let y = part_ord(part) + 1;
    let rnd = if part == 0 { rand_of(p) } else { rand_of(if part == 2 { again_of(p) } else { ahead_of(p) }) };
    let timer = unit_ok(v, Unit::Timer { now, rnd }, vs[0]);
    let u = if timer { Unit::Timer { now, rnd } } else { Unit::Deferred { pool: p0 } };
    let (run1, units1) = (run.push(vs[0]), units.push(u));
    lemma_draw_seen(v.hist, run, units, z, p0, m);
    assert(vs[0].hist == v.hist);
    lemma_quiet_same(v.hist);
    lemma_explained_len(v, run, units);
    if timer {
        if part != 0 {
            assert(rnd.conn =~= p.subrange(timer_off(part), timer_off(part) + RAND_LEN));
        }
        lemma_draw_unit(v.hist, run, units, z, p0, m, u, part, p, m, vs[0]);
        lemma_unit_preserves_timer(v, run, units, now, rnd, vs[0]);
    } else {
        lemma_unit_preserves_deferred(v, run, units, p0, vs[0]);
        lemma_taken_rest(run, units, u, vs[0]);
        lemma_kept_draw(v.hist, run, units, v.hist, run1, units1);
        lemma_draw_on(v.hist, run, units, v.hist, run1, units1, z, y, p0, p, m);
    }
    let r = lemma_unit_preserves_tail(run1, units1, c, vs);
    lemma_kept_draw(v.hist, run1, units1, v.hist, r.0, r.1);
    lemma_draw_on(v.hist, run1, units1, v.hist, r.0, r.1, y, y, p, p, m);
    lemma_told_trans(v, vs[0], vs.last());
    lemma_ran_unit(v, run, units, u, vs, r.0, r.1, c, None);
    if put {
        reveal(crate::compose::explained);
        crate::marks::lemma_ran_prefix(run1, units1, r.0, r.1, None);
        assert(r.0[units.len() as int] == r.0.take(run1.len() as int)[units.len() as int]);
        assert(r.1[units.len() as int] == r.1.take(units1.len() as int)[units.len() as int]);
    }
    r
}

proof fn lemma_quiet_same(h: Seq<Ev>)
    ensures
        quiet_on(h, h),
{
    assert(h.take(h.len() as int) =~= h);
}

proof fn lemma_explained_len(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
    ensures
        run.len() == units.len() + 1,
        run.last() == v,
{
    reveal(explained);
}

/// Work after the timer's half, on the draw's second pool, as redrawn (`m2`), with its slot tail: the draw it leaves.
proof fn lemma_work_drew(
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    p: Seq<u8>,
    m: Seq<u8>,
    m2: Seq<u8>,
    u: Unit,
    c: ConnId,
    vs: Seq<SpecServer>,
    r: (Seq<SpecServer>, Seq<Unit>),
)
    requires
        run.len() == units.len() + 1 && run.last() == v,
        at_draw(v.hist, run, units, 2, p, m),
        turn_on(v.hist, vs[0].hist),
        vs.last().hist == vs[0].hist,
        match u {
            Unit::Datagram { rnd, .. } => rest_kept(m2, m) && rnd == rand_of(m2),
            Unit::Pump { rnd, .. } => drawn_pool(m2, m) && rnd == rand_of(m2),
            Unit::Dropped { pool, .. } => pool == m,
            _ => !draws(u),
        },
        none_drew(run.push(vs[0]), units.push(u), r.0, r.1),
    ensures
        at_draw(vs.last().hist, r.0, r.1, 3, p, m),
{
    let (run1, units1, h1) = (run.push(vs[0]), units.push(u), vs[0].hist);
    if draws(u) {
        lemma_draw_unit(v.hist, run, units, 2, p, m, u, 1, p, m2, vs[0]);
    } else {
        lemma_taken_rest(run, units, u, vs[0]);
        lemma_draw_drop(v.hist, run, units, h1, run1, units1, p, m);
    }
    lemma_quiet_same(h1);
    lemma_kept_draw(h1, run1, units1, h1, r.0, r.1);
    lemma_draw_on(h1, run1, units1, h1, r.0, r.1, 3, 3, p, p, m);
}

/// The same for a stopping server's step on `c`.
proof fn lemma_part_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, end: bool, now: u64, tc: ConnId, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        unit_ok(v, Unit::Part { c, end, now }, vs[0]),
        unit_served(v, tc, vs),
        slot_tail(tc, vs),
        clock_read(v.hist),
        stop_read(v.hist),
    ensures
        explained(vs.last(), r.0, r.1),
        ran(run, units, r.0, r.1, Some(aside())),
        crate::served_run::dry(r.0, units, r.1),
        told_kept(v, vs.last()),
        told_kept(v, vs[0]),
        told_kept(vs[0], vs.last()),
        vs.last().hist == vs[0].hist,
        crate::order::kept(run, units, r.0, r.1),
{
    lemma_unit_preserves_part(v, run, units, c, end, now, vs[0]);
    let r = lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Part { c, end, now }), tc, vs);
    lemma_told_trans(v, vs[0], vs.last());
    let u = Unit::Part { c, end, now };
    lemma_ran_unit(v, run, units, u, vs, r.0, r.1, tc, Some(aside()));
    lemma_explained_len(v, run, units);
    lemma_work_dry(run, units, u, vs[0], r.0, r.1);
    r
}

/// A work's unit and its tail are no transmit and no timer.
proof fn lemma_work_dry(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, w: SpecServer, r0: Seq<SpecServer>, r1: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        !(u is Timer) && !(u is Transmit),
        ran(run.push(w), units.push(u), r0, r1, None),
        forall|k: int| units.push(u).len() <= k < r1.len() ==> #[trigger] r1[k] is Slot,
    ensures
        crate::served_run::dry(r0, units, r1),
{
    assert(units.push(u).len() <= r1.len() && r1.take(units.push(u).len() as int) == units.push(u) && run.push(w).len() <= r0.len() && r0.take(run.push(w).len() as int) == run.push(w)) by {
        reveal(ran);
        reveal(crate::compose::ran_part);
    }
    crate::served_run::lemma_dry_refl(run, units);
    crate::served_run::lemma_dry_push(run, w, units, units, u);
    crate::served_run::lemma_dry_slots(run.push(w), units, units.push(u), r0, r1);
}

/// The same for a backlog step.
#[verifier::spinoff_prover]
proof fn lemma_pump_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, p: Seq<u8>, p0: Seq<u8>, m2: Seq<u8>, c: ConnId, vs: Seq<SpecServer>, t: Turn) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        match t.pumped {
            Some(x) => x == c && unit_ok(v, Unit::Pump { now, rnd: rand_of(m2) }, vs[0]) && works_as(v, Unit::Pump { now, rnd: rand_of(m2) }, vs[0], t)
                && tail_served(c, vs),
            None => unit_ok(v, Unit::Deferred { pool: p0 }, vs[0]) && !(t.src is Datagram),
        },
        unit_served(v, c, vs),
        slot_tail(c, vs),
        at_draw(v.hist, run, units, 2, p, p0),
        drawn_pool(m2, p0),
        slots_sound(v),
        t.pumped is Some ==> timers_run(v, c, now),
    ensures
        explained(vs.last(), r.0, r.1),
        ran(run, units, r.0, r.1, Some(t)),
        crate::served_run::dry(r.0, units, r.1),
        at_draw(vs.last().hist, r.0, r.1, 3, p, p0),
        told_kept(v, vs.last()),
        vs.last().hist == v.hist,
        v.slots.contains_key(c) ==> crate::redue::no_issue(r.0, r.1, units.len() as int, r.1.len() as int),
        crate::order::kept(run, units, r.0, r.1),
{
    let rnd = rand_of(m2);
    let u = if t.pumped is Some { Unit::Pump { now, rnd } } else { Unit::Deferred { pool: p0 } };
    lemma_draw_seen(v.hist, run, units, 2, p, p0);
    lemma_explained_len(v, run, units);
    assert(vs[0].hist == v.hist);
    lemma_quiet_same(v.hist);
    if t.pumped is Some {
        lemma_draw_unit(v.hist, run, units, 2, p, p0, u, 1, p, m2, vs[0]);
    }
    if t.pumped is Some {
        // the step moved the backlog's head and no other
        assert(worked_run(v, u, vs[0])) by {
            reveal(head_pumped);
            reveal(moved_run);
        }
    }
    let r = if t.pumped is Some {
        lemma_unit_preserves_pump(v, run, units, now, rnd, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Pump { now, rnd }), c, vs)
    } else {
        lemma_unit_preserves_deferred(v, run, units, p0, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Deferred { pool: p0 }), c, vs)
    };
    lemma_work_drew(v, run, units, p, p0, m2, u, c, vs, r);
    lemma_work_dry(run, units, if t.pumped is Some { Unit::Pump { now, rnd } } else { Unit::Deferred { pool: p0 } }, vs[0], r.0, r.1);
    lemma_told_trans(v, vs[0], vs.last());
    if t.pumped is Some {
        lemma_ran_pump(v, run, units, Unit::Pump { now, rnd }, vs, r.0, r.1, c, t);
    } else {
        let u = Unit::Deferred { pool: p0 };
        lemma_ran_unit(v, run, units, u, vs, r.0, r.1, c, Some(t));
    }
    if v.slots.contains_key(c) {
        reveal(crate::units::unit_served);
        reveal(crate::compose::explained);
        let w = if t.pumped is Some { Unit::Pump { now, rnd } } else { Unit::Deferred { pool: p0 } };
        crate::marks::lemma_tail_no_issue(v, run, units, w, c, vs, r.0, r.1);
    }
    r
}

/// Where unit `u` and the views on its two sides are in a run that went on from it.
#[verifier::spinoff_prover]
proof fn lemma_unit_stands(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, w: SpecServer, r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        ran(run.push(w), units.push(u), r.0, r.1, None),
    ensures
        r.1.len() > units.len(),
        r.0[units.len() as int] == v,
        r.0[units.len() as int + 1] == w,
        r.1[units.len() as int] == u,
{
    lemma_explained_len(v, run, units);
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert(r.0.take(run.len() as int + 1) == run.push(w) && r.1.take(units.len() as int + 1) == units.push(u));
    assert(r.0[units.len() as int] == r.0.take(run.len() as int + 1)[units.len() as int]);
    assert(r.0[units.len() as int + 1] == r.0.take(run.len() as int + 1)[units.len() as int + 1]);
    assert(r.1[units.len() as int] == r.1.take(units.len() as int + 1)[units.len() as int]);
}

/// The same for a datagram.
#[verifier::spinoff_prover]
proof fn lemma_dgram_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, d: Seq<u8>, from: Addr, now: u64, p: Seq<u8>, p0: Seq<u8>, m2: Seq<u8>, c: ConnId, vs: Seq<SpecServer>, t: Turn) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        dispatch_ok(v, d, from, now, rand_of(m2), vs[0]) || unit_ok(v, Unit::Dropped { d, from, now, pool: p0 }, vs[0]),
        unit_served(v, c, vs),
        slot_tail(c, vs),
        at_draw(v.hist, run, units, 2, p, p0),
        drawn_pool(m2, p0) || lent_to(v, d, p0, m2),
        t.src is Datagram && t.pumped is None,
        d.len() <= MAX_RECV,
        admitted_ok(v, vs[0]),
        slots_sound(v),
        routes_held(v),
        tokens_synced(v),
        forall|x: ConnId| route_spec(v.route, d) == quic::route::SpecRoute::Existing(x) ==> #[trigger] timers_run(v, x, now),
    ensures
        explained(vs.last(), r.0, r.1),
        ran(run, units, r.0, r.1, Some(t)),
        crate::served_run::dry(r.0, units, r.1),
        at_draw(vs.last().hist, r.0, r.1, 3, p, p0),
        told_kept(v, vs.last()),
        unit_hist(v.hist, vs.last().hist, d.len()),
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, vs.last().hist),
        v.slots.contains_key(c) ==> crate::redue::no_issue(r.0, r.1, units.len() as int, r.1.len() as int),
        // where the datagram's unit is, its tail behind it
        r.1.len() > units.len() && r.0[units.len() as int] == v && r.0[units.len() as int + 1] == vs[0],
        dispatch_ok(v, d, from, now, rand_of(m2), vs[0]) ==> r.1[units.len() as int] == (Unit::Datagram { d, from, now, rnd: rand_of(m2) }),
        !dispatch_ok(v, d, from, now, rand_of(m2), vs[0]) ==> r.1[units.len() as int] is Dropped,
        forall|k: int| units.len() < k < r.1.len() ==> #[trigger] r.1[k] == (Unit::Slot { c }),
        clock_read(vs.last().hist),
        vs.last().hist == vs[0].hist,
        crate::order::kept(run, units, r.0, r.1),
{
    hide(dispatch_ok);
    let rnd = rand_of(m2);
    let u = if dispatch_ok(v, d, from, now, rnd, vs[0]) {
        Unit::Datagram { d, from, now, rnd }
    } else {
        Unit::Dropped { d, from, now, pool: p0 }
    };
    lemma_draw_seen(v.hist, run, units, 2, p, p0);
    lemma_explained_len(v, run, units);
    lemma_dgram_quiet(v, d, from, now, rnd, p0, vs[0]);
    lemma_draw_unit(v.hist, run, units, 2, p, p0, u, 1, p, m2, vs[0]);
    let r = if dispatch_ok(v, d, from, now, rnd, vs[0]) {
        lemma_dgram_taken(v, d, p0, m2);
        assert(worked_run(v, u, vs[0])) by {
            reveal(routed_run);
        }
        lemma_unit_preserves_datagram(v, run, units, d, from, now, rnd, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Datagram { d, from, now, rnd }), c, vs)
    } else {
        lemma_unit_preserves_dropped(v, run, units, d, from, now, p0, vs[0]);
        lemma_unit_preserves_tail(run.push(vs[0]), units.push(Unit::Dropped { d, from, now, pool: p0 }), c, vs)
    };
    lemma_work_drew(v, run, units, p, p0, m2, u, c, vs, r);
    lemma_explained_len(v, run, units);
    lemma_work_dry(run, units, u, vs[0], r.0, r.1);
    lemma_told_trans(v, vs[0], vs.last());
    lemma_ran_unit(v, run, units, u, vs, r.0, r.1, c, Some(t));
    lemma_unit_stands(v, run, units, u, vs[0], r);
    r
}

/// Where unit `u` and the views on its two sides are in a run that went on from it.
#[verifier::spinoff_prover]
proof fn lemma_unit_stands(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, w: SpecServer, r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        ran(run.push(w), units.push(u), r.0, r.1, None),
    ensures
        r.1.len() > units.len(),
        r.0[units.len() as int] == v,
        r.0[units.len() as int + 1] == w,
        r.1[units.len() as int] == u,
{
    lemma_explained_len(v, run, units);
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert(r.0.take(run.len() as int + 1) == run.push(w) && r.1.take(units.len() as int + 1) == units.push(u));
    assert(r.0[units.len() as int] == r.0.take(run.len() as int + 1)[units.len() as int]);
    assert(r.0[units.len() as int + 1] == r.0.take(run.len() as int + 1)[units.len() as int + 1]);
    assert(r.1[units.len() as int] == r.1.take(units.len() as int + 1)[units.len() as int]);
}

/// Where the datagram's random input comes from.
proof fn lemma_dgram_taken(v: SpecServer, d: Seq<u8>, p0: Seq<u8>, m2: Seq<u8>)
    requires
        work_pool(v.hist, p0),
        drawn_pool(m2, p0) || lent_to(v, d, p0, m2),
    ensures
        rnd_taken(v, d, rand_of(m2)),
{
    let q = choose|q: int| #[trigger] half_at(v.hist, q, false, p0);
    if drawn_pool(m2, p0) {
        assert(work_drew(v.hist, q, rand_of(m2)));
    } else {
        assert(rnd_lent(v, d, q, rand_of(m2)));
    }
}

/// A datagram's events are neither a clock read nor a draw.
proof fn lemma_dgram_quiet(v: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, p0: Seq<u8>, new: SpecServer)
    requires
        dispatch_ok(v, d, from, now, rnd, new) || unit_ok(v, Unit::Dropped { d, from, now, pool: p0 }, new),
    ensures
        turn_on(v.hist, new.hist),
{
    let e = Ev::Recv { now, from, bytes: d };
    if dispatch_ok(v, d, from, now, rnd, new) {
        lemma_dispatch_moves(v, d, from, now, rnd, new);
    } else {
        lemma_dropped_hist(v, d, from, now, p0, new);
    }
    lemma_heard_on(v.hist, e, new.hist);
}

proof fn lemma_dropped_hist(v: SpecServer, d: Seq<u8>, from: Addr, now: u64, p0: Seq<u8>, new: SpecServer)
    requires
        unit_ok(v, Unit::Dropped { d, from, now, pool: p0 }, new),
    ensures
        dispatch_hist(v.hist, Ev::Recv { now, from, bytes: d }, new.hist),
{
    assert(new.hist.take(v.hist.len() as int + 1) =~= new.hist);
}

proof fn lemma_heard_on(h: Seq<Ev>, e: Ev, h2: Seq<Ev>)
    requires
        dispatch_hist(h, e, h2),
        e is Recv,
    ensures
        turn_on(h, h2),
{
    let n = h.len() as int;
    assert(h2.take(n + 1)[n] == h2[n]);
    assert(h.push(e)[n] == e);
    assert(h2.take(n) =~= h) by {
        assert forall|i: int| 0 <= i < n implies h2[i] == h[i] by {
            assert(h2.take(n + 1)[i] == h2[i]);
        }
    }
}

/// From `a` to `b`, no connection but `t` was changed and left open (the one told of a stateless reset drains, RFC 9000
/// Connection `j` is there and is not open.
#[verifier::opaque]
pub open spec fn ended_at(v: SpecServer, j: ConnId) -> bool {
    v.slots.contains_key(j) && !conn_open(v.slots[j].q)
}

/// §10.3.1).
#[verifier::opaque]
pub open spec fn others_hushed(a: SpecServer, t: Option<ConnId>, b: SpecServer) -> bool {
    forall|c: ConnId| t != Some(c) && #[trigger] b.slots.contains_key(c) && a.slots.contains_key(c) ==> b.slots[c] == a.slots[c]
        || !conn_open(b.slots[c].q)
}

/// The shell's own work after the unit changes `t` alone.
proof fn lemma_hushed_on(a: SpecServer, b: SpecServer, c: SpecServer, t: Option<ConnId>)
    requires
        others_hushed(a, t, b),
        others_kept(b, t, c),
    ensures
        forall|d: ConnId| #[trigger] c.slots.contains_key(d) && a.slots.contains_key(d) && c.slots[d] != a.slots[d] && conn_open(c.slots[d].q)
            ==> t == Some(d),
{
    reveal(others_hushed);
    reveal(others_kept);
}

proof fn lemma_hushed_kept(a: SpecServer, t: Option<ConnId>, b: SpecServer)
    requires
        others_kept(a, t, b),
    ensures
        others_hushed(a, t, b),
{
    reveal(others_hushed);
    reveal(others_kept);
}

/// A backlog step (`held`: a datagram waits too). `r.4`: it was not put off.
#[verifier::spinoff_prover]
fn backlog_step<'a, U: Units<'a>>(
    u: &mut U,
    now: u64,
    pool: &mut Pool,
    Ghost(p): Ghost<Seq<u8>>,
    Ghost(held): Ghost<bool>,
    dgrams_next: Ghost<bool>,
    ask: Ghost<Option<Ask>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>, bool))
    requires
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 2, p, old(pool)@),
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        old(u).view().backlog.len() > 0,
        !(dgrams_next@ && held),
        dgrams_next@ ==> nothing_came(ask@),
        timers_run(old(u).view(), old(u).view().backlog[0], now),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(r.3@)),
        crate::served_run::dry(r.1@, units@, r.2@),
        at_draw(final(u).view().hist, r.1@, r.2@, 3, p, old(pool)@),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        work_fair(dgrams_next@, r.3@, if r.4 { true } else { dgrams_next@ }),
        r.3@.fore == old(u).view().backlog,
        r.3@.mid == final(u).view().backlog,
        flush_over(run@, units@, r.1@, r.2@, r.0),
        timer_kept(old(u).view(), now, r.0, final(u).view()),
        others_kept(old(u).view(), r.0, final(u).view()),
        r.3@.ask == ask@,
        r.3@.src == Src::Backlog,
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, 0),
        cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        // the ring's head, and no other connection
        r.0 matches Some(c) ==> c == old(u).view().backlog[0],
        old(b).n() - final(b).n() <= x_datagram(0, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_unit_pump(),
        r.0 matches Some(c) && old(u).view().slots.contains_key(c) ==> crate::redue::no_issue(r.1@, r.2@, units@.len() as int, r.2@.len() as int),
        crate::order::kept(run@, units@, r.1@, r.2@),
{
    proof {
        reveal(others_hushed);
    }
    let ghost v2 = u.view();
    proof {
        lemma_step_room(u, 0);
        assert(slots_sound(v2)) by {
            u.lemma_wf();
        }
    }
    let ghost p0 = pool@;
    let ((c, Ghost(tc), Ghost(vs)), pumped) = u.pump(now, pool, Tracked(b));
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        lemma_timer_kept(v2, now, (c, Ghost(tc), Ghost(vs)), v3);
        lemma_drawn_after(v2.route, v3.route, pool@, p0, N_RANGES as int);
    }
    let ghost tn = turn_of_unit(Src::Backlog, pumped, tc, v2.backlog, v3.backlog, ask@);
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    proof {
        let (a, z) = lemma_pump_run(v2, run@, units@, now, p, p0, pool@, tc, vs, tn);
        rt = a;
        ut = z;
        lemma_explained_len(v2, run@, units@);
        lemma_explained_len(v3, rt, ut);
        lemma_flush_step(v2, run@, units@, v3, rt, ut, c, Some(tn));
    }
    proof {
        lemma_unit_fair(v2.backlog, dgrams_next@, held, ask@, Src::Backlog, pumped, tc, v3.backlog);
        lemma_unit_tied(v2, now, p0, rand_of(pool@), Src::Backlog, pumped, (c, Ghost(tc), Ghost(vs)), v3, ask@);
    }
    (c, Ghost(rt), Ghost(ut), Ghost(tn), pumped)
}

proof fn lemma_told_ok(v: SpecServer, j: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer)
    requires
        now == v.last_now,
        d.len() <= MAX_RECV,
        crate::told_token::told_step(v, j, d, from, now, new),
        clock_read(v.hist),
        v.hist.len() > 0 && v.hist.last() == (Ev::Recv { now, from, bytes: d }),
        slots_sound(v),
        admitted_ok(v, new),
    ensures
        step_ok(v, Unit::Told { c: j, d, from, now }, new),
        new.hist == v.hist,
        new.cfg == v.cfg,
{
    assert(new.hist.take(v.hist.len() as int) =~= v.hist);
    assert forall|c: ConnId| v.slots.contains_key(c) && new.slots.contains_key(c) implies #[trigger] conn_moved(cert_names(v.cfg), v.slots[c].q, new.slots[c].q) by {
        if c != j {
            assert(new.slots[c] == v.slots[c]);
        }
    }
}

/// The `Told` pushed on the run follows its datagram.
#[verifier::spinoff_prover]
proof fn lemma_told_follows(run: Seq<SpecServer>, units: Seq<Unit>, j: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, i: int, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        0 <= i < units.len(),
        units[i] == (Unit::Datagram { d, from, now, rnd }),
        crate::told_token::tell_due(run[i], d, from, run[i + 1]) == Some(j),
        forall|k: int| i < k < units.len() ==> #[trigger] units[k] is Slot,
        run.last().slots.contains_key(j) && new.slots.contains_key(j),
        crate::exact::reset_now(Some(run.last().slots[j].q), new.slots[j].q, d),
    ensures
        crate::told_token::told_follows(run.push(new), units.push(Unit::Told { c: j, d, from, now }), units.len() as int),
        crate::told_token::told_follows_at(run.push(new), units.push(Unit::Told { c: j, d, from, now }), units.len() as int, i),
{
    hide(crate::told_token::tell_due);
    let (run1, units1, k) = (run.push(new), units.push(Unit::Told { c: j, d, from, now }), units.len() as int);
    reveal(crate::told_token::told_follows);
    assert(run1[i] == run[i] && run1[i + 1] == run[i + 1] && units1[i] == units[i]);
    assert(run1[k] == run.last() && run1[k + 1] == new);
    assert forall|m: int| i < m < k implies #[trigger] units1[m] is Slot by {
        assert(units1[m] == units[m]);
    }
    assert(crate::told_token::told_follows_at(run1, units1, k, i));
}

/// The `Told` unit of connection `j`, which the datagram unit at `i` left due, pushed on the run.
#[verifier::spinoff_prover]
proof fn lemma_told_push(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, j: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, i: int, new: SpecServer)
    requires
        explained(v, run, units),
        0 <= i < units.len(),
        units[i] == (Unit::Datagram { d, from, now, rnd }),
        crate::told_token::tell_due(run[i], d, from, run[i + 1]) == Some(j),
        forall|k: int| i < k < units.len() ==> #[trigger] units[k] is Slot,
        step_ok(v, Unit::Told { c: j, d, from, now }, new),
        new.cfg == v.cfg,
        v.slots.contains_key(j) && new.slots.contains_key(j),
        crate::exact::reset_now(Some(v.slots[j].q), new.slots[j].q, d),
    ensures
        told_kept(v, new),
        explained(new, run.push(new), units.push(Unit::Told { c: j, d, from, now })),
        none_drew(run, units, run.push(new), units.push(Unit::Told { c: j, d, from, now })),
        crate::told_token::told_follows_at(run.push(new), units.push(Unit::Told { c: j, d, from, now }), units.len() as int, i),
{
    let u = Unit::Told { c: j, d, from, now };
    lemma_explained_len(v, run, units);
    let (run1, units1) = (run.push(new), units.push(u));
    lemma_told_follows(run, units, j, d, from, now, rnd, i, new);
    lemma_explained_push(v, run, units, u, new);
    lemma_told_drew(run, units, run1, units1, v, u, new);
}

/// A unit that follows the datagram's at `i` still does on a longer run.
proof fn lemma_follows_at_kept(run1: Seq<SpecServer>, units1: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int)
    requires
        0 <= i < k < units1.len(),
        run1.len() == units1.len() + 1,
        run1.len() <= run.len() && units1.len() <= units.len(),
        run.take(run1.len() as int) == run1 && units.take(units1.len() as int) == units1,
        crate::told_token::told_follows_at(run1, units1, k, i),
    ensures
        crate::told_token::told_follows_at(run, units, k, i),
{
    hide(crate::told_token::tell_due);
    assert(units[k] == units.take(units1.len() as int)[k] && units[i] == units.take(units1.len() as int)[i]);
    assert(run[i] == run.take(run1.len() as int)[i] && run[i + 1] == run.take(run1.len() as int)[i + 1]);
    assert(run[k] == run.take(run1.len() as int)[k] && run[k + 1] == run.take(run1.len() as int)[k + 1]);
    assert forall|m: int| i < m < k implies #[trigger] units[m] is Slot by {
        assert(units[m] == units.take(units1.len() as int)[m]);
    }
}

/// The `Told` unit and its tail's steps.
#[verifier::spinoff_prover]
proof fn lemma_told_run(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, j: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, i: int, vs: Seq<SpecServer>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        0 <= i < units.len(),
        units[i] == (Unit::Datagram { d, from, now, rnd }),
        crate::told_token::tell_due(run[i], d, from, run[i + 1]) == Some(j),
        forall|k: int| i < k < units.len() ==> #[trigger] units[k] is Slot,
        d.len() <= MAX_RECV,
        vs.len() > 0,
        crate::told_token::told_step(v, j, d, from, now, vs[0]),
        unit_served(v, j, vs),
        slot_tail(j, vs),
        admitted_ok(v, vs[0]),
        clock_read(v.hist),
        v.hist.len() > 0 && v.hist.last() == (Ev::Recv { now, from, bytes: d }),
        slots_sound(v),
        v.slots.contains_key(j),
        crate::theorem::conn_open(v.slots[j].q),
    ensures
        explained(vs.last(), r.0, r.1),
        ran(run, units, r.0, r.1, None),
        crate::served_run::dry(r.0, units, r.1),
        none_drew(run, units, r.0, r.1),
        told_kept(v, vs.last()),
        vs.last().hist == v.hist,
        crate::told_token::told_follows_at(r.0, r.1, units.len() as int, i),
        r.1.len() > units.len(),
{
    hide(crate::told_token::tell_due);
    let u = Unit::Told { c: j, d, from, now };
    lemma_told_ok(v, j, d, from, now, vs[0]);
    lemma_told_push(v, run, units, j, d, from, now, rnd, i, vs[0]);
    lemma_explained_len(v, run, units);
    let (run1, units1) = (run.push(vs[0]), units.push(u));
    let r = lemma_unit_preserves_tail(run1, units1, j, vs);
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert(r.0.take(run1.len() as int) == run1 && r.1.take(units1.len() as int) == units1);
    assert forall|k: int| units.len() < k < r.1.len() implies #[trigger] r.1[k] == (Unit::Slot { c: j }) by {}
    lemma_ran_unit(v, run, units, u, vs, r.0, r.1, j, None);
    lemma_follows_at_kept(run1, units1, r.0, r.1, units.len() as int, i);
    lemma_told_trans(v, vs[0], vs.last());
    lemma_kept_view(v, run, units, u, vs[0]);
    assert(crate::order::told_at(r.1, j, units.len() as int)) by {
        assert(r.1.take(units1.len() as int)[units.len() as int] == units1[units.len() as int]);
    }
    lemma_none_drew_trans(run, units, run1, units1, r.0, r.1);
        crate::served_run::lemma_dry_refl(run, units);
    crate::served_run::lemma_dry_push(run, vs[0], units, units, u);
    crate::served_run::lemma_dry_slots(run1, units, units1, r.0, r.1);
    r
}

proof fn lemma_told_drew(run: Seq<SpecServer>, units: Seq<Unit>, run1: Seq<SpecServer>, units1: Seq<Unit>, v: SpecServer, u: Unit, new: SpecServer)
    requires
        explained(v, run, units),
        !draws(u),
        run1 == run.push(new) && units1 == units.push(u),
    ensures
        none_drew(run, units, run1, units1),
{
    reveal(explained);
    lemma_taken_rest(run, units, u, new);
}

/// The first half of `tell_after`: the connection is told and drains.
#[verifier::spinoff_prover]
fn tell_drain<'a, U: Units<'a>>(
    u: &mut U,
    j: usize,
    path: usize,
    d: &[u8],
    from: Addr,
    now: u64,
    Ghost(rnd): Ghost<SpecRand>,
    Ghost(i): Ghost<int>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        0 <= i < units@.len(),
        units@[i] == (Unit::Datagram { d: d@, from, now, rnd }),
        crate::told_token::tell_due(run@[i], d@, from, run@[i + 1]) == Some(j as u64),
        forall|k: int| i < k < units@.len() ==> #[trigger] units@[k] is Slot,
        clock_read(old(u).view().hist),
        old(u).view().hist.len() > 0 && old(u).view().hist.last() == (Ev::Recv { now, from, bytes: d@ }),
        j < MAX_CONNS,
        21 <= d@.len() <= MAX_RECV,
        old(u).view().slots.contains_key(j as u64),
        old(u).view().slots[j as u64].addrs.contains_key(path as u64) && old(u).view().slots[j as u64].addrs[path as u64] == from,
        conn_open(old(u).view().slots[j as u64].q),
        old(u).view().slots[j as u64].q.v_conn_spec().v_reset_matches_on(d@.subrange(d@.len() - 16, d@.len() as int), path as u64),
        old(u).view().slots[j as u64].q.h3s.conn.v_events_spec().len() == 0,
        none_waiting(old(u).view().slots[j as u64].q),
        old(b).n() >= crate::units_g::costs::x_told(),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        crate::served_run::dry(r.0@, units@, r.1@),
        none_drew(run@, units@, r.0@, r.1@),
        crate::told_token::told_follows_at(r.0@, r.1@, units@.len() as int, i),
        r.1@.len() > units@.len(),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size == old(u).view().size,
        final(u).view().slots.contains_key(j as u64) && crate::told_token::silent(final(u).view().slots[j as u64].q),
        none_waiting(final(u).view().slots[j as u64].q),
        units_frame(old(u).view(), final(u).view(), Some(j as u64)),
        cids_fewer(old(u).view().route, final(u).view().route),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        now < u64::MAX && ready(old(u).view().slots[j as u64].q, now) ==> ready(final(u).view().slots[j as u64].q, now),
        old(b).n() - final(b).n() <= crate::units_g::costs::x_told(),
        U::capped() ==> final(b).asked() <= old(b).asked() + quictls::api_spec::mem_ask::m_reset_quiet(),

{
    hide(crate::told_token::tell_due);
    let ghost v3 = u.view();
    let ghost jj = j as u64;
    proof {
        u.lemma_wf();
    }
    let (_, Ghost(_tc), Ghost(vs)) = u.on_told(j, path, d, from, now, Tracked(b));
    let ghost v4 = u.view();
    proof {
        u.lemma_wf();
    }
    let ghost mut run1 = Seq::<SpecServer>::empty();
    let ghost mut units1 = Seq::<Unit>::empty();
    proof {
        assert(slots_sound(v3)) by {
            u.lemma_wf();
        }
        let (a, z) = lemma_told_run(v3, run@, units@, jj, d@, from, now, rnd, i, vs);
        run1 = a;
        units1 = z;
    }
    (Ghost(run1), Ghost(units1))
}

/// A connection that could be served still can be.
#[verifier::opaque]
pub open spec fn ready_kept(q0: quictls::api_spec::qs_view::SpecQuicServer, q1: quictls::api_spec::qs_view::SpecQuicServer, now: u64) -> bool {
    now < u64::MAX && ready(q0, now) ==> ready(q1, now)
}

proof fn lemma_ready_kept(q0: quictls::api_spec::qs_view::SpecQuicServer, q1: quictls::api_spec::qs_view::SpecQuicServer, now: u64)
    requires
        now < u64::MAX && ready(q0, now) ==> ready(q1, now),
    ensures
        ready_kept(q0, q1, now),
{
    reveal(ready_kept);
}

proof fn lemma_ready_chain(q0: quictls::api_spec::qs_view::SpecQuicServer, q1: quictls::api_spec::qs_view::SpecQuicServer, q2: quictls::api_spec::qs_view::SpecQuicServer, now: u64)
    requires
        now < u64::MAX && ready(q0, now) ==> ready(q1, now),
        ready_kept(q1, q2, now),
    ensures
        ready_kept(q0, q2, now),
{
    reveal(ready_kept);
}

/// The transmit of a connection that drains (split off for the rlimit): `Units::transmit`'s contract where nothing is sent.
#[verifier::spinoff_prover]
fn sweep_tx<'a, U: Units<'a>, I: Io>(u: &mut U, j: usize, now: u64, io: &mut I, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<SpecServer>)
    requires
        old(u).wf(),
        old(u).view().slots.contains_key(j as u64) && crate::told_token::silent(old(u).view().slots[j as u64].q),
        none_waiting(old(u).view().slots[j as u64].q),
        old(b).n() >= crate::units_g::costs::x_silent(),
    ensures
        final(u).view().size == old(u).view().size,
        old(b).n() - final(b).n() <= crate::units_g::costs::x_silent(),
        final(u).view().hist.len() == old(u).view().hist.len(),
        kept(*old(io), *final(io)),
        final(io).seen().only_sent(old(io).seen()),
        old(io).seen().sent == sent_of(old(u).view().hist) ==> final(io).seen().sent == sent_of(final(u).view().hist),
        final(u).wf(),
        sent_ok(old(u).view(), j as u64, now, r@),
        polled_out(old(u).view(), j as u64, now, r@),
        admitted_ok(old(u).view(), r@),
        crate::units::polled_on(r@, j as u64, final(u).view()),
        crate::units::unit_frame(old(u).view(), final(u).view(), Some(j as u64)),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        ready_kept(old(u).view().slots[j as u64].q, final(u).view().slots[j as u64].q, now),
        sent_later(old(u).view(), j as u64, now, final(u).view()),
        U::capped() ==> final(b).asked() <= old(b).asked() + crate::mem_ask::m_silent_sweep(),
{
    let ghost q0 = u.view().slots[j as u64].q;
    let r = u.transmit(j as u64, now, io, Tracked(b));
    proof {
        lemma_ready_kept(q0, u.view().slots[j as u64].q, now);
    }
    r
}

/// The second half of `tell_after`: the transmit of the connection that drains, which sends nothing.
#[verifier::spinoff_prover]
fn tell_sweep<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    j: usize,
    now: u64,
    io: &mut I,
    Ghost(v3): Ghost<SpecServer>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    run1: Ghost<Seq<SpecServer>>,
    units1: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        now == old(u).view().last_now,
        explained(old(u).view(), run1@, units1@),
        forall|k: int| units@.len() <= k < units1@.len() ==> (#[trigger] units1@[k] is Told || units1@[k] is Transmit || units1@[k] is Slot),
        ran(run@, units@, run1@, units1@, None),
        crate::served_run::dry(run1@, units@, units1@),
        none_drew(run@, units@, run1@, units1@),
        told_kept(v3, old(u).view()),
        old(u).view().hist == v3.hist,
        old(u).view().slots.contains_key(j as u64) && crate::told_token::silent(old(u).view().slots[j as u64].q),
        none_waiting(old(u).view().slots[j as u64].q),
        units_frame(v3, old(u).view(), Some(j as u64)),
        ring_grew(v3.backlog, old(u).view().backlog),
        clock_read(v3.hist),
        old(b).n() >= crate::units_g::costs::x_silent(),
    ensures
        final(u).wf(),
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), v3.hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        crate::served_run::dry(r.0@, units@, r.1@),
        none_drew(run@, units@, r.0@, r.1@),
        r.0@.len() >= run1@.len() && r.0@.take(run1@.len() as int) == run1@,
        r.1@.len() >= units1@.len() && r.1@.take(units1@.len() as int) == units1@,
        r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, j as u64),
        told_kept(v3, final(u).view()),
        final(u).view().hist == v3.hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size == old(u).view().size,
        final(u).view().slots.contains_key(j as u64),
        others_kept(v3, Some(j as u64), final(u).view()),
        ended_at(final(u).view(), j as u64),
        units_frame(v3, final(u).view(), Some(j as u64)),
        ring_kept(v3.backlog, final(u).view().backlog),
        cids_fewer(old(u).view().route, final(u).view().route),
        now < u64::MAX && ready(old(u).view().slots[j as u64].q, now) ==> !slot_due(final(u).view(), j as u64, now),
        ready_kept(old(u).view().slots[j as u64].q, final(u).view().slots[j as u64].q, now),
        old(b).n() - final(b).n() <= crate::units_g::costs::x_silent(),
        U::capped() ==> final(b).asked() <= old(b).asked() + crate::mem_ask::m_silent_sweep(),
{
    let ghost v4 = u.view();
    proof {
        u.lemma_wf();
    }
    let Ghost(m) = sweep_tx(u, j, now, io, Tracked(b));
    let ghost v5 = u.view();
    let ghost mut run2 = Seq::<SpecServer>::empty();
    let ghost mut units2 = Seq::<Unit>::empty();
    proof {
        u.lemma_wf();
        lemma_explained_len(v4, run1@, units1@);
        let (a, z) = lemma_sweep_done(v3, v4, m, v5, run@, units@, run1@, units1@, j as u64, now);
        run2 = a;
        units2 = z;
        assert(v5.hist == v3.hist);
        crate::wire::lemma_tally_quiet(old(io).seen(), io.seen(), v3.hist);
    }
    (Ghost(run2), Ghost(units2))
}

/// `Unit::Told` (RFC 9000 §10.3.1): connection `j`, which the datagram unit at `i` of the run left due, is told of the
/// datagram and so drains, and its transmit sends nothing.
#[verifier::spinoff_prover]
fn tell_after<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    j: usize,
    path: usize,
    d: &[u8],
    from: Addr,
    now: u64,
    io: &mut I,
    Ghost(rnd): Ghost<SpecRand>,
    Ghost(i): Ghost<int>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        0 <= i < units@.len(),
        units@[i] == (Unit::Datagram { d: d@, from, now, rnd }),
        crate::told_token::tell_due(run@[i], d@, from, run@[i + 1]) == Some(j as u64),
        forall|k: int| i < k < units@.len() ==> #[trigger] units@[k] is Slot,
        clock_read(old(u).view().hist),
        old(u).view().hist.len() > 0 && old(u).view().hist.last() == (Ev::Recv { now, from, bytes: d@ }),
        j < MAX_CONNS,
        21 <= d@.len() <= MAX_RECV,
        old(u).view().slots.contains_key(j as u64),
        old(u).view().slots[j as u64].addrs.contains_key(path as u64) && old(u).view().slots[j as u64].addrs[path as u64] == from,
        conn_open(old(u).view().slots[j as u64].q),
        old(u).view().slots[j as u64].q.v_conn_spec().v_reset_matches_on(d@.subrange(d@.len() - 16, d@.len() as int), path as u64),
        old(u).view().slots[j as u64].q.h3s.conn.v_events_spec().len() == 0,
        none_waiting(old(u).view().slots[j as u64].q),
        old(b).n() >= crate::units_g::costs::x_told() + crate::units_g::costs::x_silent(),
    ensures
        final(u).wf(),
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        crate::served_run::dry(r.0@, units@, r.1@),
        none_drew(run@, units@, r.0@, r.1@),
        forall|k: int| units@.len() <= k < r.1@.len() ==> (#[trigger] r.1@[k] is Told || r.1@[k] is Transmit || r.1@[k] is Slot),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size == old(u).view().size,
        final(u).view().slots.contains_key(j as u64),
        told_kept(old(u).view(), final(u).view()),
        units_frame(old(u).view(), final(u).view(), Some(j as u64)),
        others_kept(old(u).view(), Some(j as u64), final(u).view()),
        ended_at(final(u).view(), j as u64),
        r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, j as u64),
        crate::told_token::told_follows_at(r.0@, r.1@, units@.len() as int, i),
        r.1@.len() > units@.len(),
        cids_fewer(old(u).view().route, final(u).view().route),
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        now < u64::MAX && ready(old(u).view().slots[j as u64].q, now) ==> !slot_due(final(u).view(), j as u64, now),
        ready_kept(old(u).view().slots[j as u64].q, final(u).view().slots[j as u64].q, now),
        old(b).n() - final(b).n() <= crate::units_g::costs::x_told() + crate::units_g::costs::x_silent(),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_told_all(),
{
    hide(crate::told_token::told_follows_at);
    let ghost v3 = u.view();
    let ghost jj = j as u64;
    let (Ghost(run1), Ghost(units1)) = tell_drain(u, j, path, d, from, now, Ghost(rnd), Ghost(i), run, units, Tracked(b));
    let ghost v4 = u.view();
    let (Ghost(run2), Ghost(units2)) = tell_sweep(u, j, now, io, Ghost(v3), run, units, Ghost(run1), Ghost(units1), Tracked(b));
    proof {
        lemma_told_still(v4, run1, units1, run2, units2, units@.len() as int, i);
        lemma_ready_chain(v3.slots[jj].q, v4.slots[jj].q, u.view().slots[jj].q, now);
        reveal(m_told_all);
        assert forall|key: Seq<u8>| #[trigger] find_key(u.view().route.cids, key) is Some implies find_key(v3.route.cids, key) is Some by {
            assert(find_key(v4.route.cids, key) is Some);
        }
    }
    (Ghost(run2), Ghost(units2))
}

/// The transmit that sends nothing, after the `Told` unit: from `v4`, its poll's view `m` to `v5`.
#[verifier::spinoff_prover]
proof fn lemma_swept_run(v3: SpecServer, v4: SpecServer, m: SpecServer, v5: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, run1: Seq<SpecServer>, units1: Seq<Unit>, j: ConnId, now: u64) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v4.last_now,
        explained(v4, run1, units1),
        ran(run, units, run1, units1, None),
        crate::served_run::dry(run1, units, units1),
        none_drew(run, units, run1, units1),
        forall|k: int| units.len() <= k < units1.len() ==> (#[trigger] units1[k] is Told || units1[k] is Transmit || units1[k] is Slot),
        told_kept(v3, v4),
        v4.hist == v3.hist,
        v5.hist.len() == v4.hist.len(),
        v4.slots.contains_key(j) && crate::told_token::silent(v4.slots[j].q),
        units_frame(v3, v4, Some(j)),
        ring_grew(v3.backlog, v4.backlog),
        ring_grew(v4.backlog, v5.backlog),
        sent_ok(v4, j, now, m),
        polled_out(v4, j, now, m),
        admitted_ok(v4, m),
        crate::units::polled_on(m, j, v5),
        v4.slots.dom().len() <= MAX_CONNS,
        clock_read(v4.hist),
    ensures
        explained(v5, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        crate::served_run::dry(r.0, units, r.1),
        none_drew(run, units, r.0, r.1),
        r.0.len() >= run1.len() && r.0.take(run1.len() as int) == run1,
        r.1.len() >= units1.len() && r.1.take(units1.len() as int) == units1,
        r.1.len() > 1 && swept_at(r.0, r.1, r.1.len() - 2, j),
        told_kept(v3, v5),
        v5.hist == v3.hist,
        others_kept(v3, Some(j), v5),
        ended_at(v5, j),
        units_frame(v3, v5, Some(j)),
        ring_kept(v3.backlog, v5.backlog),
{
    lemma_explained_len(v4, run1, units1);
    crate::wake::lemma_sent_none(v4, j, now, m);
    let (a, z) = lemma_unit_preserves_transmit(v4, run1, units1, j, now, m, v5);
    lemma_ran_trans(run, units, run1, units1, a, z, None, None);
    assert(run1.len() <= a.len() && a.take(run1.len() as int) == run1) by {
        reveal(ran);
        reveal(crate::compose::ran_part);
    }
    crate::served_run::lemma_dry_trans(run1, units, units1, a, z);
    lemma_none_drew_trans(run, units, run1, units1, a, z);
    reveal(ran);
    reveal(crate::compose::ran_part);
    assert forall|k: int| units.len() <= k < z.len() implies (#[trigger] z[k] is Told || z[k] is Transmit || z[k] is Slot) by {
        if k < units1.len() {
            assert(z.take(units1.len() as int)[k] == units1[k]);
        }
    }
    lemma_told_trans(v3, v4, v5);
    assert(a.len() >= run1.len() && a.take(run1.len() as int) == run1 && z.len() >= units1.len() && z.take(units1.len() as int) == units1) by {
        reveal(ran);
        reveal(crate::compose::ran_part);
    }
    assert(v5.hist =~= v5.hist.take(v4.hist.len() as int));
    assert(sent_polled(v4, j, now, v5)) by {
        reveal(sent_polled);
    }
    let m2 = lemma_sent_polled(v4, j, now, v5);
    lemma_others_frame(v3, Some(j), v4);
    lemma_others_sent(v3, v4, v4, v5, Some(j), now);
    lemma_grew_kept(v3.backlog, v4.backlog, v5.backlog);
    assert(units_frame(v4, v5, Some(j))) by {
        reveal(backlog_kept);
    }
    assert forall|c: ConnId| Some(j) != Some(c) implies (#[trigger] v5.slots.contains_key(c) <==> v3.slots.contains_key(c)) by {
        assert(v4.slots.contains_key(c) <==> v3.slots.contains_key(c));
    }
    assert forall|c: ConnId| Some(j) != Some(c) && #[trigger] v3.slots.contains_key(c) implies v5.slots[c] == v3.slots[c] by {
        assert(v4.slots.contains_key(c));
    }
    assert forall|c: ConnId| Some(j) != Some(c) implies (#[trigger] v5.timers.contains_key(c) <==> v3.timers.contains_key(c)) by {
        assert(v4.timers.contains_key(c) <==> v3.timers.contains_key(c));
    }
    assert forall|c: ConnId| Some(j) != Some(c) && #[trigger] v3.timers.contains_key(c) implies v5.timers[c] == v3.timers[c] by {
        assert(v4.timers.contains_key(c));
    }
    assert(v5.backlog == v3.backlog || backlog_kept(v3.backlog, v5.backlog, Some(j))) by {
        reveal(backlog_kept);
        if v5.backlog != v3.backlog && v5.backlog != v4.backlog && v4.backlog != v3.backlog {
            assert forall|c: ConnId| Some(j) != Some(c) implies (#[trigger] v5.backlog.contains(c) <==> v3.backlog.contains(c)) by {
                assert(v4.backlog.contains(c) <==> v3.backlog.contains(c));
            }
        }
    }
    assert(v5.stop == v3.stop && v5.cfg == v3.cfg && v5.last_now == v3.last_now);
    crate::marks::lemma_sent_shut(v4, j, now, m, v5);
    reveal(ended_at);
    (a, z)
}

/// Two units, each of which may queue one connection, keep the ring.
proof fn lemma_grew_kept(a: Seq<ConnId>, b: Seq<ConnId>, c: Seq<ConnId>)
    requires
        ring_grew(a, b),
        ring_grew(b, c),
    ensures
        ring_kept(a, c),
{
    lemma_kept_grew(a, b);
    lemma_kept_grew(b, c);
    lemma_kept_trans(a, b, c);
}

/// The last event of the history is this receipt (opaque: an index at the history's end loops in a proof over `unit_left`).
#[verifier::opaque]
pub open spec fn recv_last(h: Seq<Ev>, now: u64, from: Addr, d: Seq<u8>) -> bool {
    h.len() > 0 && h.last() == (Ev::Recv { now, from, bytes: d })
}

/// The connection the note names, as `Units::on_told` asks it.
#[verifier::opaque]
pub open spec fn told_slot(v3: SpecServer, d: Seq<u8>, from: Addr, x: (usize, usize)) -> bool {
    let (j, path) = x;
    &&& j < MAX_CONNS && 21 <= d.len() <= MAX_RECV
    &&& v3.slots.contains_key(j as u64)
    &&& v3.slots[j as u64].addrs.contains_key(path as u64) && v3.slots[j as u64].addrs[path as u64] == from
    &&& conn_open(v3.slots[j as u64].q)
    &&& v3.slots[j as u64].q.v_conn_spec().v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), path as u64)
    &&& v3.slots[j as u64].q.h3s.conn.v_events_spec().len() == 0
    &&& none_waiting(v3.slots[j as u64].q)
}

/// What the datagram's unit leaves of connection `j`, which it says is to be told: the server from `v.0` to `v.1`, its datagram
/// `x`, its connection `tc` and draw `y`, its run `r`, the unit at `n`.
#[verifier::opaque]
pub open spec fn unit_left(
    v: (SpecServer, SpecServer),
    x: (Seq<u8>, Addr, u64),
    y: (ConnId, SpecRand),
    t: Option<ConnId>,
    r: (Seq<SpecServer>, Seq<Unit>),
    n: int,
    tn: Turn,
    j: (usize, usize),
) -> bool {
    let (v2, v3) = v;
    let (d, from, now) = x;
    let (tc, rnd) = y;
    let (j, path) = j;
    &&& r.1.len() > n && r.0[n] == v2
    &&& r.1[n] == (Unit::Datagram { d, from, now, rnd })
    &&& crate::told_token::tell_due(v2, d, from, r.0[n + 1]) == Some(j as u64)
    &&& forall|k: int| n < k < r.1.len() ==> #[trigger] r.1[k] is Slot
    &&& clock_read(v3.hist)
    &&& recv_last(v3.hist, now, from, d)
    &&& (t == Some(tc) || t is None)
    &&& t != Some(j as u64)
    &&& others_kept(v2, t, v3)
    &&& tn.src is Datagram && tn.pumped is None
    &&& dispatch_hist(v2.hist, Ev::Recv { now, from, bytes: d }, v3.hist)
    &&& told_slot(v3, d, from, (j, path))
}

/// The datagram's unit, at `n` of the run `r`, left no connection to be told but one that holds a record of loss recovery.
#[verifier::opaque]
pub open spec fn unit_none(v: (SpecServer, Addr, u64), d: Seq<u8>, y: (ConnId, SpecRand), r: (Seq<SpecServer>, Seq<Unit>), n: int) -> bool {
    let (v2, from, now) = v;
    let (_, rnd) = y;
    &&& 0 <= n < r.1.len() && r.1.len() + 1 == r.0.len() && r.0[n] == v2
    // (a datagram the unit dropped leaves nobody due)
    &&& r.1[n] is Datagram ==> r.1[n] == (Unit::Datagram { d, from, now, rnd })
        && (crate::told_token::left_due(v2, d, from, r.0[n + 1]) matches Some(j) ==> !none_waiting(v2.slots[j].q))
    &&& forall|k: int| n < k < r.1.len() ==> #[trigger] r.1[k] is Slot
}

#[verifier::spinoff_prover]
proof fn lemma_unit_left(
    v: (SpecServer, SpecServer),
    x: (Seq<u8>, Addr, u64),
    y: (ConnId, SpecRand),
    t: Option<ConnId>,
    r: (Seq<SpecServer>, Seq<Unit>),
    n: int,
    tn: Turn,
    j: (usize, usize),
    m: SpecServer,
)
    requires
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m),
        crate::units_g::dgram::told_note(v.0, x.0, x.1, m, Some(j), v.1, t),
        x.0.len() <= MAX_RECV,
        r.1.len() > n && r.0[n] == v.0 && r.0[n + 1] == m,
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> r.1[n] == (Unit::Datagram { d: x.0, from: x.1, now: x.2, rnd: y.1 }),
        forall|k: int| n < k < r.1.len() ==> #[trigger] r.1[k] == (Unit::Slot { c: y.0 }),
        clock_read(v.1.hist),
        v.1.hist == m.hist,
        t == Some(y.0) || t is None,
        others_kept(v.0, t, v.1),
        tn.src is Datagram && tn.pumped is None,
        dispatch_hist(v.0.hist, Ev::Recv { now: x.2, from: x.1, bytes: x.0 }, v.1.hist),
    ensures
        unit_left(v, x, y, t, r, n, tn, j),
{
    hide(dispatch_ok);
    reveal(unit_left);
    lemma_note_due(v.0, x.0, x.1, x.2, y.1, m, j.0, j.1, v.1, t);
}

/// So does a unit whose datagram left no note.
#[verifier::spinoff_prover]
proof fn lemma_note_none(v: (SpecServer, SpecServer), x: (Seq<u8>, Addr, u64), y: (ConnId, SpecRand), t: Option<ConnId>, r: (Seq<SpecServer>, Seq<Unit>), n: int, m: SpecServer)
    requires
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> crate::units_g::dgram::told_note(v.0, x.0, x.1, m, None, v.1, t),
        !dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> r.1[n] is Dropped,
        0 <= n < r.1.len() && r.1.len() + 1 == r.0.len() && r.0[n] == v.0 && r.0[n + 1] == m,
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> r.1[n] == (Unit::Datagram { d: x.0, from: x.1, now: x.2, rnd: y.1 }),
        forall|k: int| n < k < r.1.len() ==> #[trigger] r.1[k] == (Unit::Slot { c: y.0 }),
    ensures
        unit_none((v.0, x.1, x.2), x.0, y, r, n),
{
    hide(dispatch_ok);
    hide(crate::told_token::tell_due);
    reveal(unit_none);
}

/// What the datagram's unit added to the table are candidates of the turn's pool `p0`.
proof fn lemma_dgram_drawn(v: SpecServer, d: Seq<u8>, p0: Seq<u8>, m: Seq<u8>, c: ConnId, new: SpecServer)
    requires
        crate::units::dgram_pool(v, d, p0, m, c, new),
        v.slots.contains_key(c),
        p0.len() == crate::io::RAND_POOL,
    ensures
        cids_after(v.route, new.route, p0),
{
    if lent_to(v, d, p0, m) && cids_drawn(v.route, new.route, p0, N_RANGES as int) {
        crate::units_g::draw::lemma_drawn_refl(p0);
        lemma_drawn_after(v.route, new.route, p0, p0, N_RANGES as int);
    } else {
        lemma_drawn_after(v.route, new.route, m, p0, N_RANGES as int);
    }
}

/// The unit's own bookkeeping: what is swept, the ring's turn and what ties the turn to it.
#[verifier::spinoff_prover]
proof fn lemma_dgram_after(
    v: (SpecServer, SpecServer),
    r: (Seq<SpecServer>, Seq<Unit>),
    rt: (Seq<SpecServer>, Seq<Unit>),
    c: (Option<ConnId>, ConnId),
    tn: Turn,
    x: (Seq<u8>, Addr, u64),
    p0: Seq<u8>,
    next: bool,
    ask: Option<Ask>,
)
    requires
        next || v.0.backlog.len() == 0,
        explained(v.0, r.0, r.1),
        explained(v.1, rt.0, rt.1),
        ran(r.0, r.1, rt.0, rt.1, Some(tn)),
        c.0 == Some(c.1) || c.0 is None,
        tn == turn_of_unit(Src::Datagram, true, c.1, v.0.backlog, v.1.backlog, ask),
        ring_grew(v.0.backlog, v.1.backlog),
        others_kept(v.0, c.0, v.1),
        dispatch_hist(v.0.hist, Ev::Recv { now: x.2, from: x.1, bytes: x.0 }, v.1.hist),
    ensures
        flush_over(r.0, r.1, rt.0, rt.1, c.0),
        work_fair(next, tn, false),
        unit_tied(v.0, x.2, p0, tn, c.0, v.1),
{
    let (v2, v3) = v;
    let (t, tc) = c;
    lemma_explained_len(v2, r.0, r.1);
    lemma_explained_len(v3, rt.0, rt.1);
    lemma_flush_step(v2, r.0, r.1, v3, rt.0, rt.1, t, Some(tn));
    lemma_unit_fair(v2.backlog, next, true, ask, Src::Datagram, true, tc, v3.backlog);
    assert(unit_tied(v2, x.2, p0, tn, t, v3)) by {
        reveal(unit_tied);
    }
}

/// What the unit's note says, one or none (`lemma_unit_left`, `lemma_note_none`).
#[verifier::spinoff_prover]
proof fn lemma_dgram_note(
    v: (SpecServer, SpecServer),
    x: (Seq<u8>, Addr, u64),
    y: (ConnId, SpecRand),
    t: Option<ConnId>,
    r: (Seq<SpecServer>, Seq<Unit>),
    n: int,
    tn: Turn,
    note: Option<(usize, usize)>,
    m: SpecServer,
)
    requires
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> crate::units_g::dgram::told_note(v.0, x.0, x.1, m, note, v.1, t),
        note is Some ==> dispatch_ok(v.0, x.0, x.1, x.2, y.1, m),
        x.0.len() <= MAX_RECV,
        0 <= n < r.1.len() && r.1.len() + 1 == r.0.len() && r.0[n] == v.0 && r.0[n + 1] == m,
        dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> r.1[n] == (Unit::Datagram { d: x.0, from: x.1, now: x.2, rnd: y.1 }),
        !dispatch_ok(v.0, x.0, x.1, x.2, y.1, m) ==> r.1[n] is Dropped,
        forall|k: int| n < k < r.1.len() ==> #[trigger] r.1[k] == (Unit::Slot { c: y.0 }),
        clock_read(v.1.hist),
        v.1.hist == m.hist,
        t == Some(y.0) || t is None,
        others_kept(v.0, t, v.1),
        tn.src is Datagram && tn.pumped is None,
        dispatch_hist(v.0.hist, Ev::Recv { now: x.2, from: x.1, bytes: x.0 }, v.1.hist),
    ensures
        note is None ==> unit_none((v.0, x.1, x.2), x.0, y, r, n),
        note matches Some(j) ==> unit_left(v, x, y, t, r, n, tn, j),
{
    hide(dispatch_ok);
    match note {
        None => lemma_note_none(v, x, y, t, r, n, m),
        Some(j) => lemma_unit_left(v, x, y, t, r, n, tn, j, m),
    }
}

/// What `Units::on_datagram` ensures of the views, brought to the run: `datagram_unit`'s ghost half. `x`: the datagram; `p`: the turn's
/// pools, the work's before the unit and after it; `o`: the unit's result.
#[verifier::spinoff_prover]
proof fn lemma_dgram_done(
    v: (SpecServer, SpecServer),
    r: (Seq<SpecServer>, Seq<Unit>),
    x: (Seq<u8>, Addr, u64),
    p: (Seq<u8>, Seq<u8>, Seq<u8>),
    o: UnitOut,
    note: Option<(usize, usize)>,
    next: bool,
    ask: Option<Ask>,
) -> (rt: (Seq<SpecServer>, Seq<Unit>))
    requires
        x.2 == v.0.last_now,
        explained(v.0, r.0, r.1),
        at_draw(v.0.hist, r.0, r.1, 2, p.0, p.1),
        tokens_synced(v.0) && slots_sound(v.0) && routes_held(v.0) && units_inv(v.1),
        x.0.len() <= MAX_RECV && p.1.len() == crate::io::RAND_POOL,
        next || v.0.backlog.len() == 0,
        crate::units::dgram_pool(v.0, x.0, p.1, p.2, o.1@, v.1),
        dispatch_ok(v.0, x.0, x.1, x.2, rand_of(p.2), o.2@[0]) ==> crate::units_g::dgram::told_note(v.0, x.0, x.1, o.2@[0], note, v.1, o.0),
        dispatch_ok(v.0, x.0, x.1, x.2, rand_of(p.2), o.2@[0]) || unit_ok(v.0, Unit::Dropped { d: x.0, from: x.1, now: x.2, pool: p.1 }, o.2@[0]),
        note is Some ==> dispatch_ok(v.0, x.0, x.1, x.2, rand_of(p.2), o.2@[0]),
        admitted_ok(v.0, o.2@[0]),
        tail_ok(o, v.1),
        unit_served(v.0, o.1@, o.2@),
        units_frame(v.0, v.1, Some(o.1@)),
        unit_frame(v.0, v.1, o.0),
        ring_grew(v.0.backlog, v.1.backlog),
        timer_left(v.0, x.2, o, v.1),
        forall|c: ConnId| route_spec(v.0.route, x.0) == quic::route::SpecRoute::Existing(c) ==> #[trigger] timers_run(v.0, c, x.2),
    ensures
        ({
            let (tn, n) = (turn_of_unit(Src::Datagram, true, o.1@, v.0.backlog, v.1.backlog, ask), r.1.len() as int);
            &&& explained(v.1, rt.0, rt.1)
            &&& ran(r.0, r.1, rt.0, rt.1, Some(tn))
            &&& crate::served_run::dry(rt.0, r.1, rt.1)
            &&& at_draw(v.1.hist, rt.0, rt.1, 3, p.0, p.1)
            &&& told_kept(v.0, v.1)
            &&& others_kept(v.0, o.0, v.1)
            &&& v.1.cfg == v.0.cfg && v.1.last_now == v.0.last_now && v.1.size <= v.0.size + size_step()
            &&& o.0 matches Some(c) ==> v.1.slots.contains_key(c)
            &&& work_fair(next, tn, false)
            &&& flush_over(r.0, r.1, rt.0, rt.1, o.0)
            &&& timer_kept(v.0, x.2, o.0, v.1)
            &&& unit_tied(v.0, x.2, p.1, tn, o.0, v.1)
            &&& unit_hist(v.0.hist, v.1.hist, x.0.len())
            &&& dispatch_hist(v.0.hist, Ev::Recv { now: x.2, from: x.1, bytes: x.0 }, v.1.hist)
            &&& o.0 matches Some(c) ==> v.0.slots.contains_key(c) ==> cids_after(v.0.route, v.1.route, p.1)
            &&& note is None ==> unit_none((v.0, x.1, x.2), x.0, (o.1@, rand_of(p.2)), rt, n)
            &&& note matches Some(j) ==> unit_left(v, x, (o.1@, rand_of(p.2)), o.0, rt, n, tn, j)
        }),
{
    let (t, tc, vs) = (o.0, o.1@, o.2@);
    let tn = turn_of_unit(Src::Datagram, true, tc, v.0.backlog, v.1.backlog, ask);
    lemma_timer_kept(v.0, x.2, o, v.1);
    if v.0.slots.contains_key(tc) {
        lemma_dgram_drawn(v.0, x.0, p.1, p.2, tc, v.1);
    }
    let rt = lemma_dgram_run(v.0, r.0, r.1, x.0, x.1, x.2, p.0, p.1, p.2, tc, vs, tn);
    lemma_dgram_after(v, r, rt, (t, tc), tn, x, p.1, next, ask);
    lemma_grew_same(v.1.backlog);
    lemma_kept_grew(v.1.backlog, v.1.backlog);
    lemma_explained_len(v.1, rt.0, rt.1);
    lemma_dgram_note(v, x, (tc, rand_of(p.2)), t, rt, r.1.len() as int, tn, note, vs[0]);
    rt
}

/// The held datagram's own unit, and whom it leaves to be told (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
fn datagram_unit<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut Pool,
    Ghost(p): Ghost<Seq<u8>>,
    rx: &[u8; MAX_RECV],
    len: usize,
    from: Addr,
    io: &mut I,
    dgrams_next: Ghost<bool>,
    ask: Ghost<Option<Ask>>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<Turn>, Option<(usize, usize)>, Ghost<(ConnId, SpecRand)>))
    requires
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 2, p, old(pool)@),
        tokens_synced(old(u).view()),
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        len <= MAX_RECV,
        dgrams_next@ || old(u).view().backlog.len() == 0,
        forall|x: ConnId| route_spec(old(u).view().route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            ==> #[trigger] timers_run(old(u).view(), x, now),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(r.3@)),
        crate::served_run::dry(r.1@, units@, r.2@),
        at_draw(final(u).view().hist, r.1@, r.2@, 3, p, old(pool)@),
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
        work_fair(dgrams_next@, r.3@, false),
        r.3@.fore == old(u).view().backlog,
        r.3@.mid == final(u).view().backlog,
        // RFC 9000 §10.3.1: what it left is swept, but for the slot left to transmit
        flush_over(run@, units@, r.1@, r.2@, r.0),
        timer_kept(old(u).view(), now, r.0, final(u).view()),
        r.3@.ask == ask@,
        r.3@.pumped is None,
        others_kept(old(u).view(), r.0, final(u).view()),
        U::capped() && route_spec(old(u).view().route, rx@.subrange(0, len as int)) is VersionNegotiation ==> final(b).asked() <= old(b).asked()
            + crate::units::m_answered(old(u).view(), rx@.subrange(0, len as int), from),
        forall|c: ConnId| #[trigger] old(u).view().slots.contains_key(c) && route_spec(old(u).view().route, rx@.subrange(0, len as int))
            == quic::route::SpecRoute::Existing(c) ==> (r.0 matches Some(x) ==> x == c),
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, len as nat),
        r.0 matches Some(c) && old(u).view().slots.contains_key(c) ==> cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        old(b).n() - final(b).n() <= x_datagram(len as nat, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_datagram(len as nat),
        // nobody is left out: whom no note names holds a record still to be taken in, which none does between turns
        r.4 is None ==> unit_none((old(u).view(), from, now), rx@.take(len as int), r.5@, (r.1@, r.2@), units@.len() as int),
        // what `told_half` asks, if a connection is to be told
        r.4 matches Some((j, path)) ==> {
            &&& unit_left((old(u).view(), final(u).view()), (rx@.take(len as int), from, now), r.5@, r.0, (r.1@, r.2@), units@.len() as int, r.3@, (j, path))
            &&& old(b).n() - final(b).n() + crate::units_g::costs::x_told_all() <= x_datagram(len as nat, old(u).view().size)
            &&& U::capped() ==> final(b).asked() + m_told_all() <= old(b).asked() + m_datagram(len as nat)
            &&& !(route_spec(old(u).view().route, rx@.subrange(0, len as int)) is VersionNegotiation)
        },
{
    let ghost v2 = u.view();
    let d = slice_subrange(array_as_slice(rx), 0, len);
    proof {
        lemma_step_room(u, len as nat);
        assert(slots_sound(v2) && routes_held(v2)) by {
            u.lemma_wf();
        }
    }
    let ghost p0 = pool@;
    let ((t, Ghost(tc), Ghost(vs)), note) = u.on_datagram(d, from, now, pool, io, Tracked(b));
    let ghost m2 = pool@;
    let ghost v3 = u.view();
    let ghost tn = turn_of_unit(Src::Datagram, true, tc, v2.backlog, v3.backlog, ask@);
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    let ghost mut tn = arbitrary::<Turn>();
    proof {
        u.lemma_wf();
        assert(d@ == rx@.take(len as int));
        let (a, z) = lemma_dgram_done((v2, v3), (run@, units@), (d@, from, now), (p, p0, m2), (t, Ghost(tc), Ghost(vs)), note, dgrams_next@, ask@);
        rt = a;
        ut = z;
        tn = y;
        if tallies(old(io).seen(), v2.hist, waiting(Some((len, from)), rx@)) {
            lemma_tally_taken(old(io).seen(), io.seen(), v2.hist, v3.hist, now, from, d@);
        }
    }
    (t, Ghost(rt), Ghost(ut), Ghost(tn), note, Ghost((tc, rand_of(m2))))
}

/// The held datagram: its unit, then the connection that it leaves to be told, if one.
#[verifier::spinoff_prover]
fn datagram_step<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut Pool,
    Ghost(p): Ghost<Seq<u8>>,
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
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 2, p, old(pool)@),
        tokens_synced(old(u).view()),
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        len <= MAX_RECV,
        dgrams_next@ || old(u).view().backlog.len() == 0,
        forall|x: ConnId| route_spec(old(u).view().route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            ==> #[trigger] timers_run(old(u).view(), x, now),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(r.3@)),
        // RFC 9000 §10.3.1: a connection the datagram left due is told of it, if it came with every slot swept
        crate::told_token::all_told(run@, units@) && flushed_but(run@, units@, run@.len() - 1, routed_to(old(u).view().route, rx@.subrange(0, len as int)))
            ==> crate::told_token::all_told(r.1@, r.2@),
        crate::served_run::dry(r.1@, units@, r.2@),
        at_draw(final(u).view().hist, r.1@, r.2@, 3, p, old(pool)@),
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
        work_fair(dgrams_next@, r.3@, false),
        r.3@.fore == old(u).view().backlog,
        ring_kept(r.3@.mid, final(u).view().backlog),
        // RFC 9000 §10.3.1: what it left is swept, but for the slot left to transmit
        flush_over(run@, units@, r.1@, r.2@, r.0),
        timer_kept(old(u).view(), now, r.0, final(u).view()),
        quiet_kept(old(u).view(), now, r.0, final(u).view()),
        r.3@.ask == ask@,
        r.3@.pumped is None,
        unit_tied(old(u).view(), now, old(pool)@, r.3@, r.0, final(u).view()),
        unit_hist(old(u).view().hist, final(u).view().hist, len as nat),
        r.0 matches Some(c) && old(u).view().slots.contains_key(c) ==> cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        // no connection but the one the route names
        forall|c: ConnId| #[trigger] old(u).view().slots.contains_key(c) && route_spec(old(u).view().route, rx@.subrange(0, len as int))
            == quic::route::SpecRoute::Existing(c) ==> (r.0 matches Some(x) ==> x == c),
        old(b).n() - final(b).n() <= x_datagram(len as nat, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_datagram(len as nat),
        U::capped() && route_spec(old(u).view().route, rx@.subrange(0, len as int)) is VersionNegotiation ==> final(b).asked() <= old(b).asked()
            + crate::units::m_answered(old(u).view(), rx@.subrange(0, len as int), from),
{
    hide(crate::told_token::tell_due);
    let ghost v2 = u.view();
    proof {
        u.lemma_wf();
        lemma_step_room(u, len as nat);
    }
    let ghost p0 = old(pool)@;
    let ghost d0 = rx@.take(len as int);
    assert(d0 == rx@.subrange(0, len as int));
    let (t, Ghost(rt), Ghost(ut), Ghost(tn), note, Ghost(x)) = datagram_unit(u, now, pool, Ghost(p), rx, len, from, io, dgrams_next, ask, run, units, Tracked(b));
    let Some((j, path)) = note else {
        proof {
            if crate::told_token::all_told(run@, units@) && flushed_but(run@, units@, run@.len() - 1, routed_to(v2.route, d0)) {
                lemma_told_silent(v2, run@, units@, (d0, from, now), x, (rt, ut), tn);
            }
            lemma_grew_same(u.view().backlog);
            lemma_kept_grew(u.view().backlog, u.view().backlog);
            lemma_quiet_of(v2, now, t, u.view());
        }
        return (t, Ghost(rt), Ghost(ut), Ghost(tn));
    };
    let d = slice_subrange(array_as_slice(rx), 0, len);
    let ghost (tc, rnd) = x;
    proof {
        assert(d@ == rx@.take(len as int));
        reveal(unit_left);
    }
    let (Ghost(run2), Ghost(units2)) = told_half(u, j, path, d, from, now, io, Ghost((v2, t, tc, tn, (p, p0), rnd, len as nat)), run, units, Ghost(rt), Ghost(ut), Tracked(b));
    proof {
        if crate::told_token::all_told(run@, units@) {
            lemma_told_answered(v2, run@, units@, (rt, ut), (run2, units2), tn);
        }
    }
    (t, Ghost(run2), Ghost(units2), Ghost(tn))
}

/// An observation's unit leaves nobody untold.
proof fn lemma_told_observe(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        explained(v, run, units),
        u is Observe,
        crate::told_token::all_told(run, units),
    ensures
        crate::told_token::all_told(run.push(new), units.push(u)),
{
    lemma_explained_len(v, run, units);
    assert(run.push(new).take(run.len() as int) =~= run);
    assert(units.push(u).take(units.len() as int) =~= units);
    crate::told_token::lemma_told_more(run, units, run.push(new), units.push(u));
}

/// So do boot's.
proof fn lemma_told_boot(s: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run[0] == s,
        forall|i: int| 0 <= i < units.len() ==> !(#[trigger] units[i] is Datagram),
    ensures
        crate::told_token::all_told(run, units),
{
    let one = seq![s];
    crate::told_token::lemma_told_none(one);
    assert(run.take(1) =~= one);
    assert(units.take(0) =~= Seq::<Unit>::empty());
    crate::told_token::lemma_told_more(one, Seq::empty(), run, units);
}

/// The connection a datagram's first bytes name.
pub open spec fn routed_to(route: quic::route::SpecTable, d: Seq<u8>) -> Option<ConnId> {
    match route_spec(route, d) {
        quic::route::SpecRoute::Existing(c) => Some(c),
        _ => None,
    }
}

/// Between turns no slot holds a record of loss recovery, so a datagram that left no note left nobody due.
#[verifier::spinoff_prover]
proof fn lemma_told_silent(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, x: (Seq<u8>, Addr, u64), y: (ConnId, SpecRand), r: (Seq<SpecServer>, Seq<Unit>), tn: Turn)
    requires
        explained(v, run, units),
        flushed_but(run, units, run.len() - 1, routed_to(v.route, x.0)),
        crate::told_token::all_told(run, units),
        ran(run, units, r.0, r.1, Some(tn)),
        unit_none((v, x.1, x.2), x.0, y, r, units.len() as int),
    ensures
        crate::told_token::all_told(r.0, r.1),
{
    hide(crate::told_token::left_due);
    reveal(unit_none);
    reveal(explained);
    reveal(ran);
    reveal(crate::compose::ran_part);
    let n = units.len() as int;
    let (d, from, now) = x;
    assert(r.0[n] == v);
    if r.1[n] is Datagram && crate::told_token::left_due(v, d, from, r.0[n + 1]) is Some {
        let j = crate::told_token::left_due(v, d, from, r.0[n + 1])->Some_0;
        assert(v.slots.contains_key(j)) by {
            reveal(crate::told_token::left_due);
        }
        assert(routed_to(v.route, d) != Some(j)) by {
            reveal(crate::told_token::left_due);
        }
        crate::settled::lemma_flushed_but_empty(v.hist, v.cfg, run, units, run.len() - 1, routed_to(v.route, x.0), j);
        assert(false);
    }
    if r.1[n] is Datagram {
        assert(r.1[n] == (Unit::Datagram { d, from, now, rnd: y.1 }));
        assert(crate::told_token::left_due(r.0[n], d, from, r.0[n + 1]) is None);
    }
    assert(crate::told_token::told_for(r.0, r.1, n));
    crate::told_token::lemma_told_datagram(run, units, r.0, r.1);
}

/// The one that was left a note was told, after the datagram's unit.
#[verifier::spinoff_prover]
proof fn lemma_told_answered(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, rt: (Seq<SpecServer>, Seq<Unit>), r: (Seq<SpecServer>, Seq<Unit>), tn: Turn)
    requires
        explained(v, run, units),
        crate::told_token::all_told(run, units),
        ran(run, units, r.0, r.1, Some(tn)),
        ran(rt.0, rt.1, r.0, r.1, None),
        units.len() < rt.1.len() < r.1.len(),
        forall|k: int| units.len() < k < rt.1.len() ==> #[trigger] rt.1[k] is Slot,
        crate::told_token::told_follows_at(r.0, r.1, rt.1.len() as int, units.len() as int),
    ensures
        crate::told_token::all_told(r.0, r.1),
{
    reveal(explained);
    reveal(ran);
    reveal(crate::compose::ran_part);
    let (n, m) = (units.len() as int, rt.1.len() as int);
    assert forall|i: int| n < i < r.1.len() implies !(#[trigger] r.1[i] is Datagram) by {
        if i <= m {
            assert(i == m || r.1[i] is Slot);
        } else {
            assert(crate::compose::is_work(r.1[i]) ==> false);
        }
    }
    assert(crate::told_token::told_for(r.0, r.1, n)) by {
        assert(crate::told_token::told_follows_at(r.0, r.1, m, n));
    }
    crate::told_token::lemma_told_datagram(run, units, r.0, r.1);
}

/// `datagram_step`'s end when a connection is to be told (`Unit::Told`): from the server the datagram's unit left.
#[verifier::spinoff_prover]
fn told_half<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    j: usize,
    path: usize,
    d: &[u8],
    from: Addr,
    now: u64,
    io: &mut I,
    Ghost(x): Ghost<(SpecServer, Option<ConnId>, ConnId, Turn, (Seq<u8>, Seq<u8>), SpecRand, nat)>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    rt: Ghost<Seq<SpecServer>>,
    ut: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        old(u).wf(),
        old(u).view().last_now == now,
        ({
            let (v2, t, tc, tn, p, rnd, len) = x;
            let v3 = old(u).view();
            &&& explained(v2, run@, units@)
            &&& explained(v3, rt@, ut@)
            &&& ran(run@, units@, rt@, ut@, Some(tn))
            &&& crate::served_run::dry(rt@, units@, ut@)
            &&& flush_over(run@, units@, rt@, ut@, t)
            &&& at_draw(v3.hist, rt@, ut@, 3, p.0, p.1)
            // the datagram's unit, its tail behind it
            &&& ut@.len() > units@.len() && rt@[units@.len() as int] == v2
            &&& ut@[units@.len() as int] == (Unit::Datagram { d: d@, from, now, rnd })
            &&& crate::told_token::tell_due(v2, d@, from, rt@[units@.len() as int + 1]) == Some(j as u64)
            &&& forall|k: int| units@.len() < k < ut@.len() ==> #[trigger] ut@[k] is Slot
            &&& clock_read(v3.hist)
            &&& recv_last(v3.hist, now, from, d@)
            &&& (t == Some(tc) || t is None)
            &&& t != Some(j as u64)
            &&& (t matches Some(c) ==> v3.slots.contains_key(c))
            &&& timer_kept(v2, now, t, v3)
            &&& others_kept(v2, t, v3)
            &&& unit_tied(v2, now, p.1, tn, t, v3)
            &&& tn.src is Datagram && tn.pumped is None
            &&& (t matches Some(c) && v2.slots.contains_key(c) ==> cids_after(v2.route, v3.route, p.1))
            &&& dispatch_hist(v2.hist, Ev::Recv { now, from, bytes: d@ }, v3.hist)
            &&& unit_hist(v2.hist, v3.hist, len)
            &&& told_kept(v2, v3)
        }),
        told_slot(old(u).view(), d@, from, (j, path)),
        old(b).n() >= crate::units_g::costs::x_told() + crate::units_g::costs::x_silent(),
    ensures
        final(u).wf(),
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        ({
            let (v2, t, tc, tn, p, rnd, len) = x;
            let v5 = final(u).view();
            &&& explained(v5, r.0@, r.1@)
            &&& ran(run@, units@, r.0@, r.1@, Some(tn))
            &&& crate::served_run::dry(r.0@, units@, r.1@)
            &&& at_draw(v5.hist, r.0@, r.1@, 3, p.0, p.1)
            &&& flush_over(run@, units@, r.0@, r.1@, t)
            &&& crate::told_token::told_follows_at(r.0@, r.1@, ut@.len() as int, units@.len() as int)
            &&& r.1@.len() > ut@.len()
            &&& ran(rt@, ut@, r.0@, r.1@, None)
            &&& told_kept(v2, v5)
            &&& timer_kept(v2, now, t, v5)
            &&& quiet_kept(v2, now, t, v5)
            &&& unit_tied(v2, now, p.1, tn, t, v5)
            &&& (t matches Some(c) ==> v5.slots.contains_key(c))
            &&& (t matches Some(c) && v2.slots.contains_key(c) ==> cids_after(v2.route, v5.route, p.1))
            &&& unit_hist(v2.hist, v5.hist, len)
            &&& others_hushed(v2, t, v5)
        }),
        x.1 matches Some(c) && x.0.slots.contains_key(c) && crate::redue::no_issue(rt@, ut@, units@.len() as int, ut@.len() as int)
            ==> crate::redue::no_issue(r.0@, r.1@, units@.len() as int, r.1@.len() as int),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size == old(u).view().size,
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        old(b).n() - final(b).n() <= crate::units_g::costs::x_told() + crate::units_g::costs::x_silent(),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_told_all(),
{
    let ghost v3 = u.view();
    let ghost (v2, t, tc, tn, p, rnd, len) = x;
    proof {
        reveal(recv_last);
        reveal(told_slot);
    }
    let (Ghost(run2), Ghost(units2)) = tell_after(u, j, path, d, from, now, io, Ghost(rnd), Ghost(units@.len() as int), rt, ut, Tracked(b));
    let ghost v5 = u.view();
    proof {
        crate::marks::lemma_ran_prefix(rt@, ut@, run2, units2, None);
        crate::marks::lemma_ran_prefix(run@, units@, rt@, ut@, Some(tn));
        if crate::redue::no_issue(rt@, ut@, units@.len() as int, ut@.len() as int) {
            crate::marks::lemma_quiet_no_issue(u.view(), run2, units2, ut@.len() as int);
            crate::marks::lemma_no_issue_join(run@, units@, rt@, ut@, run2, units2);
        }
        lemma_dgram_told((v2, v3, v5), (run@, units@), (rt@, ut@), (run2, units2), t, tc, j as u64, now, tn, p, d@, from, len);
        lemma_hushed_told(v2, v3, v5, t, j as u64);
    }
    (Ghost(run2), Ghost(units2))
}

/// The `Told` unit and its transmit change connection `j` alone, and leave it draining.
proof fn lemma_hushed_told(v2: SpecServer, v3: SpecServer, v5: SpecServer, t: Option<ConnId>, j: ConnId)
    requires
        others_kept(v2, t, v3),
        others_kept(v3, Some(j), v5),
        ended_at(v5, j),
    ensures
        others_hushed(v2, t, v5),
{
    reveal(ended_at);
    reveal(others_hushed);
    reveal(others_kept);
}

/// What a note of `on_datagram`'s says of the connection it names, as `tell_after` asks it.
proof fn lemma_note_due(v: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, m: SpecServer, j: usize, path: usize, end: SpecServer, c: Option<ConnId>)
    requires
        dispatch_ok(v, d, from, now, rnd, m),
        crate::units_g::dgram::told_note(v, d, from, m, Some((j, path)), end, c),
    ensures
        crate::told_token::tell_due(v, d, from, m) == Some(j as u64),
        d.len() <= MAX_RECV ==> told_slot(end, d, from, (j, path)),
        c != Some(j as u64),
        recv_last(m.hist, now, from, d),
        m.hist == v.hist.push(Ev::Recv { now, from, bytes: d }),
{
    reveal(recv_last);
    reveal(told_slot);
    assert(m.hist =~= v.hist.push(Ev::Recv { now, from, bytes: d })) by {
        reveal(crate::told_token::told_pair);
    }
}

/// The transmit after the `Told` unit leaves it behind its datagram.
proof fn lemma_told_still(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, k: int, i: int)
    requires
        explained(v, run, units),
        0 <= i < k < units.len(),
        run2.len() >= run.len() && run2.take(run.len() as int) == run,
        units2.len() >= units.len() && units2.take(units.len() as int) == units,
        crate::told_token::told_follows_at(run, units, k, i),
    ensures
        crate::told_token::told_follows_at(run2, units2, k, i),
{
    hide(crate::told_token::told_follows_at);
    lemma_explained_len(v, run, units);
    crate::told_token::lemma_follows_at_kept(run, units, run2, units2, k, i);
}

/// What `datagram_step` says of a unit that a `Told` followed: from the server before (`v.0`), after the datagram's unit
/// (`v.1`) and after the told connection was swept (`v.2`).
#[verifier::spinoff_prover]
proof fn lemma_dgram_told(
    v: (SpecServer, SpecServer, SpecServer),
    r0: (Seq<SpecServer>, Seq<Unit>),
    rt: (Seq<SpecServer>, Seq<Unit>),
    r2: (Seq<SpecServer>, Seq<Unit>),
    t: Option<ConnId>,
    tc: ConnId,
    j: ConnId,
    now: u64,
    tn: Turn,
    p: (Seq<u8>, Seq<u8>),
    d: Seq<u8>,
    from: Addr,
    len: nat,
)
    requires
        explained(v.0, r0.0, r0.1),
        explained(v.1, rt.0, rt.1),
        explained(v.2, r2.0, r2.1),
        ran(r0.0, r0.1, rt.0, rt.1, Some(tn)),
        ran(rt.0, rt.1, r2.0, r2.1, None),
        crate::served_run::dry(rt.0, r0.1, rt.1),
        crate::served_run::dry(r2.0, rt.1, r2.1),
        none_drew(rt.0, rt.1, r2.0, r2.1),
        flush_over(r0.0, r0.1, rt.0, rt.1, t),
        r2.1.len() > 1 && swept_at(r2.0, r2.1, r2.1.len() - 2, j),
        at_draw(v.1.hist, rt.0, rt.1, 3, p.0, p.1),
        t == Some(tc) || t is None,
        t != Some(j),
        t matches Some(c) ==> v.1.slots.contains_key(c),
        timer_kept(v.0, now, t, v.1),
        others_kept(v.0, t, v.1),
        unit_tied(v.0, now, p.1, tn, t, v.1),
        tn.src is Datagram,
        tn.pumped is None,
        t matches Some(c) && v.0.slots.contains_key(c) ==> cids_after(v.0.route, v.1.route, p.1),
        dispatch_hist(v.0.hist, Ev::Recv { now, from, bytes: d }, v.1.hist),
        unit_hist(v.0.hist, v.1.hist, len),
        told_kept(v.0, v.1),
        told_kept(v.1, v.2),
        v.2.hist == v.1.hist,
        v.2.cfg == v.1.cfg && v.2.last_now == v.1.last_now && v.2.size == v.1.size,
        v.1.slots.contains_key(j),
        units_frame(v.1, v.2, Some(j)),
        v.2.slots.contains_key(j),
        others_kept(v.1, Some(j), v.2),
        cids_fewer(v.1.route, v.2.route),
        ring_kept(v.1.backlog, v.2.backlog),
        now < u64::MAX && ready(v.1.slots[j].q, now) ==> !slot_due(v.2, j, now),
        ready_kept(v.1.slots[j].q, v.2.slots[j].q, now),
    ensures
        ran(r0.0, r0.1, r2.0, r2.1, Some(tn)),
        crate::served_run::dry(r2.0, r0.1, r2.1),
        at_draw(v.2.hist, r2.0, r2.1, 3, p.0, p.1),
        flush_over(r0.0, r0.1, r2.0, r2.1, t),
        told_kept(v.0, v.2),
        timer_kept(v.0, now, t, v.2),
        quiet_kept(v.0, now, t, v.2),
        unit_tied(v.0, now, p.1, tn, t, v.2),
        t matches Some(c) ==> v.2.slots.contains_key(c),
        t matches Some(c) && v.0.slots.contains_key(c) ==> cids_after(v.0.route, v.2.route, p.1),
        unit_hist(v.0.hist, v.2.hist, len),
{
    let (v2, v3, v5) = v;
    lemma_ran_trans(r0.0, r0.1, rt.0, rt.1, r2.0, r2.1, Some(tn), None);
    lemma_told_trans(v2, v3, v5);
    lemma_explained_len(v3, rt.0, rt.1);
    assert(rt.0.len() <= r2.0.len() && r2.0.take(rt.0.len() as int) == rt.0) by {
        reveal(ran);
        reveal(crate::compose::ran_part);
    }
    crate::served_run::lemma_dry_trans(rt.0, r0.1, rt.1, r2.0, r2.1);
    lemma_flush_swept(r0.0, r0.1, v3, rt.0, rt.1, v5, r2.0, r2.1, t, j);
    lemma_quiet_same(v3.hist);
    lemma_kept_draw(v3.hist, rt.0, rt.1, v3.hist, r2.0, r2.1);
    lemma_draw_on(v3.hist, rt.0, rt.1, v3.hist, r2.0, r2.1, 3, 3, p.0, p.0, p.1);
    assert(timer_kept(v2, now, t, v5)) by {
        reveal(timer_kept);
        reveal(others_kept);
        assert forall|c: ConnId| now < u64::MAX && #[trigger] timer_quiet(v2, c, now) implies if t == Some(c) {
            slot_due(v5, c, now) || timer_quiet(v5, c, now)
        } else {
            !slot_due(v5, c, now)
        } by {
            if c == j {
                assert(v3.slots[j] == v2.slots[j]);
            } else {
                assert(v5.timers.contains_key(c) <==> v3.timers.contains_key(c));
                if t == Some(c) {
                    assert(v5.slots[c] == v3.slots[c]);
                }
            }
        }
    }
    assert(unit_tied(v2, now, p.1, tn, t, v5)) by {
        reveal(unit_tied);
        assert(dispatch_hist(v2.hist, Ev::Recv { now, from, bytes: d }, v5.hist));
    }
    lemma_quiet_told(v2, v3, v5, now, t, j);
}

/// `one_unit` with nothing to do: the server and its run stay as they are.
proof fn lemma_idle_unit(
    v2: SpecServer, now: u64, dgrams_next: bool, ask: Option<Ask>, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>,
)
    requires
        explained(v2, run, units),
        at_draw(v2.hist, run, units, 2, p, m),
        v2.backlog.len() == 0,
        nothing_came(ask),
        v2.last_now == now,
    ensures
        ({
            let tn = turn_of_unit(Src::Nothing, true, 0, v2.backlog, v2.backlog, ask);
            &&& ran(run, units, run, units, Some(tn))
            &&& at_draw(v2.hist, run, units, 3, p, m)
            &&& timer_kept(v2, now, None, v2)
            &&& work_fair(dgrams_next, tn, dgrams_next)
            &&& unit_tied(v2, now, m, tn, None, v2)
            &&& unit_hist(v2.hist, v2.hist, 0)
            &&& told_kept(v2, v2)
        }),
{
    let tn = turn_of_unit(Src::Nothing, true, 0, v2.backlog, v2.backlog, ask);
    lemma_told_refl(v2);
    lemma_quiet_same(v2.hist);
    lemma_none_drew_refl(run, units);
    lemma_kept_draw(v2.hist, run, units, v2.hist, run, units);
    lemma_draw_on(v2.hist, run, units, v2.hist, run, units, 2, 3, p, p, m);
    lemma_ran_refl(v2, run, units);
    lemma_ran_idle(run, units, run, units, tn);
    lemma_grew_same(v2.backlog);
    lemma_unit_fair(v2.backlog, dgrams_next, false, ask, Src::Nothing, true, 0, v2.backlog);
    reveal(unit_tied);
    reveal(timer_kept);
    lemma_others_frame(v2, None, v2);
}

/// The work's unit: a backlog step or the held datagram, whose turn it is when both wait. `r.0` is
/// the slot it touched, `r.1` what stays held, `r.4` the bytes it received, `r.5` whose turn is next, `r.6` the turn.
#[verifier::spinoff_prover]
fn one_unit<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &mut Pool,
    Ghost(p): Ghost<Seq<u8>>,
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
        old(u).view().last_now == now,
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 2, p, old(pool)@),
        tokens_synced(old(u).view()),
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        dgrams_next || old(u).view().backlog.len() == 0 ==> held is Some || nothing_came(ask),
        // the connection the work is for had its due timers served (`wake::worked_run`)
        old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some) ==> timers_run(old(u).view(), old(u).view().backlog[0], now),
        !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> forall|x: ConnId|
            route_spec(old(u).view().route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            ==> #[trigger] timers_run(old(u).view(), x, now)),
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
        ran(run@, units@, r.2@, r.3@, Some(r.6@)),
        crate::served_run::dry(r.2@, units@, r.3@),
        at_draw(final(u).view().hist, r.2@, r.3@, 3, p, old(pool)@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().size <= old(u).view().size + size_step(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        r.1 matches Some((len, _)) ==> len <= MAX_RECV,
        timer_kept(old(u).view(), now, r.0, final(u).view()),
        quiet_kept(old(u).view(), now, r.0, final(u).view()),
        r.0 matches Some(c) && old(u).view().slots.contains_key(c) ==> cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        work_fair(dgrams_next, r.6@, r.5),
        r.6@.fore == old(u).view().backlog,
        ring_kept(r.6@.mid, final(u).view().backlog),
        r.6@.ask == ask,
        flush_over(run@, units@, r.2@, r.3@, r.0),
        crate::told_token::all_told(run@, units@) && (!(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _))
            ==> flushed_but(run@, units@, run@.len() - 1, routed_to(old(u).view().route, rx@.subrange(0, len as int)))))
            ==> crate::told_token::all_told(r.2@, r.3@),
        unit_tied(old(u).view(), now, old(pool)@, r.6@, r.0, final(u).view()),
        // the connection the work is for (`Units::aim`): the backlog's head, or the one the datagram's route names
        old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some) ==> (r.0 matches Some(c) ==> c == old(u).view().backlog[0]),
        !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> forall|c: ConnId|
            #[trigger] old(u).view().slots.contains_key(c) && route_spec(old(u).view().route, rx@.subrange(0, len as int))
                == quic::route::SpecRoute::Existing(c) ==> (r.0 matches Some(x) ==> x == c)),
        !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) && held is None ==> r.0 is None,
        !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> r.6@.pumped is None,
        unit_hist(old(u).view().hist, final(u).view().hist, r.4@),
        r.4@ <= MAX_RECV,
        told_kept(old(u).view(), final(u).view()),
        old(b).n() - final(b).n() <= x_datagram(r.4@, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_middle(r.4@),
        // a Version Negotiation datagram's unit makes only its answer
        U::capped() && !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, from)) ==> route_spec(
            old(u).view().route, rx@.subrange(0, len as int)) is VersionNegotiation ==> final(b).asked() + quic::api_spec::mem_ask::m_vn()
            <= old(b).asked() + m_middle(r.4@)),
{
    hide(m_middle);
    let ghost v2 = u.view();
    proof {
        u.lemma_wf();
        lemma_unit_asks(0);
        if let Some((len, _)) = held {
            lemma_unit_asks(len as nat);
        }
    }
    if u.has_backlog() && !(dgrams_next && held.is_some()) {
        let (c, rt, ut, tn, ran) = backlog_step(
            u,
            now,
            pool,
            Ghost(p),
            Ghost(held is Some),
            Ghost(dgrams_next),
            Ghost(ask),
            run,
            units,
            Tracked(b),
        );
        proof {
            if crate::told_token::all_told(run@, units@) {
                crate::told_token::lemma_told_ran(run@, units@, rt@, ut@, Some(tn@));
            }
            lemma_grew_same(u.view().backlog);
            lemma_kept_grew(u.view().backlog, u.view().backlog);
            lemma_quiet_of(v2, now, c, u.view());
        }
        // one put off hands nothing over: the next turn is the backlog's still, if this one was
        return (c, held, rt, ut, Ghost(0), ran || dgrams_next, tn);
    }
    match held {
        Some((len, from)) => {
            let (t, rt, ut, tn) = datagram_step(
                u,
                now,
                pool,
                Ghost(p),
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
            proof {
                lemma_answered_asked(v2, rx@.subrange(0, len as int), from);
            }
            (t, None, rt, ut, Ghost(len as nat), false, tn)
        },
        None => {
            let ghost tn = turn_of_unit(Src::Nothing, true, 0, v2.backlog, v2.backlog, ask);
            proof {
                lemma_idle_unit(v2, now, dgrams_next, ask, run@, units@, p, pool@);
                lemma_grew_same(v2.backlog);
                lemma_kept_grew(v2.backlog, v2.backlog);
                lemma_ran_refl(v2, run@, units@);
                crate::served_run::lemma_dry_refl(run@, units@);
                assert(others_kept(v2, None, v2) && timer_kept(v2, now, None, v2)) by {
                    reveal(others_kept);
                    reveal(timer_kept);
                }
                lemma_quiet_of(v2, now, None, v2);
                lemma_flush_step(v2, run@, units@, v2, run@, units@, None, None);
            }
            (None, None, run, units, Ghost(0), dgrams_next, Ghost(tn))
        },
    }
}

/// Two steps on slot `t`, each queueing at most one slot at the ring's end, queue at most one: `t`, once.
proof fn lemma_ring_once(a: Seq<ConnId>, b: Seq<ConnId>, c: Seq<ConnId>, t: ConnId)
    requires
        ring_grew(a, b),
        ring_grew(b, c),
        b == a || backlog_kept(a, b, Some(t)),
        c == b || backlog_kept(b, c, Some(t)),
        c.no_duplicates(),
    ensures
        ring_grew(a, c),
{
    reveal(ring_grew);
    reveal(backlog_kept);
    if b != a && c != b {
        let (x, y) = (b.last(), c.last());
        assert(b == a.push(x) && c == b.push(y));
        assert(c[b.len() - 1] == x && c[c.len() - 1] == y);
        assert(x != y);
        if x != t {
            assert(b.contains(x)) by {
                assert(b[b.len() - 1] == x);
            }
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert(c[i] == x);
        } else {
            assert(y != t);
            assert(c.contains(y));
            assert(b.contains(y));
            let i = choose|i: int| 0 <= i < b.len() && b[i] == y;
            assert(c[i] == y);
        }
    }
}

/// `vm` is `v3` with the queue of the slot about to transmit, if any, drained.
#[verifier::opaque]
pub open spec fn drained_of(v3: SpecServer, touched: Option<ConnId>, vm: SpecServer) -> bool {
    match touched {
        Some(c) => drain_ok(v3, c, vm),
        None => vm == v3,
    }
}

/// What the drain before the transmit leaves of `touched`'s slot (opaque: `work_rest`'s rlimit).
#[verifier::opaque]
pub open spec fn drained_clean(touched: Option<ConnId>, v: SpecServer) -> bool {
    &&& slots_sound(v)
    &&& touched matches Some(c) ==> v.slots.contains_key(c) ==> !quic::conn::v_has_records(v.slots[c].q.v_conn_spec())
}

/// The queue's drain after the timer's second turn (`again`), of `work_rest`'s views: what the end of the work reads of `vm` it
/// reads of `vd`.
proof fn lemma_drained_rest(v3: SpecServer, vm: SpecServer, vd: SpecServer, now: u64, touched: Option<ConnId>, again: bool)
    requires
        told_kept(v3, vm),
        ring_kept(v3.backlog, vm.backlog),
        none_new(v3, vm),
        vm.hist == v3.hist,
        again ==> units_frame(v3, vm, touched),
        again ==> touched is Some,
        !again ==> vm == v3,
        again && now < u64::MAX ==> ready(vm.slots[touched->Some_0].q, now),
        touched matches Some(c) ==> drain_ok(vm, c, vd) && told_kept(vm, vd),
        none_new(vm, vd),
        touched is None ==> vd == vm,
    ensures
        told_kept(v3, vd),
        ring_kept(v3.backlog, vd.backlog),
        none_new(v3, vd),
        vd.hist == v3.hist,
        again ==> units_frame(v3, vd, touched),
        !again ==> drained_of(v3, touched, vd),
        again && now < u64::MAX ==> ready(vd.slots[touched->Some_0].q, now),
{
    reveal(drained_of);
    reveal(crate::units_g::transmit::drain_ok);
    reveal(crate::units_g::transmit::ready_kept);
    if touched is Some {
        if again {
            lemma_frame_join(v3, vm, vd, touched);
        }
    }
    if touched is Some {
        lemma_told_trans(v3, vm, vd);
        lemma_kept_grew(vm.backlog, vd.backlog);
        lemma_kept_trans(v3.backlog, vm.backlog, vd.backlog);
    }
}

/// A drain of slot `c` after a step on it leaves every other slot as that step did.
proof fn lemma_frame_drained(v0: SpecServer, v2: SpecServer, v3: SpecServer, vd: SpecServer, c: ConnId)
    requires
        units_frame(v2, v3, Some(c)),
        drain_ok(v3, c, vd),
    ensures
        units_frame(v2, vd, Some(c)),
        others_kept(v0, Some(c), v3) ==> others_kept(v0, Some(c), vd),
{
    reveal(crate::units_g::transmit::drain_ok);
    lemma_frame_join(v2, v3, vd, Some(c));
    reveal(others_kept);
}

/// A drain of slot `c` after a step that left the others as they were leaves them so.
proof fn lemma_drained_others(v0: SpecServer, v3: SpecServer, vd: SpecServer, c: ConnId)
    requires
        others_kept(v0, Some(c), v3),
        drain_ok(v3, c, vd),
    ensures
        others_kept(v0, Some(c), vd),
{
    reveal(crate::units_g::transmit::drain_ok);
    reveal(others_kept);
}

/// A timer's unit that ran its slot still has after a drain.
proof fn lemma_drain_timer_ran(v2: SpecServer, now: u64, c: ConnId, v3: SpecServer, vd: SpecServer)
    requires
        timer_ran(v2, now, Some(c), v3),
        drain_ok(v3, c, vd),
    ensures
        timer_ran(v2, now, Some(c), vd),
{
    reveal(crate::wake::served_calm);
    reveal(crate::units_g::transmit::drain_ok);
    reveal(crate::units_g::transmit::ready_kept);
}

/// A transmit after a drain of its slot keeps of the view before the drain what one without it keeps.
proof fn lemma_drain_quiet(v3: SpecServer, c: ConnId, vd: SpecServer, v4: SpecServer, now: u64)
    requires
        drain_ok(v3, c, vd),
        sent_quiet(vd, Some(c), now, v4),
    ensures
        sent_quiet(v3, Some(c), now, v4),
{
    reveal(crate::units_g::transmit::drain_ok);
    reveal(sent_quiet);
    reveal(crate::units_g::transmit::ready_kept);
}

/// Once loss recovery's queue is empty no packet acknowledged waits in it (RFC 9000 §13.3): what a transmit asks (`theorem::unit_turn`).
proof fn lemma_drained_counted(v: SpecServer, slot: ConnId)
    requires
        slots_sound(v),
        v.slots.contains_key(slot),
        !quic::conn::v_has_records(v.slots[slot].q.v_conn_spec()),
    ensures
        queue_counted(v.slots[slot].q),
{
    let q = v.slots[slot].q;
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
        reveal(slots_sound);
    }
    reveal(quic::conn::conn_ld_ok);
    assert(quic::api_spec::ld_fold::waiting(q.h3s.conn.ld.now_state().v.backlog) =~= Seq::empty());
}

/// The transmit of `transmit_touched`, after its drain.
#[verifier::spinoff_prover]
fn transmit_polled<'a, U: Units<'a>, I: Io>(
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
        touched matches Some(c) ==> old(u).view().slots.contains_key(c) && crate::theorem::none_waiting(old(u).view().slots[c].q),
        explained(old(u).view(), run@, units@),
        old(u).view().last_now == now,
        clock_read(old(u).view().hist),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(b).n() >= x_transmit(out_max(), old(u).view().size),
        // what it sends on has no path validation over (`served_paths`)
        touched matches Some(c) ==> now < u64::MAX ==> may_send(old(u).view().slots[c].q, now),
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
        none_drew(run@, units@, r.0@, r.1@),
        quiet_on(old(u).view().hist, final(u).view().hist),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        crate::redue::no_issue(r.0@, r.1@, units@.len() as int, r.1@.len() as int),
        draw_kept(old(u).view().hist, run@, units@, final(u).view().hist, r.0@, r.1@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().hist.len() >= old(u).view().hist.len(),
        final(u).view().hist.take(old(u).view().hist.len() as int) == old(u).view().hist,
        all_sent(final(u).view().hist, old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        r.2@ == sent_bytes(
            final(u).view().hist.subrange(old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        ),
        touched matches Some(c) ==> sent_later(old(u).view(), c, now, final(u).view()),
        touched matches Some(c) ==> r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, c),
        sent_quiet(old(u).view(), touched, now, final(u).view()),
        none_new(old(u).view(), final(u).view()),
        told_kept(old(u).view(), final(u).view()),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        final(u).view().backlog == old(u).view().backlog || backlog_kept(old(u).view().backlog, final(u).view().backlog, touched),
        match touched {
            Some(c) => sent_polled(old(u).view(), c, now, final(u).view()),
            None => final(u).view() == old(u).view(),
        },
        old(b).n() - final(b).n() <= x_transmit(r.2@, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_unit_transmit(grown(old(u).view().hist, final(u).view().hist)),
        !(touched matches Some(c) && crate::order::early(old(u).view(), c, now)) ==> crate::order::kept(run@, units@, r.0@, r.1@),
{
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        lemma_transmit_rises(0, 0);
        reveal(sent_quiet);
    }
    match touched {
        Some(slot) => {
            let Ghost(m) = u.transmit(slot, now, io, Tracked(b));
            let ghost v4 = u.view();
            let ghost mut r4 = Seq::<SpecServer>::empty();
            let ghost mut u4 = Seq::<Unit>::empty();
            proof {
                assert(run@.len() > 0) by {
                    reveal(explained);
                }
                lemma_drained_counted(v3, slot);
                crate::wake::lemma_sent_run(v3, slot, now, m);
                let (a, c) = lemma_unit_preserves_transmit(v3, run@, units@, slot, now, m, v4);
                reveal(sent_polled);
                assert(sent_polled(v3, slot, now, v4));
                lemma_tally_sent(old(io).seen(), io.seen(), v3.hist, v4.hist);
                r4 = a;
                u4 = c;
                lemma_quiet_sent(v3.hist, v4.hist);
                lemma_kept_draw(v3.hist, run@, units@, v4.hist, r4, u4);
                u.lemma_wf();
                lemma_sent_polled(v3, slot, now, v4);
                crate::marks::lemma_quiet_no_issue(v4, r4, u4, units@.len() as int);
            }
            (Ghost(r4), Ghost(u4), Ghost(sent_since(v3, v4)))
        },
        None => {
            proof {
                lemma_told_refl(v3);
                lemma_ran_refl(v3, run@, units@);
                lemma_grew_same(v3.backlog);
                lemma_quiet_same(v3.hist);
                lemma_none_drew_refl(run@, units@);
                assert(crate::redue::no_issue(run@, units@, units@.len() as int, units@.len() as int)) by {
                    reveal(crate::redue::no_issue);
                }
                lemma_kept_draw(v3.hist, run@, units@, v3.hist, run@, units@);
                assert(v3.hist.take(v3.hist.len() as int) =~= v3.hist);
                assert(v3.hist.subrange(v3.hist.len() as int, v3.hist.len() as int) =~= Seq::<Ev>::empty());
            }
            (run, units, Ghost(0))
        },
    }
}

/// `transmit_touched`'s drain: `slot`'s queue taken in, with the run that explains it.
fn drain_before<'a, U: Units<'a>>(
    u: &mut U,
    slot: ConnId,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<SpecServer>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        old(u).view().slots.contains_key(slot),
        old(b).n() >= x_drain(),
    ensures
        final(u).wf(),
        final(u).view() == r.2@,
        none_drew(run@, units@, r.0@, r.1@),
        r.2@.backlog == old(u).view().backlog || backlog_kept(old(u).view().backlog, r.2@.backlog, Some(slot)),
        ring_grew(old(u).view().backlog, r.2@.backlog),
        final(u).view().slots.contains_key(slot),
        explained(r.2@, r.0@, r.1@),
        r.0@.len() > 0,
        ran(run@, units@, r.0@, r.1@, None),
        crate::redue::no_issue(r.0@, r.1@, units@.len() as int, r.1@.len() as int),
        draw_kept(old(u).view().hist, run@, units@, r.2@.hist, r.0@, r.1@),
        drain_ok(old(u).view(), slot, r.2@),
        told_kept(old(u).view(), r.2@),
        none_new(old(u).view(), r.2@),
        r.2@.hist == old(u).view().hist,
        r.2@.cfg == old(u).view().cfg,
        r.2@.last_now == old(u).view().last_now,
        r.2@.size == old(u).view().size,
        !quic::conn::v_has_records(r.2@.slots[slot].q.v_conn_spec()),
        slots_sound(r.2@),
        old(b).n() - final(b).n() <= x_drain(),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_drain(),
        crate::order::kept(run@, units@, r.0@, r.1@),
{
    proof {
        u.lemma_wf();
    }
    let Ghost(vs) = u.drain(slot, Tracked(b));
    let ghost vd = u.view();
    let ghost mut rd = Seq::<SpecServer>::empty();
    let ghost mut ud = Seq::<Unit>::empty();
    proof {
        reveal(drain_ok);
        u.lemma_wf();
        assert(slot_tail(slot, vs));
        reveal(explained);
        let (a, c) = lemma_unit_preserves_tail(run@, units@, slot, vs);
        rd = a;
        ud = c;
        crate::marks::lemma_quiet_no_issue(vd, rd, ud, units@.len() as int);
        assert(vd.hist.take(vd.hist.len() as int) =~= vd.hist);
        lemma_quiet_sent(old(u).view().hist, vd.hist);
        lemma_kept_draw(old(u).view().hist, run@, units@, vd.hist, rd, ud);
    }
    (Ghost(rd), Ghost(ud), Ghost(vd))
}

/// `transmit` on the slot the unit touched, if any.
#[verifier::spinoff_prover]
fn transmit_touched<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    touched: Option<ConnId>,
    now: u64,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, Ghost<SpecServer>))
    requires
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        old(u).view().last_now == now,
        clock_read(old(u).view().hist),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(b).n() >= x_drain() + x_transmit(out_max(), old(u).view().size),
        // what it sends on has no path validation over (`served_paths`)
        touched matches Some(c) ==> now < u64::MAX ==> may_send(old(u).view().slots[c].q, now),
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
        ran(run@, units@, r.0@, r.1@, None),
        crate::redue::no_issue(r.0@, r.1@, units@.len() as int, r.1@.len() as int),
        draw_kept(old(u).view().hist, run@, units@, final(u).view().hist, r.0@, r.1@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        final(u).view().hist.len() >= old(u).view().hist.len(),
        final(u).view().hist.take(old(u).view().hist.len() as int) == old(u).view().hist,
        all_sent(final(u).view().hist, old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        r.2@ == sent_bytes(
            final(u).view().hist.subrange(old(u).view().hist.len() as int, final(u).view().hist.len() as int),
        ),
        // `r.3`: after the drain of `touched`'s queue, ahead of its transmit
        touched matches Some(c) ==> drain_ok(old(u).view(), c, r.3@) && told_kept(old(u).view(), r.3@),
        // no record waits at the transmit's first poll: every acknowledgment read has been taken in (RFC 9000 §13.3)
        touched matches Some(c) ==> !quic::conn::v_has_records(r.3@.slots[c].q.v_conn_spec()),
        drained_clean(touched, r.3@),
        none_new(old(u).view(), r.3@),
        told_kept(r.3@, final(u).view()),
        none_new(r.3@, final(u).view()),
        touched is None ==> r.3@ == old(u).view(),
        r.3@.hist == old(u).view().hist,
        ring_grew(r.3@.backlog, final(u).view().backlog),
        sent_quiet(r.3@, touched, now, final(u).view()),
        touched matches Some(c) ==> sent_later(r.3@, c, now, final(u).view()),
        touched matches Some(c) ==> r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, c),
        sent_quiet(old(u).view(), touched, now, final(u).view()),
        told_kept(old(u).view(), final(u).view()),
        ring_grew(old(u).view().backlog, final(u).view().backlog),
        match touched {
            Some(c) => sent_polled(r.3@, c, now, final(u).view()),
            None => final(u).view() == old(u).view(),
        },
        old(b).n() - final(b).n() <= x_drain() + x_transmit(r.2@, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_drain() + m_unit_transmit(grown(old(u).view().hist, final(u).view().hist)),
        !(touched matches Some(c) && crate::order::early(old(u).view(), c, now)) ==> crate::order::kept(run@, units@, r.0@, r.1@),
{
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        reveal(sent_quiet);
    }
    match touched {
        Some(slot) => {
            let (Ghost(rd), Ghost(ud), Ghost(vd)) = drain_before(u, slot, run, units, Tracked(b));
            proof {
                assert(!crate::order::early(old(u).view(), slot, now) ==> !crate::order::early(vd, slot, now)) by {
                    reveal(crate::units_g::transmit::drain_ok);
                    reveal(crate::units_g::transmit::ready_kept);
                }
                u.lemma_wf();
                reveal(crate::units_g::transmit::drain_ok);
                reveal(crate::units_g::transmit::ready_kept);
                if now < u64::MAX {
                    let (q0, q1) = (v3.slots[slot].q, u.view().slots[slot].q);
                    assert(may_send(q0, now));
                    assert(crate::units_g::transmit::ready_kept(q0, q1));
                    assert(may_send(q1, now)) by {
                        if conn_open(q1) {
                            assert(conn_open(q0));
                            assert(crate::served_paths::paths_served(q0, now));
                        }
                    }
                }
            }
            let (Ghost(r4), Ghost(u4), Ghost(out)) = transmit_polled(u, touched, now, io, Ghost(rd), Ghost(ud), Tracked(b));
            let ghost v4 = u.view();
            proof {
                u.lemma_wf();
                lemma_ran_trans(run@, units@, rd, ud, r4, u4, None, None);
                lemma_none_drew_trans(run@, units@, rd, ud, r4, u4);
                crate::marks::lemma_ran_prefix(run@, units@, rd, ud, None);
                crate::marks::lemma_ran_prefix(rd, ud, r4, u4, None);
                crate::marks::lemma_no_issue_join(run@, units@, rd, ud, r4, u4);
                lemma_kept_draw(v3.hist, run@, units@, v4.hist, r4, u4);
                lemma_told_trans(v3, vd, v4);
                lemma_ring_once(v3.backlog, vd.backlog, v4.backlog, slot);
                lemma_drain_quiet(v3, slot, vd, v4, now);
                reveal(drained_clean);
            }
            (Ghost(r4), Ghost(u4), Ghost(out), Ghost(vd))
        },
        None => {
            proof {
                u.lemma_wf();
                reveal(drained_clean);
            }
            let (Ghost(r4), Ghost(u4), Ghost(out)) = transmit_polled(u, touched, now, io, run, units, Tracked(b));
            (Ghost(r4), Ghost(u4), Ghost(out), Ghost(v3))
        },
    }
}

/// What a turn's first half may cost: a due timer's unit, the look at its pool and its transmit of `out` bytes.
pub open spec fn half_cost(due: bool, n: nat, out: nat) -> nat {
    if due {
        x_timer(n) + x_clash() + x_drain() + x_transmit(out, n + size_step())
    } else {
        0
    }
}

/// What the work may cost, its connection's timer served again among it, and the drain of its queue before the transmit.
pub open spec fn work_cost(n: nat, din: nat, out: nat) -> nat {
    x_datagram(din, n + size_step()) + 3 * x_spare() + x_timer(n + size_step()) + x_drain() + x_transmit(out, n + 2 * size_step())
}

/// What a transmit on `touched` keeps for the rest of the turn: few datagrams, one step's growth, the connection IDs, and the
/// slot's timers past `now`.
#[verifier::opaque]
pub open spec fn sent_quiet(old: SpecServer, touched: Option<ConnId>, now: u64, new: SpecServer) -> bool {
    &&& new.hist.len() <= old.hist.len() + MAX_POLL_DGRAMS
    &&& new.size <= old.size + size_step()
    &&& cids_fewer(old.route, new.route)
    &&& touched matches Some(c) ==> (now < u64::MAX && ready(old.slots[c].q, now) ==> ready(new.slots[c].q, now))
}

/// A connection's timers were all past `now` (`on_timeout` ran and nothing since moved one back) and its slot's is.
pub open spec fn timer_quiet(v: SpecServer, c: ConnId, now: u64) -> bool {
    &&& v.slots.contains_key(c)
    &&& ready(v.slots[c].q, now)
    &&& !slot_due(v, c, now)
}

/// A unit that leaves slot `t` to transmit, if any, leaves every other slot as it was, and keeps every quiet timer, but that
/// `t`'s may be due again.
#[verifier::opaque]
pub open spec fn timer_kept(old: SpecServer, now: u64, t: Option<ConnId>, new: SpecServer) -> bool {
    now < u64::MAX ==> forall|c: ConnId| #[trigger] timer_quiet(old, c, now) ==> if t == Some(c) {
        slot_due(new, c, now) || timer_quiet(new, c, now)
    } else {
        !slot_due(new, c, now)
    }
}

/// A unit that leaves slot `t` to transmit, if any, keeps every other quiet timer quiet, also of a slot that was told of another's token.
#[verifier::opaque]
pub open spec fn quiet_kept(old: SpecServer, now: u64, t: Option<ConnId>, new: SpecServer) -> bool {
    now < u64::MAX ==> forall|c: ConnId| t != Some(c) && #[trigger] timer_quiet(old, c, now) && new.slots.contains_key(c) ==> timer_quiet(new, c, now)
}

proof fn lemma_quiet_of(v: SpecServer, now: u64, t: Option<ConnId>, m: SpecServer)
    requires
        others_kept(v, t, m),
        timer_kept(v, now, t, m),
    ensures
        quiet_kept(v, now, t, m),
{
    reveal(quiet_kept);
    reveal(timer_kept);
    reveal(others_kept);
}

/// ... and after `j` is told: it stays ready, and its timer is not due.
proof fn lemma_quiet_told(v: SpecServer, m: SpecServer, w: SpecServer, now: u64, t: Option<ConnId>, j: ConnId)
    requires
        others_kept(v, t, m),
        timer_kept(v, now, t, m),
        timer_kept(v, now, t, w),
        others_kept(m, Some(j), w),
        t != Some(j),
        m.slots.contains_key(j),
        w.slots.contains_key(j),
        ready_kept(m.slots[j].q, w.slots[j].q, now),
    ensures
        quiet_kept(v, now, t, w),
{
    reveal(quiet_kept);
    reveal(timer_kept);
    reveal(others_kept);
    reveal(ready_kept);
    assert forall|c: ConnId| now < u64::MAX && t != Some(c) && #[trigger] timer_quiet(v, c, now) && w.slots.contains_key(c) implies timer_quiet(w, c, now) by {
        if c != j {
            assert(m.slots.contains_key(c));
        } else {
            assert(!slot_due(m, c, now));
        }
    }
}

proof fn lemma_timer_kept(old: SpecServer, now: u64, r: UnitOut, new: SpecServer)
    requires
        timer_left(old, now, r, new),
        units_frame(old, new, Some(r.1@)),
        unit_frame(old, new, r.0),
        units_inv(new),
    ensures
        timer_kept(old, now, r.0, new),
        others_kept(old, r.0, new),
{
    reveal(timer_kept);
    reveal(others_kept);
}

/// The first half's end: what became of the due timer.
pub open spec fn half_woke(v2: SpecServer, now: u64, served: Option<ConnId>, p0: Seq<u8>, vt: SpecServer) -> bool {
    match served {
        Some(c) => slot_due(v2, c, now) && timer_quiet(vt, c, now),
        None => starved(p0, v2.route, None),
    }
}

/// A due timer's unit on the draw's first pool, and the look for that pool's next part among the second (`more`): `r.1`.
#[verifier::spinoff_prover]
fn timer_step<'a, U: Units<'a>>(
    u: &mut U,
    at: ConnId,
    now: u64,
    pool: &mut Pool,
    more: &Pool,
    Ghost(run): Ghost<Seq<SpecServer>>,
    Ghost(units): Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, bool, Ghost<ConnId>, Ghost<Seq<SpecServer>>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        crate::order::clean(run, units),
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run, units),
        at_draw(old(u).view().hist, run, units, 0, old(pool)@, more@),
        timer_due(old(u).view(), now),
        old(b).n() == X_TURN(),
    ensures
        final(u).wf(),
        explained(final(u).view(), r.4@, r.5@),
        ran(run, units, r.4@, r.5@, None),
        at_draw(final(u).view().hist, r.4@, r.5@, 1, final(pool)@, more@),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        units_frame(old(u).view(), final(u).view(), Some(r.2@)),
        unit_frame(old(u).view(), final(u).view(), r.0),
        r.0 is Some ==> r.0 == Some(r.2@),
        r.0 is None ==> final(u).view() == old(u).view() && starved(old(pool)@, old(u).view().route, None),
        r.0 is Some ==> timer_ran(old(u).view(), now, r.0, final(u).view()),
        slot_due(old(u).view(), at, now) && r.0 is Some ==> r.0 == Some(at),
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        r.1 ==> pools_clash(old(pool)@, more@),
        drawn_pool(final(pool)@, old(pool)@),
        X_TURN() - final(b).n() <= x_timer(old(u).view().size) + x_clash(),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_timer(),
        // a timer put off is recorded with the pool it was put off for (RFC 9000 §5.1.1)
        r.0 is None ==> units.len() < r.5@.len() && units.len() < r.4@.len() && r.4@[units.len() as int] == old(u).view() && r.5@[units.len() as int]
            == (Unit::Deferred { pool: old(pool)@ }),
        crate::order::kept(run, units, r.4@, r.5@),
{
    let ghost v2 = u.view();
    let ghost p0 = pool@;
    proof {
        u.lemma_wf();
        lemma_half_left(v2.size, 0, 0);
    }
    let (t, Ghost(tc), Ghost(vs)) = u.on_timer(at, now, pool, Tracked(b));
    let ghost v3 = u.view();
    let ghost mut rt = Seq::<SpecServer>::empty();
    let ghost mut ut = Seq::<Unit>::empty();
    proof {
        let (a, z) = lemma_timer_run(v2, run, units, now, p0, pool@, more@, 0, tc, vs);
        rt = a;
        ut = z;
        lemma_kept_grew(v2.backlog, v3.backlog);
        if t is Some {
            lemma_drawn_after(v2.route, v3.route, pool@, p0, 4);
        }
    }
    let clash = match t {
        Some(_) => clash(pool, more, Tracked(b)),
        None => false,
    };
    proof {
        if clash {
            lemma_clash_drawn(pool@, p0, more@);
        }
    }
    (t, clash, Ghost(tc), Ghost(vs), Ghost(rt), Ghost(ut))
}

/// `first_sent` past its drain: from the unit's view `v3` to the view `vd` its transmit starts from.
#[verifier::spinoff_prover]
proof fn lemma_first_drained(v2: SpecServer, now: u64, c: ConnId, v3: SpecServer, vd: SpecServer, v4: SpecServer)
    requires
        units_frame(v2, v3, Some(c)),
        drain_ok(v3, c, vd),
        told_kept(v2, v3),
        told_kept(v3, vd),
        ring_kept(v2.backlog, v3.backlog),
        sent_polled(vd, c, now, v4),
    ensures
        units_frame(v2, vd, Some(c)),
        told_kept(v2, vd),
        ring_kept(v2.backlog, vd.backlog),
        vd.slots.contains_key(c),
        v4.slots.contains_key(c),
        vd.hist == v3.hist,
        vd.last_now == v3.last_now,
        vd.size == v3.size,
        vd.route == v3.route,
        timer_ran(v2, now, Some(c), v3) ==> timer_ran(v2, now, Some(c), vd),
{
    reveal(crate::units_g::transmit::drain_ok);
    lemma_sent_polled(vd, c, now, v4);
    lemma_told_trans(v2, v3, vd);
    lemma_kept_grew(v3.backlog, vd.backlog);
    lemma_kept_trans(v2.backlog, v3.backlog, vd.backlog);
    lemma_frame_drained(v2, v2, v3, vd, c);
    if timer_ran(v2, now, Some(c), v3) {
        lemma_drain_timer_ran(v2, now, c, v3, vd);
    }
}

/// The first half after its timer's unit (`v2` to `u`'s view, with result `r0`): the transmit on the slot served, if any, and what
/// both make of the half.
#[verifier::spinoff_prover]
fn first_sent<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    r0: UnitOut,
    Ghost(v2): Ghost<SpecServer>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    run3: Ghost<Seq<SpecServer>>,
    units3: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>))
    requires
        old(u).wf(),
        timer_due(v2, now),
        v2.last_now == now && old(u).view().last_now == now,
        v2.size <= n_max(),
        explained(v2, run@, units@),
        explained(old(u).view(), run3@, units3@),
        ran(run@, units@, run3@, units3@, None),
        told_kept(v2, old(u).view()),
        old(u).view().hist == v2.hist,
        old(u).view().size <= v2.size + size_step(),
        units_frame(v2, old(u).view(), Some(r0.1@)),
        r0.0 matches Some(c) ==> c == r0.1@ && old(u).view().slots.contains_key(c),
        now < u64::MAX ==> (r0.0 matches Some(c) ==> crate::served_paths::may_send(old(u).view().slots[c].q, now)),
        r0.0 is None ==> old(u).view() == v2,
        ring_kept(v2.backlog, old(u).view().backlog),
        clock_read(v2.hist),
        X_TURN() - old(b).n() <= x_timer(v2.size) + x_clash(),
        now < u64::MAX && r0.0 is Some ==> timer_ran(v2, now, r0.0, old(u).view()),
        crate::order::kept(run@, units@, run3@, units3@),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        draw_kept(old(u).view().hist, run3@, units3@, final(u).view().hist, r.0@, r.1@),
        told_kept(v2, final(u).view()),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == now,
        final(u).view().size <= v2.size + 2 * size_step(),
        cids_fewer(old(u).view().route, final(u).view().route),
        timer_half(v2, final(u).view()),
        half_left(v2, final(u).view()),
        r.2@ == sent_since(v2, final(u).view()),
        ring_kept(v2.backlog, final(u).view().backlog),
        now < u64::MAX && timer_ran(v2, now, r0.0, old(u).view()) ==> (r0.0 matches Some(c) && slot_due(v2, c, now) && timer_quiet(
            final(u).view(),
            c,
            now,
        )),
        r0.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        timer_ran(v2, now, r0.0, old(u).view()) ==> (r0.0 is Some && crate::wake::served_calm(r0.0, final(u).view(), now)),
        X_TURN() - final(b).n() <= half_cost(true, v2.size, r.2@),
        x_half_max() + 2 * x_spare() <= final(b).n(),
        flushed(run@, units@, run@.len() - 1) ==> flushed(r.0@, r.1@, r.0@.len() - 1),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_drain() + m_unit_transmit(grown(old(u).view().hist, final(u).view().hist)),
        grown(old(u).view().hist, final(u).view().hist) <= MAX_POLL_DGRAMS,
        ran(run3@, units3@, r.0@, r.1@, None),
        r0.0 is Some ==> units_frame(v2, final(u).view(), r0.0),
        crate::order::kept(run@, units@, r.0@, r.1@),
{
    hide(x_timer);
    let t = r0.0;
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        lemma_half_left(v2.size, v3.size, out_max());
        lemma_x_mono(v3.size, n_max());
    }
    let (Ghost(run4), Ghost(units4), Ghost(out), Ghost(vd)) = transmit_touched(u, t, now, io, run3, units3, Tracked(b));
    let ghost v4 = u.view();
    proof {
        if let Some(c) = t {
            lemma_first_drained(v2, now, c, v3, vd, v4);
        }
        assert(grown(v3.hist, v4.hist) <= MAX_POLL_DGRAMS) by {
            reveal(sent_quiet);
        }
        u.lemma_wf();
        lemma_first_end(v2, now, r0, vd, v4, out);
        lemma_first_kept((v2, vd, v4), now, t, run@, units@, run3@, units3@, run4, units4);
        lemma_half_left(v2.size, v3.size, out);
        lemma_x_mono(v3.size, v2.size + size_step());
    }
    (Ghost(run4), Ghost(units4), Ghost(out))
}

/// What a turn's timer half (`first_half`) says of the size, the datagrams, the cost and the timers: `halves` only hands it on to
/// `lemma_halves_whole`. `served`: the slot whose timer it served; `asked`: the bytes asked for, before and after.
#[verifier::opaque]
spec fn half_one(a: SpecServer, b: SpecServer, now: u64, served: Option<ConnId>, at: ConnId, p: Seq<u8>, out: nat, left: nat, asked: (nat, nat), capped: bool) -> bool {
    &&& told_kept(a, b)
    &&& b.size <= a.size + 2 * size_step()
    &&& out == sent_since(a, b)
    &&& now < u64::MAX && timer_due(a, now) ==> half_woke(a, now, served, p, b)
    &&& slot_due(a, at, now) && served is Some ==> served == Some(at)
    &&& X_TURN() - left <= half_cost(timer_due(a, now), a.size, out)
    &&& capped ==> asked.1 <= asked.0 + m_timer() + m_drain() + m_unit_transmit(grown(a.hist, b.hist))
    &&& grown(a.hist, b.hist) <= MAX_POLL_DGRAMS
}

/// The same of its work half (`second_half`). `n`: the bytes that came in, those sent, and the datagrams of its transmit; `left`: the budget before and after.
#[verifier::opaque]
spec fn half_two(a: SpecServer, b: SpecServer, now: u64, served: Option<ConnId>, due: bool, n: (nat, nat, nat), left: (nat, nat), asked: (nat, nat), capped: bool) -> bool {
    &&& told_kept(a, b)
    &&& half_hist(a.hist, b.hist, n.0)
    &&& n.0 <= MAX_RECV
    &&& n.1 == sent_since(a, b)
    &&& now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(a, c, now) ==> !slot_due(b, c, now)))
    &&& left.0 - left.1 <= work_cost(a.size, n.0, n.1)
    &&& n.2 <= MAX_POLL_DGRAMS && n.2 <= turn_sends(a.hist, b.hist)
    &&& capped ==> asked.1 <= asked.0 + m_middle(n.0) + m_timer() + m_drain() + m_unit_transmit(n.2)
}

/// The turn's first half: a due timer's unit on the draw's first pool, a look for that pool's next part among the second
/// (`more`), then its transmit. `r.0`: the slot served; `r.1`: the pools have an ID in common; `r.5`: the due timer was put off.
#[verifier::spinoff_prover]
fn first_half<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    at: ConnId,
    now: u64,
    pool: &mut Pool,
    more: &Pool,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, bool, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, bool))
    requires
        crate::order::clean(run@, units@),
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 0, old(pool)@, more@),
        old(u).view().last_now == now,
        old(b).n() == X_TURN(),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.2@, r.3@),
        ran(run@, units@, r.2@, r.3@, None),
        at_draw(final(u).view().hist, r.2@, r.3@, 1, final(pool)@, more@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == now,
        timer_half(old(u).view(), final(u).view()),
        half_left(old(u).view(), final(u).view()),
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        cids_after(old(u).view().route, final(u).view().route, old(pool)@),
        // the first pool's ranges are redrawn at most
        drawn_pool(final(pool)@, old(pool)@),
        r.5 == (timer_due(old(u).view(), now) && r.0 is None),
        r.5 ==> starved(old(pool)@, old(u).view().route, None),
        !timer_due(old(u).view(), now) ==> final(u).view() == old(u).view() && final(pool)@ == old(pool)@ && crate::draws::as_drawn(
            final(u).view().hist, final(pool)@),
        r.0 is Some || r.1 ==> timer_due(old(u).view(), now),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        r.0 matches Some(c) ==> timers_run(final(u).view(), c, now),
        r.1 ==> pools_clash(old(pool)@, more@),
        x_half_max() + 2 * x_spare() <= final(b).n(),
        flushed(run@, units@, run@.len() - 1) ==> flushed(r.2@, r.3@, r.2@.len() - 1),
        half_one(old(u).view(), final(u).view(), now, r.0, at, old(pool)@, r.4@, final(b).n(), (old(b).asked(), final(b).asked()), U::capped()),
        !timer_due(old(u).view(), now) ==> r.2@ == run@ && r.3@ == units@,
        // the timer's part put off left its record; one served is quiet, and every other slot as it was
        r.5 ==> units@.len() < r.3@.len() && units@.len() < r.2@.len() && r.2@[units@.len() as int] == old(u).view() && r.3@[units@.len() as int]
            == (Unit::Deferred { pool: old(pool)@ }),
        r.0 matches Some(d) ==> (now < u64::MAX ==> timer_quiet(final(u).view(), d, now)),
        crate::wake::served_calm(r.0, final(u).view(), now),
        r.0 is Some ==> units_frame(old(u).view(), final(u).view(), r.0),
        crate::order::kept(run@, units@, r.2@, r.3@),
{
    reveal(half_one);
    let ghost v2 = u.view();
    let ghost p0 = pool@;
    proof {
        u.lemma_wf();
        lemma_half_left(v2.size, 0, 0);
        assert(v2.hist.subrange(v2.hist.len() as int, v2.hist.len() as int) =~= Seq::<Ev>::empty());
        assert(v2.hist.take(v2.hist.len() as int) =~= v2.hist);
    }
    let due = match u.deadline() {
        Some(t) => t <= now,
        None => false,
    };
    if !due {
        proof {
            reveal(at_draw);
            let q = choose|q: int| #[trigger] crate::draws::draw_by(v2.hist, run@, units@, q, 0, p0, more@);
            assert(crate::theorem::half_at(v2.hist, q, true, p0));
            reveal(crate::draws::as_drawn);
            lemma_first_idle(v2, now, run@, units@);
            lemma_draw_seen(v2.hist, run@, units@, 0, p0, more@);
            lemma_drawn_refl(p0);
            lemma_quiet_same(v2.hist);
            lemma_none_drew_refl(run@, units@);
            lemma_kept_draw(v2.hist, run@, units@, v2.hist, run@, units@);
            lemma_draw_on(v2.hist, run@, units@, v2.hist, run@, units@, 0, 1, p0, p0, more@);
        }
        proof {
            reveal(crate::wake::served_calm);
        }
        return (None, false, run, units, Ghost(0), false);
    }
    assert(timer_due(v2, now));
    proof {
        lemma_draw_seen(v2.hist, run@, units@, 0, p0, more@);
    }
    let (t, clash, Ghost(tc), Ghost(vs), Ghost(rt), Ghost(ut)) = timer_step(u, at, now, pool, more, run, units, Tracked(b));
    let ghost h3 = u.view().hist;
    proof {
        u.lemma_wf();
        if let Some(c) = t {
            if now < u64::MAX {
                crate::served_paths::lemma_run_may_send(u.view(), c, now);
            }
        }
    }
    let (Ghost(run4), Ghost(units4), Ghost(out)) = first_sent(
        u,
        now,
        (t, Ghost(tc), Ghost(vs)),
        Ghost(v2),
        io,
        run,
        units,
        Ghost(rt),
        Ghost(ut),
        Tracked(b),
    );
    proof {
        lemma_draw_on(h3, rt, ut, u.view().hist, run4, units4, 1, 1, pool@, pool@, more@);
        if t is None {
            crate::marks::lemma_ran_prefix(rt, ut, run4, units4, None);
            assert(run4[units@.len() as int] == run4.take(rt.len() as int)[units@.len() as int]);
            assert(units4[units@.len() as int] == units4.take(ut.len() as int)[units@.len() as int]);
        }
    }
    proof {
        reveal(crate::wake::served_calm);
    }
    (t, clash, Ghost(run4), Ghost(units4), Ghost(out), t.is_none())
}

/// The first half of a turn with no timer due: nothing.
proof fn lemma_first_idle(v: SpecServer, now: u64, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        !timer_due(v, now),
        v.last_now == now,
        explained(v, run, units),
        slots_sound(v),
    ensures
        timer_half(v, v),
        told_kept(v, v),
        half_left(v, v),
        ran(run, units, run, units, None),
        ring_kept(v.backlog, v.backlog),
{
    assert(units_frame(v, v, None));
    assert(v.hist.take(v.hist.len() as int) =~= v.hist);
    reveal(timer_half);
    lemma_told_refl(v);
    lemma_half_left_on(v, v, v, None, now);
    lemma_ran_refl(v, run, units);
    lemma_grew_same(v.backlog);
    lemma_kept_grew(v.backlog, v.backlog);
}

/// What the first half's two steps keep, its unit on slot `t` (`v.0` to `v.1`) and `t`'s transmit (to `v.2`).
proof fn lemma_first_kept(
    v: (SpecServer, SpecServer, SpecServer),
    now: u64,
    t: Option<ConnId>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
)
    requires
        explained(v.0, run, units),
        explained(v.2, run4, units4),
        ran(run, units, run3, units3, None) && ran(run3, units3, run4, units4, None),
        told_kept(v.0, v.1) && told_kept(v.1, v.2),
        slots_sound(v.2),
        ring_kept(v.0.backlog, v.1.backlog) && ring_grew(v.1.backlog, v.2.backlog),
        match t {
            Some(c) => units_frame(v.0, v.1, t) && v.1.slots.contains_key(c) && sent_polled(v.1, c, now, v.2) && units4.len() > 1
                && swept_at(run4, units4, units4.len() - 2, c),
            None => v.1 == v.0 && v.2 == v.1,
        },
    ensures
        told_kept(v.0, v.2),
        half_left(v.0, v.2),
        ran(run, units, run4, units4, None),
        ring_kept(v.0.backlog, v.2.backlog),
        flushed(run, units, run.len() - 1) ==> flushed(run4, units4, run4.len() - 1),
{
    if let Some(c) = t {
        lemma_sent_polled(v.1, c, now, v.2);
    }
    assert(none_new(v.1, v.2));
    lemma_told_trans(v.0, v.1, v.2);
    lemma_half_left_on(v.0, v.1, v.2, t, now);
    lemma_ran_trans(run, units, run3, units3, run4, units4, None, None);
    if flushed(run, units, run.len() - 1) {
        match t {
            Some(_) => lemma_others_frame(v.0, t, v.1),
            None => lemma_others_same(v.0, v.1),
        }
        lemma_others_sent(v.0, v.1, v.1, v.2, t, now);
        lemma_flushed_on(v.0, run, units, v.2, run4, units4, t, None);
    }
    lemma_kept_grew(v.1.backlog, v.2.backlog);
    lemma_kept_trans(v.0.backlog, v.1.backlog, v.2.backlog);
}

/// The first half's history and timer, from its unit's (`v2` to `v3`) and its transmit's.
#[verifier::spinoff_prover]
proof fn lemma_first_end(v2: SpecServer, now: u64, r: UnitOut, v3: SpecServer, v4: SpecServer, out: nat)
    requires
        timer_due(v2, now),
        v2.last_now == now,
        v3.hist == v2.hist,
        v3.last_now == now,
        v4.last_now == now,
        units_frame(v2, v3, Some(r.1@)),
        r.0 is Some ==> r.0 == Some(r.1@),
        r.0 is None ==> v3 == v2,
        v4.hist.len() >= v3.hist.len(),
        v4.hist.take(v3.hist.len() as int) == v3.hist,
        all_sent(v4.hist, v3.hist.len() as int, v4.hist.len() as int),
        sent_quiet(v3, r.0, now, v4),
        out == sent_bytes(v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int)),
        match r.0 {
            Some(c) => sent_polled(v3, c, now, v4) && sent_later(v3, c, now, v4),
            None => v4 == v3,
        },
    ensures
        v4.size <= v3.size + size_step(),
        cids_fewer(v3.route, v4.route),
        timer_half(v2, v4),
        out == sent_since(v2, v4),
        out <= out_max(),
        now < u64::MAX && timer_ran(v2, now, r.0, v3) ==> (r.0 matches Some(c) && slot_due(v2, c, now) && timer_quiet(v4, c, now)),
        timer_ran(v2, now, r.0, v3) ==> (r.0 is Some && crate::wake::served_calm(r.0, v4, now)),
        r.0 is Some ==> units_frame(v2, v4, r.0),
{
    reveal(timer_half);
    reveal(sent_quiet);
    match r.0 {
        Some(c) => {
            let m = lemma_sent_polled(v3, c, now, v4);
            crate::marks::lemma_sent_redraw(v3, c, now, m, v4);
            reveal(crate::wake::served_calm);
            lemma_sent_ok_max(v3, c, now, m);
            lemma_frame_join(v2, v3, v4, Some(c));
        },
        None => {
            assert(units_frame(v2, v4, None));
            assert(v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int) =~= Seq::<Ev>::empty());
        },
    }
}

/// What `serve_again` notes of a redraw it left due on slot `touched` of `v`: with no timer due at the turn's start, a `Unit::Deferred`
/// of the pool as drawn; with a timer served, the slot was not one the turn found.
#[verifier::opaque]
spec fn skip_noted(v: SpecServer, now: u64, touched: Option<ConnId>, served: Option<ConnId>, vt: SpecServer, due: bool, p: Seq<u8>,
    run: Seq<SpecServer>, units: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>) -> bool {
    touched is Some && slot_due(v, touched->Some_0, now) ==> {
        &&& !due ==> run2 == run.push(v) && units2 == units.push(Unit::Deferred { pool: p })
        &&& served is Some ==> !vt.slots.contains_key(touched->Some_0)
    }
}

/// The work's connection's timer served, when it is due: the one the first half served, due again, or the redraw of connection
/// IDs that the work's unit armed. On the part of the timer's pool not used; if no timer served this slot and that part does not
/// hold four new IDs, the timer stays due. `r.0`: it was served.
#[verifier::spinoff_prover]
fn serve_again<'a, U: Units<'a>>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    Ghost(q0): Ghost<Seq<u8>>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(due): Ghost<bool>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (bool, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>))
    requires
        crate::order::clean(run@, units@),
        old(u).wf(),
        old(u).view().last_now == now,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 3, pool@, q0),
        old(b).n() >= x_spare() + x_timer(old(u).view().size),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        served is Some && touched == served ==> cids_after(vt.route, old(u).view().route, q0),
    ensures
        // a redraw left due leaves its record where no timer was due at the turn's start; after a timer served, a slot of then has none left
        !r.0 ==> skip_noted(old(u).view(), now, touched, served, vt, due, pool@, run@, units@, r.1@, r.2@),
        final(u).wf(),
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, None),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().hist == old(u).view().hist,
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        touched matches Some(c) ==> final(u).view().slots.contains_key(c),
        r.0 ==> (touched matches Some(c) && slot_due(old(u).view(), c, now)) && units_frame(old(u).view(), final(u).view(), touched),
        !r.0 ==> final(u).view() == old(u).view() && (served is Some && touched == served
            ==> !slot_due(old(u).view(), served->Some_0, now)),
        // a due timer is never left, whatever the draw
        !r.0 ==> (touched matches Some(c) ==> !slot_due(old(u).view(), c, now)),
        r.0 && now < u64::MAX ==> ready(final(u).view().slots[touched->Some_0].q, now),
        r.0 ==> crate::wake::served_calm(touched, final(u).view(), now),
        r.0 ==> final(u).view().size <= old(u).view().size + size_step(),
        old(b).n() - final(b).n() <= x_spare() + if r.0 { x_timer(old(u).view().size) } else { 0 },
        U::capped() ==> final(b).asked() <= old(b).asked() + m_timer(),
        again_said(old(u).view(), final(u).view(), now, touched, served, vt, due, pool@, run@, units@, r.0, r.1@, r.2@),
        crate::order::clean(r.1@, r.2@),
{
    assert(crate::wake::timers_armed(u.view())) by {
        u.lemma_wf();
    }
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        lemma_told_refl(v3);
        lemma_ran_refl(v3, run@, units@);
        lemma_grew_same(v3.backlog);
        lemma_kept_grew(v3.backlog, v3.backlog);
    }
    if let Some(c) = touched {
        if u.due(c, now) {
            let mut part = again(pool);
            {
                let (_, Ghost(tc), Ghost(vs)) = u.on_timer_of(c, now, &part, Tracked(b));
                let ghost v4 = u.view();
                let ghost mut rt = Seq::<SpecServer>::empty();
                let ghost mut ut = Seq::<Unit>::empty();
                proof {
                    let (a, z) = lemma_timer_run(v3, run@, units@, now, pool@, pool@, q0, 2, tc, vs);
                    rt = a;
                    ut = z;
                    lemma_kept_grew(v3.backlog, v4.backlog);
                }
                // its randomness is done with (tr-43)
                part.wipe();
                assert(part@ == zeroed(RAND_POOL as nat));
                proof {
                    reveal(again_said);
                }
                return (true, Ghost(rt), Ghost(ut));
            }
            part.wipe();
            assert(part@ == zeroed(RAND_POOL as nat));
        }
    }
    // the redraw left due is recorded where the pool as it was drawn says why
    let ghost mut rk = run@;
    let ghost mut uk = units@;
    proof {
        if let Some(c) = touched {
            if slot_due(v3, c, now) {
                if !due {
                    lemma_stale_bad(pool@, v3.route);
                    crate::draws::lemma_as_drawn_one(v3.hist, run@, units@, pool@, q0);
                }
                let (rs, us) = lemma_left_due(v3, run@, units@, pool@, q0);
                rk = rs;
                uk = us;
            }
        }
    }
    proof {
        reveal(skip_noted);
        reveal(again_said);
    }
    (false, Ghost(rk), Ghost(uk))
}

/// What `serve_again` says of the redraw of slot `touched` of `v3` (result `again`, to view `vm` with run `runm`).
#[verifier::opaque]
spec fn again_said(v3: SpecServer, vm: SpecServer, now: u64, touched: Option<ConnId>, served: Option<ConnId>, vt: SpecServer, due: bool,
    p: Seq<u8>, run: Seq<SpecServer>, units: Seq<Unit>, again: bool, runm: Seq<SpecServer>, unitsm: Seq<Unit>) -> bool {
    &&& p.len() == RAND_POOL
    &&& crate::wake::timers_armed(v3)
    &&& !again ==> vm == v3 && skip_noted(v3, now, touched, served, vt, due, p, run, units, runm, unitsm) && (touched is Some ==> slot_due(
        v3, touched->Some_0, now) ==> !part_fresh(again_of(p), v3.route))
    &&& again && now < u64::MAX ==> touched is Some && ready(vm.slots[touched->Some_0].q, now)
    &&& again ==> touched is Some && crate::wake::served_calm(touched, vm, now)
}

/// A redraw left due: where the turn's pool, as drawn, holds a bad candidate, a `Unit::Deferred` records it (nothing moves).
proof fn lemma_left_due(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        explained(v, run, units),
        at_draw(v.hist, run, units, 2, p, m),
        v.slots.dom().len() <= MAX_CONNS,
    ensures
        explained(v, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        crate::order::kept(run, units, r.0, r.1),
        at_draw(v.hist, r.0, r.1, 2, p, m),
        crate::draws::as_drawn(v.hist, p) && crate::theorem::spare_bad(p, v.route) ==> r.0 == run.push(v) && r.1 == units.push(
            Unit::Deferred { pool: p }),
{
    lemma_ran_refl(v, run, units);
    reveal(at_draw);
    let q = choose|q: int| #[trigger] crate::draws::draw_by(v.hist, run, units, q, 2, p, m);
    let p0 = choose|p0: Seq<u8>| crate::theorem::half_at(v.hist, q, true, p0) && #[trigger] crate::theorem::drawn_pool(p, p0);
    if crate::draws::as_drawn(v.hist, p) {
        reveal(crate::draws::as_drawn);
        crate::draws::lemma_as_drawn_one(v.hist, run, units, p, m);
        let q2 = choose|q2: int| #[trigger] crate::theorem::half_at(v.hist, q2, true, p) && crate::draws::taken(run, units, 3 * q2 + 2);
        assert(q == q2) by {
            if q < q2 {
                assert(v.hist[q2] is Rand);
            }
            if q2 < q {
                assert(v.hist[q] is Rand);
            }
        }
        assert(p0 == p);
    }
    if crate::theorem::spare_bad(p0, v.route) {
        assert(pool_drawn(v.hist, p0));
        assert(admitted_ok(v, v));
        lemma_quiet_same(v.hist);
        lemma_explained_len(v, run, units);
        lemma_unit_preserves_deferred(v, run, units, p0, v);
        let w = Unit::Deferred { pool: p0 };
        let (r, u) = (run.push(v), units.push(w));
        lemma_kept_view(v, run, units, w, v);
        lemma_ran_push(v, run, units, w, v, None);
        lemma_taken_rest(run, units, w, v);
        lemma_kept_draw(v.hist, run, units, v.hist, r, u);
        lemma_draw_on(v.hist, run, units, v.hist, r, u, 2, 2, p, p, m);
        (r, u)
    } else {
        (run, units)
    }
}

/// A pool whose second part is not fresh has a bad candidate there.
proof fn lemma_stale_bad(p: Seq<u8>, t: SpecTable)
    requires
        p.len() == RAND_POOL,
    ensures
        !part_fresh(again_of(p), t) ==> crate::theorem::spare_bad(p, t),
{
    let z = again_of(p);
    assert forall|j: int| 0 <= j < 4 implies #[trigger] cand(z, j) == cand(p, j + 4) by {
        assert(range_off(j + 4) == RAND_LEN + 24 * j && range_off(j) == 24 * j);
        assert(cand(z, j) =~= cand(p, j + 4));
    }
    if !crate::theorem::spare_bad(p, t) {
        assert forall|j: int| 0 <= j < 4 implies find_key(t.cids, #[trigger] cand(z, j)) is None by {
            assert(!crate::theorem::bad_cand(p, t, None, j + 4));
        }
        assert forall|i: int, j: int| 0 <= i < j < 4 implies #[trigger] cand(z, i) != #[trigger] cand(z, j) by {
            assert(!crate::theorem::bad_cand(p, t, None, j + 4));
            assert(cand(z, i) == cand(p, i + 4) && cand(z, j) == cand(p, j + 4));
        }
    }
}

/// A fresh part's four draws are new to the table, as `unit_turn` says it of the timer's.
proof fn lemma_part_timer(p: Seq<u8>, t: SpecTable)
    requires
        p.len() == RAND_POOL,
        part_fresh(p, t),
    ensures
        crate::theorem::timer_fresh(t, rand_of(p).conn),
{
    let conn = rand_of(p).conn;
    assert forall|j: int| 0 <= j < 4 implies find_key(t.cids, #[trigger] conn.subrange(24 * j, 24 * j + 8)) is None by {
        assert(range_off(j) == 24 * j);
        assert(cand(p, j) =~= conn.subrange(24 * j, 24 * j + 8));
    }
}

/// What a unit that drew `p2` from pool `p` added to the table are candidates of `p`.
proof fn lemma_drawn_after(t0: SpecTable, t1: SpecTable, p2: Seq<u8>, p: Seq<u8>, m: int)
    requires
        cids_drawn(t0, t1, p2, m),
        m <= N_RANGES,
        drawn_pool(p2, p),
    ensures
        cids_after(t0, t1, p),
{
    assert forall|k: Seq<u8>| #[trigger] find_key(t1.cids, k) is Some implies find_key(t0.cids, k) is Some || exists|j: int|
        0 <= j < n_cands() && #[trigger] cand(p, j) == k by {
        if find_key(t0.cids, k) is None {
            let j = choose|j: int| 0 <= j < m && #[trigger] cand(p2, j) == k;
            assert(spared(p, j, cand(p2, j)));
        }
    }
}

/// A clash with the pool as drawn is one with the pool as it came.
proof fn lemma_clash_drawn(p2: Seq<u8>, p: Seq<u8>, q: Seq<u8>)
    requires
        clashes(p2, q),
        drawn_pool(p2, p),
    ensures
        pools_clash(p, q),
{
    let (j, c) = choose|j: int, c: int| 4 <= j < 8 && 0 <= c < n_cands() && #[trigger] cand(p2, j) == #[trigger] cand(q, c);
    assert(spared(p, j, cand(p2, j)));
    let a = choose|a: int| (a == j || N_RANGES <= a < n_cands()) && #[trigger] cand(p, a) == cand(p2, j);
    assert(cand(p, a) == cand(q, c));
}

/// What the work's last two steps keep, over both.
proof fn lemma_steps_kept(
    v3: SpecServer,
    vm: SpecServer,
    v4: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    runm: Seq<SpecServer>,
    unitsm: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
)
    requires
        told_kept(v3, vm) && told_kept(vm, v4),
        ran(run, units, runm, unitsm, None) && ran(runm, unitsm, run4, units4, None),
        ring_kept(v3.backlog, vm.backlog) && ring_grew(vm.backlog, v4.backlog),
        none_new(v3, vm) && none_new(vm, v4),
    ensures
        told_kept(v3, v4),
        left_kept(v3, v4),
        none_new(v3, v4),
        ran(run, units, run4, units4, None),
        ring_kept(v3.backlog, v4.backlog),
{
    lemma_told_trans(v3, vm, v4);
    assert(left_kept(v3, v4)) by {
        reveal(told_kept);
    }
    lemma_ran_trans(run, units, runm, unitsm, run4, units4, None, None);
    lemma_kept_grew(vm.backlog, v4.backlog);
    lemma_kept_trans(v3.backlog, vm.backlog, v4.backlog);
}

proof fn lemma_kept_empty(a: Seq<ConnId>, b: Seq<ConnId>)
    requires
        ring_kept(a, b),
    ensures
        b.len() == 0 ==> a.len() == 0,
{
    reveal(ring_kept);
}

proof fn lemma_work_src(an: bool, t: Turn, zn: bool)
    requires
        work_fair(an, t, zn),
    ensures
        !(t.src is Timer),
{
    reveal(work_fair);
}

/// What the work's unit leaves of its budget covers the timer served again, if none ran ahead (`ahead`), and the transmit.
/// `n0`, `np`, `n3`: the size before the unit ahead, before the work's unit and after it; `b0`, `b1`, `b3`: the budget at each.
proof fn lemma_work_room(n0: nat, np: nat, n3: nat, b0: nat, b1: nat, b3: nat, din: nat, ahead: bool)
    requires
        n0 <= n_max() && np <= n_max() && n3 <= n_max(),
        din <= MAX_RECV,
        b0 >= x_half_max() + 2 * x_spare(),
        b0 - b1 <= 2 * x_spare() + if ahead { x_timer(n0) } else { 0 },
        b1 - b3 <= x_datagram(din, np),
    ensures
        b3 >= (if ahead { 0 } else { x_spare() + x_timer(n3) }) + x_drain() + x_transmit(out_max(), n_max()),
{
    lemma_x_mono(n0, n_max());
    lemma_x_mono(np, n_max());
    lemma_x_mono(n3, n_max());
    let c = c_turn_byte();
    assert(c * (din + 1) <= c * (MAX_RECV as nat + 1)) by (nonlinear_arith)
        requires
            din <= MAX_RECV,
    ;
}

/// The same of a datagram that the table gives to Version Negotiation and one of the token's owners may take: the look, and
/// the unit's `m_answered`.
proof fn lemma_answered_asked(old: SpecServer, d: Seq<u8>, from: Addr)
    ensures
        quic::api_spec::mem_ask::m_vn() + crate::units::m_answered(old, d, from) <= m_middle(d.len()),
{
    crate::units::lemma_m_answered(old, d, from);
    quictls::api_spec::mem_ask::lemma_m_values();
    lemma_unit_asks(d.len());
    crate::mem_ask::lemma_m_told_room(d.len());
    reveal(crate::mem_ask::m_told_all);
    reveal(crate::mem_ask::m_silent_sweep);
}

/// The look at a Version Negotiation datagram's route, and its unit, are within what the work's unit may ask.
proof fn lemma_looked_asked(din: nat)
    ensures
        2 * quic::api_spec::mem_ask::m_vn() <= m_middle(din),
        m_middle(0) <= m_middle(din),
{
    quictls::api_spec::mem_ask::lemma_m_values();
    lemma_unit_asks(din);
}

/// A backlog step serves the head of the ring it found.
proof fn lemma_fore_head(an: bool, t: Turn, zn: bool)
    requires
        work_fair(an, t, zn),
    ensures
        t.pumped matches Some(c) ==> t.fore.len() > 0 && c == t.fore[0],
{
    reveal(work_fair);
}

/// The ring after a unit ahead of the work, if one ran: it goes on from what it was.
proof fn lemma_ahead_ring(a: Seq<ConnId>, b: Seq<ConnId>)
    requires
        ring_grew(a, b) || b == a,
    ensures
        ring_kept(a, b),
{
    lemma_grew_same(a);
    lemma_kept_grew(a, if ring_grew(a, b) { b } else { a });
}

/// The served timer is quiet at the turn's end: left alone by the work, or past the clock after it, or served again; and the
/// transmit keeps it so.
#[verifier::spinoff_prover]
proof fn lemma_work_quiet(
    vt: SpecServer,
    v3: SpecServer,
    vm: SpecServer,
    v4: SpecServer,
    now: u64,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    again: bool,
)
    requires
        timer_kept(vt, now, touched, v3),
        again ==> (touched matches Some(c) && slot_due(v3, c, now)) && units_frame(v3, vm, touched),
        !again ==> drained_of(v3, touched, vm) && (served is Some && touched == served ==> !slot_due(v3, served->Some_0, now)),
        again && now < u64::MAX ==> ready(vm.slots[touched->Some_0].q, now),
        match touched {
            Some(c) => sent_polled(vm, c, now, v4) && sent_later(vm, c, now, v4),
            None => v4 == vm,
        },
        sent_quiet(vm, touched, now, v4),
    ensures
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(vt, c, now) ==> !slot_due(v4, c, now))),
{
    reveal(timer_kept);
    reveal(sent_quiet);
    // the drain arms no timer (`ready_kept`)
    reveal(drained_of);
    reveal(crate::units_g::transmit::drain_ok);
    reveal(crate::units_g::transmit::ready_kept);
    if !again && touched is Some && touched == served && now < u64::MAX && timer_quiet(vt, served->Some_0, now) {
        let c = served->Some_0;
        assert(!slot_due(v3, c, now));
        assert(timer_quiet(v3, c, now));
        assert(ready(vm.slots[c].q, now));
    }
    if let Some(c) = touched {
        lemma_sent_polled(vm, c, now, v4);
    }
    if now < u64::MAX {
        if let Some(c) = served {
            if timer_quiet(vt, c, now) && touched is Some && touched != served {
                assert(!slot_due(v3, c, now));
                assert(v4.timers.contains_key(c) <==> vm.timers.contains_key(c));
            }
        }
    }
}

/// What `work_rest`'s transmit leaves of every slot and timer, and how many datagrams it sent (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_rest_quiet(
    vt: SpecServer,
    v3: SpecServer,
    vm: SpecServer,
    v4: SpecServer,
    now: u64,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    again: bool,
)
    requires
        timer_kept(vt, now, touched, v3),
        again ==> (touched matches Some(c) && slot_due(v3, c, now)) && units_frame(v3, vm, touched) && vm.hist == v3.hist,
        !again ==> drained_of(v3, touched, vm) && (served is Some && touched == served ==> !slot_due(v3, served->Some_0, now)),
        again && now < u64::MAX ==> ready(vm.slots[touched->Some_0].q, now),
        match touched {
            Some(c) => sent_polled(vm, c, now, v4) && sent_later(vm, c, now, v4),
            None => v4 == vm,
        },
        sent_quiet(vm, touched, now, v4),
    ensures
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(vt, c, now) ==> !slot_due(v4, c, now))),
        others_kept(v3, touched, v4),
        grown(v3.hist, v4.hist) <= MAX_POLL_DGRAMS,
{
    lemma_work_quiet(vt, v3, vm, v4, now, touched, served, again);
    assert(units_frame(v3, vm, touched) && vm.hist == v3.hist) by {
        reveal(drained_of);
        reveal(crate::units_g::transmit::drain_ok);
    }
    if touched is None {
        assert(vm == v3) by {
            reveal(drained_of);
        }
    }
    reveal(timer_kept);
    reveal(sent_quiet);
    if let Some(c) = touched {
        lemma_sent_polled(vm, c, now, v4);
    }
    lemma_others_frame(v3, touched, v3);
    lemma_others_sent(v3, v3, vm, v4, touched, now);
}

/// What `half_two` says of the second half's rest: from the view its unit ran from, `a`, to its end `b`, `n` the bytes that unit
/// took in and the datagrams sent, `left` and `asked` the budget over the rest; `ahead`: a timer's unit ran ahead of the work, so
/// none runs after it.
#[verifier::opaque]
spec fn rest_two(a: SpecServer, b: SpecServer, now: u64, served: Option<ConnId>, due: bool, n: (nat, nat), left: (nat, nat), asked: (nat, nat), capped: bool, ahead: bool) -> bool {
    &&& half_hist(a.hist, b.hist, n.0)
    &&& now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(a, c, now) ==> !slot_due(b, c, now)))
    &&& left.0 - left.1 <= (if ahead { 0 } else { x_spare() + x_timer(a.size + size_step()) }) + x_drain() + x_transmit(
        sent_since(a, b),
        a.size + if ahead { size_step() } else { 2 * size_step() },
    )
    &&& n.1 <= MAX_POLL_DGRAMS && n.1 <= turn_sends(a.hist, b.hist)
    &&& capped ==> asked.1 <= asked.0 + (if ahead { 0 } else { m_timer() }) + m_drain() + m_unit_transmit(n.1)
}

/// `rest_two` from what the timer's second turn (`again`) and the transmit cost: `sizes` before each, `n` the bytes taken in, those the
/// transmit sent, and its datagrams.
proof fn lemma_rest_two(a: SpecServer, b: SpecServer, now: u64, served: Option<ConnId>, due: bool, again: bool, sizes: (nat, nat), n: (nat, nat, nat), left: (nat, nat), asked: (nat, nat), capped: bool, ahead: bool)
    requires
        ahead ==> !again,
        sizes.0 <= a.size + size_step(),
        sizes.1 <= sizes.0 + if again { size_step() } else { 0 },
        n.1 <= sent_since(a, b),
        left.0 - left.1 <= (if ahead { 0 } else { x_spare() + (if again { x_timer(sizes.0) } else { 0 }) }) + x_drain() + x_transmit(n.1, sizes.1),
        half_hist(a.hist, b.hist, n.0),
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(a, c, now) ==> !slot_due(b, c, now))),
        n.2 <= MAX_POLL_DGRAMS && n.2 <= turn_sends(a.hist, b.hist),
        capped ==> asked.1 <= asked.0 + (if ahead { 0 } else { m_timer() }) + m_drain() + m_unit_transmit(n.2),
    ensures
        rest_two(a, b, now, served, due, (n.0, n.2), left, asked, capped, ahead),
{
    let s = size_step();
    let last = a.size + if ahead { s } else { 2 * s };
    lemma_x_mono(sizes.0, a.size + s);
    lemma_x_mono(sizes.1, last);
    lemma_bytes_mono(n.1, sent_since(a, b), last);
    reveal(rest_two);
}

/// The end of `work_rest`, of its views alone: `v3` before the timer's second turn (`again`), `vm` after it, `v4` after the transmit.
#[verifier::spinoff_prover]
proof fn lemma_rest_end(
    vt: SpecServer,
    v3: SpecServer,
    vm: SpecServer,
    v4: SpecServer,
    now: u64,
    q0: Seq<u8>,
    tn: Turn,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    due: bool,
    again: bool,
    din: nat,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    runm: Seq<SpecServer>,
    unitsm: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
)
    requires
        slots_sound(vm),
        touched matches Some(c) ==> vm.slots.contains_key(c) ==> !quic::conn::v_has_records(vm.slots[c].q.v_conn_spec()),
        touched matches Some(c) ==> v3.slots.contains_key(c),
        unit_tied(vt, now, q0, tn, touched, v3),
        unit_hist(vt.hist, v3.hist, din),
        timer_kept(vt, now, touched, v3),
        told_kept(v3, vm) && told_kept(vm, v4),
        ran(run, units, runm, unitsm, None) && ran(runm, unitsm, run4, units4, None),
        ring_kept(v3.backlog, vm.backlog) && ring_grew(vm.backlog, v4.backlog),
        vm.hist == v3.hist,
        again ==> (touched matches Some(c) && slot_due(v3, c, now)) && units_frame(v3, vm, touched),
        !again ==> drained_of(v3, touched, vm) && (served is Some && touched == served ==> !slot_due(v3, served->Some_0, now)),
        again && now < u64::MAX ==> ready(vm.slots[touched->Some_0].q, now),
        v4.hist.len() >= vm.hist.len(),
        v4.hist.take(vm.hist.len() as int) == vm.hist,
        all_sent(v4.hist, vm.hist.len() as int, v4.hist.len() as int),
        match touched {
            Some(c) => sent_polled(vm, c, now, v4) && sent_later(vm, c, now, v4),
            None => v4 == vm,
        },
        sent_quiet(vm, touched, now, v4),
        slots_sound(v4),
    ensures
        told_kept(v3, v4),
        ran(run, units, run4, units4, None),
        ring_kept(v3.backlog, v4.backlog),
        none_new(v3, v4),
        work_at(vt, v4, now, q0, tn, due),
        half_hist(vt.hist, v4.hist, din),
        v3.hist.len() >= vt.hist.len(),
        sent_bytes(v4.hist.subrange(vt.hist.len() as int, v4.hist.len() as int)) >= sent_bytes(
            v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int),
        ),
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(vt, c, now) ==> !slot_due(v4, c, now))),
        others_kept(v3, touched, v4),
        grown(v3.hist, v4.hist) <= MAX_POLL_DGRAMS,
        grown(v3.hist, v4.hist) <= turn_sends(vt.hist, v4.hist),
{
    assert(units_frame(v3, vm, touched)) by {
        reveal(drained_of);
        reveal(crate::units_g::transmit::drain_ok);
    }
    if let Some(c) = touched {
        lemma_sent_polled(vm, c, now, v4);
    } else {
        assert(vm == v3) by {
            reveal(drained_of);
        }
    }
    assert(none_new(vm, v4) && none_new(v3, v4));
    lemma_steps_kept(v3, vm, v4, run, units, runm, unitsm, run4, units4);
    assert(left_kept(v3, v4)) by {
        reveal(told_kept);
    }
    if !again {
        reveal(drained_of);
    }
    assert(left_kept(v3, vm) && left_kept(vm, v4)) by {
        reveal(told_kept);
    }
    lemma_work_tied(vt, v3, vm, v4, now, q0, tn, touched, due, again);
    lemma_half_hist(vt.hist, v3.hist, v4.hist, din);
    lemma_rest_quiet(vt, v3, vm, v4, now, touched, served, again);
    lemma_sends_among(vt.hist, v3.hist, v4.hist);
}

/// `work_rest` past its transmit: what was served again, drained and sent.
#[verifier::spinoff_prover]
proof fn lemma_work_end(
    vt: SpecServer,
    v3: SpecServer,
    vm: SpecServer,
    vd: SpecServer,
    v4: SpecServer,
    now: u64,
    q0: Seq<u8>,
    tn: Turn,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    due: bool,
    again: bool,
    din: nat,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    runm: Seq<SpecServer>,
    unitsm: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    // `lemma_rest_two`'s own (rlimit: one call of `work_rest`'s, not two).
    sizes: (nat, nat),
    out: nat,
    left: (nat, nat),
    asked: (nat, nat),
    capped: bool,
    ahead: bool,
)
    requires
        ahead ==> !again,
        drained_clean(touched, vd),
        sizes.0 <= vt.size + size_step(),
        sizes.1 <= sizes.0 + if again { size_step() } else { 0 },
        out == sent_bytes(v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int)),
        left.0 - left.1 <= (if ahead { 0 } else { x_spare() + (if again { x_timer(sizes.0) } else { 0 }) }) + x_drain() + x_transmit(out, sizes.1),
        capped ==> asked.1 <= asked.0 + (if ahead { 0 } else { m_timer() }) + m_drain() + m_unit_transmit(grown(v3.hist, v4.hist)),
        touched matches Some(c) ==> v3.slots.contains_key(c),
        unit_tied(vt, now, q0, tn, touched, v3),
        unit_hist(vt.hist, v3.hist, din),
        timer_kept(vt, now, touched, v3),
        told_kept(v3, vm),
        ran(run, units, runm, unitsm, None) && ran(runm, unitsm, run4, units4, None),
        ring_kept(v3.backlog, vm.backlog),
        none_new(v3, vm),
        vm.hist == v3.hist,
        again ==> (touched matches Some(c) && slot_due(v3, c, now)) && units_frame(v3, vm, touched),
        !again ==> vm == v3 && (served is Some && touched == served ==> !slot_due(v3, served->Some_0, now)),
        again && now < u64::MAX ==> ready(vm.slots[touched->Some_0].q, now),
        touched matches Some(c) ==> drain_ok(vm, c, vd) && told_kept(vm, vd),
        none_new(vm, vd),
        touched is None ==> vd == vm,
        told_kept(vd, v4),
        ring_grew(vd.backlog, v4.backlog),
        v4.hist.len() >= vd.hist.len(),
        v4.hist.take(vd.hist.len() as int) == vd.hist,
        all_sent(v4.hist, vd.hist.len() as int, v4.hist.len() as int),
        match touched {
            Some(c) => sent_polled(vd, c, now, v4) && sent_later(vd, c, now, v4),
            None => v4 == vd,
        },
        sent_quiet(vd, touched, now, v4),
        slots_sound(v4),
    ensures
        told_kept(v3, v4),
        ran(run, units, run4, units4, None),
        ring_kept(v3.backlog, v4.backlog),
        none_new(v3, v4),
        work_at(vt, v4, now, q0, tn, due),
        half_hist(vt.hist, v4.hist, din),
        v3.hist.len() >= vt.hist.len(),
        sent_bytes(v4.hist.subrange(vt.hist.len() as int, v4.hist.len() as int)) >= sent_bytes(
            v4.hist.subrange(v3.hist.len() as int, v4.hist.len() as int),
        ),
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(vt, c, now) ==> !slot_due(v4, c, now))),
        others_kept(v3, touched, v4),
        grown(v3.hist, v4.hist) <= MAX_POLL_DGRAMS,
        grown(v3.hist, v4.hist) <= turn_sends(vt.hist, v4.hist),
        rest_two(vt, v4, now, served, due, (din, grown(v3.hist, v4.hist)), left, asked, capped, ahead),
{
    lemma_drained_rest(v3, vm, vd, now, touched, again);
    reveal(drained_clean);
    lemma_rest_end(vt, v3, vd, v4, now, q0, tn, touched, served, due, again, din, run, units, runm, unitsm, run4, units4);
    lemma_rest_two(vt, v4, now, served, due, again, sizes, (din, out, grown(v3.hist, v4.hist)), left, asked, capped, ahead);
}

/// The work after its unit (from `vt`, with labels `tn`): its connection's timer once more if the first half served it and it is
/// due again, then the transmit.
#[verifier::spinoff_prover]
fn work_rest<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    touched: Option<ConnId>,
    served: Option<ConnId>,
    Ghost(q0): Ghost<Seq<u8>>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(tn): Ghost<Turn>,
    Ghost(din): Ghost<nat>,
    ahead: bool,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>))
    requires
        crate::order::clean(run@, units@),
        old(u).wf(),
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 3, pool@, q0),
        old(u).view().last_now == now,
        old(b).n() >= (if ahead { 0 } else { x_spare() + x_timer(old(u).view().size) }) + x_drain() + x_transmit(out_max(), n_max()),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        served is Some ==> timer_due(v2, now),
        served is Some && touched == served && !ahead ==> cids_after(vt.route, old(u).view().route, q0),
        // after a unit ahead of the work, the work's connection may still be sent from
        ahead && now < u64::MAX ==> (touched matches Some(c) ==> crate::served_paths::may_send(old(u).view().slots[c].q, now)),
        // after a unit ahead of the work, on another connection, none is served again
        ahead ==> !(served is Some && touched == served),
        unit_tied(vt, now, q0, tn, touched, old(u).view()),
        unit_hist(vt.hist, old(u).view().hist, din),
        timer_kept(vt, now, touched, old(u).view()),
        old(u).view().size <= vt.size + size_step(),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), old(u).view().hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        told_kept(old(u).view(), final(u).view()),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == old(u).view().last_now,
        ring_kept(old(u).view().backlog, final(u).view().backlog),
        rest_two(vt, final(u).view(), now, served, timer_due(v2, now), (din, r.2@), (old(b).n(), final(b).n()), (old(b).asked(), final(b).asked()), U::capped(), ahead),
        work_at(vt, final(u).view(), now, q0, tn, timer_due(v2, now)),
        others_kept(old(u).view(), touched, final(u).view()),
        none_new(old(u).view(), final(u).view()),
        touched matches Some(c) ==> r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, c),
        // the work's redraw left due has its record (RFC 9000 §5.1.1)
        crate::redue::work_noted(vt, final(u).view(), now, timer_due(v2, now), served, touched, pool@, run@, units@, r.0@, r.1@),
{
    hide(x_drain);
    let ghost v3 = u.view();
    let ghost (b3, a3) = (b.n(), b.asked());
    proof {
        lemma_draw_seen(v3.hist, run@, units@, 3, pool@, q0);
    }
    let (again, Ghost(runm), Ghost(unitsm)) = if ahead {
        proof {
            lemma_wf_sized(u);
            lemma_told_refl(v3);
            lemma_ran_refl(v3, run@, units@);
            lemma_grew_same(v3.backlog);
            lemma_kept_grew(v3.backlog, v3.backlog);
        }
        (false, run, units)
    } else {
        serve_again(u, now, pool, touched, served, Ghost(q0), Ghost(v2), Ghost(vt), run, units, Tracked(b))
    };
    let ghost vm = u.view();
    proof {
        assert(vm.size <= n_max()) by {
            lemma_wf_sized(u);
        }
        lemma_x_mono(vm.size, n_max());
        lemma_rest_may(u, v3, touched, now, ahead, again);
    }
    work_send(u, now, touched, io, Ghost(served), Ghost(v3), Ghost(v2), Ghost(vt), Ghost(q0), Ghost(tn), Ghost(din), Ghost(ahead), Ghost(again), run, units, Ghost(runm), Ghost(unitsm), Ghost((b3, a3)), Tracked(b))
}

/// `work_rest`'s transmit and its closing proof, from what the timer served again left (split off for the rlimit). `v3`, `b3`:
/// the state and the budget before it was served.
#[verifier::spinoff_prover]
fn work_send<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    touched: Option<ConnId>,
    io: &mut I,
    Ghost(served): Ghost<Option<ConnId>>,
    Ghost(v3): Ghost<SpecServer>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(q0): Ghost<Seq<u8>>,
    Ghost(tn): Ghost<Turn>,
    Ghost(din): Ghost<nat>,
    Ghost(ahead): Ghost<bool>,
    Ghost(again): Ghost<bool>,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    runm: Ghost<Seq<SpecServer>>,
    unitsm: Ghost<Seq<Unit>>,
    Ghost(b3): Ghost<(nat, nat)>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>))
    requires
        old(u).wf(),
        explained(old(u).view(), runm@, unitsm@),
        old(u).view().last_now == now,
        clock_read(old(u).view().hist),
        touched matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(b).n() >= x_drain() + x_transmit(out_max(), old(u).view().size),
        touched matches Some(c) ==> now < u64::MAX ==> may_send(old(u).view().slots[c].q, now),
        ahead ==> !again,
        v3.size <= vt.size + size_step(),
        old(u).view().size <= v3.size + if again { size_step() } else { 0 },
        b3.0 - old(b).n() <= if ahead { 0 } else { x_spare() + (if again { x_timer(v3.size) } else { 0 }) },
        U::capped() ==> old(b).asked() <= b3.1 + (if ahead { 0 } else { m_timer() }),
        touched matches Some(c) ==> v3.slots.contains_key(c),
        unit_tied(vt, now, q0, tn, touched, v3),
        unit_hist(vt.hist, v3.hist, din),
        timer_kept(vt, now, touched, v3),
        told_kept(v3, old(u).view()),
        ran(run@, units@, runm@, unitsm@, None),
        ring_kept(v3.backlog, old(u).view().backlog),
        none_new(v3, old(u).view()),
        old(u).view().hist == v3.hist,
        old(u).view().cfg == v3.cfg,
        v3.last_now == now,
        again ==> (touched matches Some(c) && slot_due(v3, c, now)) && units_frame(v3, old(u).view(), touched),
        !again ==> old(u).view() == v3 && (served is Some && touched == served ==> !slot_due(v3, served->Some_0, now)),
        again && now < u64::MAX ==> ready(old(u).view().slots[touched->Some_0].q, now),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        forall|w: Seq<Came>| #[trigger]
            tallies(old(io).seen(), v3.hist, w) ==> tallies(final(io).seen(), final(u).view().hist, w),
        final(u).wf(),
        explained(final(u).view(), r.0@, r.1@),
        ran(run@, units@, r.0@, r.1@, None),
        told_kept(v3, final(u).view()),
        final(u).view().cfg == v3.cfg,
        final(u).view().last_now == v3.last_now,
        ring_kept(v3.backlog, final(u).view().backlog),
        rest_two(vt, final(u).view(), now, served, timer_due(v2, now), (din, r.2@), (b3.0, final(b).n()), (b3.1, final(b).asked()), U::capped(), ahead),
        work_at(vt, final(u).view(), now, q0, tn, timer_due(v2, now)),
        others_kept(v3, touched, final(u).view()),
        none_new(v3, final(u).view()),
        touched matches Some(c) ==> r.1@.len() > 1 && swept_at(r.0@, r.1@, r.1@.len() - 2, c),
{
    hide(x_drain);
    let ghost vm = u.view();
    let (Ghost(run4), Ghost(units4), Ghost(out), Ghost(vd)) = transmit_touched(u, touched, now, io, Ghost(runm@), Ghost(unitsm@), Tracked(b));
    let ghost v4 = u.view();
    proof {
        assert(slots_sound(v4)) by {
            lemma_wf_sized(u);
        }
        lemma_work_end(vt, v3, vm, vd, v4, now, q0, tn, touched, served, timer_due(v2, now), again, din, run@, units@, runm@, unitsm@, run4, units4, (v3.size, vm.size), out, (b3.0, b.n()), (b3.1, b.asked()), U::capped(), ahead);
    }
    (Ghost(run4), Ghost(units4), Ghost(grown(v3.hist, v4.hist)))
}

/// What `work_rest`'s transmit is of may be sent from: it was before (`ahead`), or its timers were served again, or none was due.
#[verifier::spinoff_prover]
proof fn lemma_rest_may<'a, U: Units<'a>>(u: &U, v3: SpecServer, touched: Option<ConnId>, now: u64, ahead: bool, again: bool)
    requires
        u.wf(),
        touched matches Some(c) ==> u.view().slots.contains_key(c),
        ahead ==> u.view() == v3,
        ahead && now < u64::MAX ==> (touched matches Some(c) ==> may_send(v3.slots[c].q, now)),
        !ahead && again && now < u64::MAX ==> (touched matches Some(c) && ready(u.view().slots[c].q, now)),
        !ahead && !again ==> u.view() == v3 && (touched matches Some(c) ==> !slot_due(v3, c, now)),
    ensures
        now < u64::MAX ==> (touched matches Some(c) ==> may_send(u.view().slots[c].q, now)),
{
    u.lemma_wf();
    if !ahead && now < u64::MAX {
        if let Some(c) = touched {
            if !again {
                lemma_armed_run(u.view(), c, now);
            }
            crate::served_paths::lemma_run_may_send(u.view(), c, now);
        }
    }
}

/// What `second_half` needs of a `Units`' invariant, and no more.
proof fn lemma_wf_sized<'a, U: Units<'a>>(u: &U)
    requires
        u.wf(),
    ensures
        u.view().size <= n_max(),
        u.view().backlog.no_duplicates(),
        u.hist() == u.view().hist,
        u.size() == u.view().size,
        slots_sound(u.view()),
{
    u.lemma_wf();
}

/// `second_half` when no unit ran: the draw's pools clash, or the work was put off (split from it for the rlimit). `b`, `z`: the
/// budget and what was asked for, before and after the look at the work's connection.
#[verifier::spinoff_prover]
proof fn lemma_half_idle(vt: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, tn: Turn, now: u64, served: Option<ConnId>, due: bool, b: (nat, nat), z: (nat, nat), capped: bool)
    requires
        explained(vt, run, units),
        tn.pumped is None,
        tn.src is Timer,
        !tn.starved,
        b.0 - z.0 <= 2 * x_spare(),
        capped ==> z.1 <= b.1 + m_middle(0),
        flushed(run, units, run.len() - 1),
    ensures
        flushed(run, units, run.len() - 1),
        told_kept(vt, vt),
        ran(run, units, run, units, Some(tn)),
        ring_kept(vt.backlog, vt.backlog),
        half_hist(vt.hist, vt.hist, 0),
        sent_since(vt, vt) == 0,
        half_two(vt, vt, now, served, due, (0, 0, 0), (b.0, z.0), (b.1, z.1), capped),
{
    assert(others_kept(vt, None, vt)) by {
        reveal(others_kept);
    }
    lemma_ran_refl(vt, run, units);
    lemma_ran_idle(run, units, run, units, tn);
    lemma_flushed_on(vt, run, units, vt, run, units, None, Some(tn));
    lemma_told_refl(vt);
    lemma_ran_refl(vt, run, units);
    lemma_ran_idle(run, units, run, units, tn);
    lemma_grew_same(vt.backlog);
    lemma_kept_grew(vt.backlog, vt.backlog);
    assert(vt.hist.take(vt.hist.len() as int) =~= vt.hist);
    assert(vt.hist.subrange(vt.hist.len() as int, vt.hist.len() as int) =~= Seq::<Ev>::empty());
    assert(half_hist(vt.hist, vt.hist, 0));
    reveal(half_two);
}

/// A unit's events draw nothing.
proof fn lemma_hist_on(h: Seq<Ev>, h2: Seq<Ev>, din: nat)
    requires
        unit_hist(h, h2, din),
    ensures
        crate::draws::turn_on(h, h2),
{
    if h2 == h {
        assert(h2.take(h.len() as int) =~= h);
    } else {
        let (now, from, d) = choose|now: u64, from: Addr, d: Seq<u8>| d.len() == din && #[trigger] crate::compose::dispatch_hist(h, Ev::Recv { now, from, bytes: d }, h2);
        let e = Ev::Recv { now, from, bytes: d };
        assert(h2.take(h.len() as int) =~= h2.take(h.len() + 1int).take(h.len() as int));
        assert(h.push(e).take(h.len() as int) =~= h);
        assert forall|i: int| h.len() <= i < h2.len() implies !(#[trigger] h2[i] is Rand) && !(h2[i] is Clock) by {
            if i == h.len() {
                assert(h2.take(h.len() + 1int)[i] == h2[i]);
            }
        }
    }
}

/// A turn whose work was done put no timer off for its draw, by the unit's own label.
proof fn lemma_on_time(vt: SpecServer, now: u64, q: Seq<u8>, tn: Turn, touched: Option<ConnId>, v3: SpecServer)
    requires
        unit_tied(vt, now, q, tn, touched, v3),
    ensures
        !tn.late,
{
    reveal(unit_tied);
}

/// `half_two`, clause by clause, over the look at the work's connection and the unit ahead (`a` to `p`, `ahead` whether it ran),
/// the work's unit (`p` to `m`) and the rest (`m` to `b`). `left`, `asked`: the budget and what was asked for at each.
#[verifier::spinoff_prover]
proof fn lemma_half_two(a: SpecServer, p: SpecServer, m: SpecServer, b: SpecServer, now: u64, served: Option<ConnId>, due: bool, n: (nat, nat, nat), left: (nat, nat, nat, nat), asked: (nat, nat, nat, nat), capped: bool, ahead: bool)
    requires
        told_kept(a, p) && told_kept(p, m) && told_kept(m, b),
        none_new(p, a) && none_new(m, b),
        p.hist == a.hist,
        p.size <= a.size + size_step(),
        !ahead ==> p.size == a.size,
        n.0 <= MAX_RECV,
        n.1 == sent_since(a, b),
        left.0 - left.1 <= 2 * x_spare() + if ahead { x_timer(a.size) } else { 0 },
        left.1 - left.2 <= x_datagram(n.0, p.size),
        capped ==> asked.2 <= asked.0 + m_middle(n.0) + if ahead { m_timer() } else { 0 },
        served matches Some(c) ==> (timer_quiet(a, c, now) ==> timer_quiet(p, c, now)),
        rest_two(p, b, now, served, due, (n.0, n.2), (left.2, left.3), (asked.2, asked.3), capped, ahead),
    ensures
        half_two(a, b, now, served, due, n, (left.0, left.3), (asked.0, asked.3), capped),
{
    let s = size_step();
    reveal(rest_two);
    lemma_told_trans(a, p, m);
    lemma_told_trans(a, m, b);
    reveal(half_two);
    lemma_x_mono(a.size, a.size + s);
    lemma_x_mono(p.size, a.size + s);
    if ahead {
        lemma_x_mono(p.size + s, a.size + 2 * s);
        lemma_bytes_mono(n.1, n.1, a.size + 2 * s);
    } else {
        lemma_x_mono(p.size + s, a.size + s);
    }
    assert(sent_since(p, b) == sent_since(a, b));
}

/// Slot `c`'s keys in the table `a` are its keys in `b`.
#[verifier::opaque]
spec fn keys_held(a: SpecTable, b: SpecTable, c: ConnId) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(a.cids, k) == Some(c) ==> find_key(b.cids, k) == Some(c)
}

/// The slot served ahead of the work keeps its datagram's route: a key of its own stays its own (`ahead_ran`), so the work's
/// unit takes the datagram to it still.
proof fn lemma_route_ahead(v: SpecServer, w: SpecServer, c: ConnId, d: Seq<u8>)
    requires
        route_spec(v.route, d) == quic::route::SpecRoute::Existing(c),
        keys_held(v.route, w.route, c),
    ensures
        route_spec(w.route, d) == quic::route::SpecRoute::Existing(c),
{
    reveal(keys_held);
}

/// The ring's head after a unit ahead of the work, on slot `c`: what it was, or `c` itself if the ring was empty.
proof fn lemma_head_ahead(v: SpecServer, w: SpecServer, c: ConnId)
    requires
        ring_grew(v.backlog, w.backlog),
        units_frame(v, w, Some(c)),
    ensures
        v.backlog.len() > 0 ==> w.backlog.len() > 0 && w.backlog[0] == v.backlog[0],
        v.backlog.len() == 0 && w.backlog.len() > 0 ==> w.backlog[0] == c,
{
    reveal(crate::fair::ring_grew);
    reveal(crate::theorem::backlog_kept);
    if v.backlog.len() == 0 && w.backlog.len() > 0 {
        assert(w.backlog =~= seq![w.backlog.last()]);
        assert(w.backlog.contains(w.backlog[0]));
        assert(!v.backlog.contains(w.backlog[0]));
    }
}

/// The slot the work's unit left to transmit, `t`, or the one served ahead of it, `d`, if `t` is none: what `work_rest` needs.
proof fn lemma_ahead_touched(v: SpecServer, m: SpecServer, now: u64, pool: Seq<u8>, tn: Turn, t: Option<ConnId>, d: ConnId)
    requires
        unit_tied(v, now, pool, tn, t, m),
        timer_kept(v, now, t, m),
        quiet_kept(v, now, t, m),
        t is None,
        tn.pumped matches Some(c) ==> c == d,
        m.slots.contains_key(d),
    ensures
        unit_tied(v, now, pool, tn, Some(d), m),
        timer_kept(v, now, Some(d), m),
{
    reveal(crate::fair::unit_tied);
    reveal(timer_kept);
    reveal(quiet_kept);
    assert forall|c: ConnId| now < u64::MAX && #[trigger] timer_quiet(v, c, now) && c == d implies slot_due(m, c, now) || timer_quiet(m, c, now)
        || !m.slots.contains_key(c) by {}
}

/// The work from the view after the unit ahead, `p`, is the work from the first half's, `a`.
proof fn lemma_tied_over(a: SpecServer, p: SpecServer, b: SpecServer, now: u64, first: Seq<u8>, pool: Seq<u8>, t: Turn, due: bool)
    requires
        ahead_of_work(a, p, now, first),
        work_at(p, b, now, pool, t, due),
    ensures
        work_tied(a, b, now, first, pool, t, due),
{
    reveal(crate::fair::work_tied);
}

/// `ahead_of_work` from what the unit ahead did.
proof fn lemma_of_ahead(v: SpecServer, w: SpecServer, now: u64, p: Seq<u8>, p0: Seq<u8>, c: ConnId, vs: Seq<SpecServer>)
    requires
        ahead_ran(v, w, now, ahead_of(p), c, vs),
        drawn_pool(p, p0),
        told_kept(v, w),
        w.hist == v.hist,
        slots_sound(w),
    ensures
        ahead_of_work(v, w, now, p0),
{
    assert(half_left(v, w)) by {
        reveal(crate::dropped::half_left);
        reveal(told_kept);
        assert(none_new(w, v));
    }
    let z = ahead_of(p);
    assert(unit_ok(v, Unit::Timer { now, rnd: rand_of(z) }, vs[0]));
    assert forall|k: Seq<u8>| #[trigger] find_key(w.route.cids, k) is Some implies find_key(v.route.cids, k) is Some || exists|j: int|
        0 <= j < n_cands() && #[trigger] cand(p0, j) == k by {
        if find_key(v.route.cids, k) is None {
            let j = choose|j: int| 0 <= j < 4 && #[trigger] cand(z, j) == k;
            assert(range_off(j + 8) == 2 * RAND_LEN + 24 * j && range_off(j) == 24 * j);
            assert(cand(z, j) =~= cand(p, j + 8));
            assert(spared(p0, j + 8, cand(p, j + 8)));
        }
    }
}

/// The run over `second_half`: the unit ahead, if one ran on slot `d` (`r` to `rp`), the work's unit and then the rest (split
/// from it for the rlimit). `t`: the slot transmitted to.
proof fn lemma_half_runs(
    vt: SpecServer,
    vp: SpecServer,
    v3: SpecServer,
    v4: SpecServer,
    t: Option<ConnId>,
    ahead: bool,
    d: ConnId,
    tn: Turn,
    r: (Seq<SpecServer>, Seq<Unit>),
    rp: (Seq<SpecServer>, Seq<Unit>),
    r3: (Seq<SpecServer>, Seq<Unit>),
    r4: (Seq<SpecServer>, Seq<Unit>),
)
    requires
        explained(vt, r.0, r.1),
        explained(v3, r3.0, r3.1),
        explained(v4, r4.0, r4.1),
        ran(r.0, r.1, rp.0, rp.1, None),
        ran(rp.0, rp.1, r3.0, r3.1, Some(tn)),
        ran(r3.0, r3.1, r4.0, r4.1, None),
        !ahead ==> vp == vt,
        ahead ==> units_frame(vt, vp, Some(d)) && (t == Some(d) || t is None && !v4.slots.contains_key(d)),
        flushed_but(r3.0, r3.1, r3.0.len() - 1, if ahead { Some(d) } else { t }),
        others_kept(v3, t, v4),
        t matches Some(c) ==> r4.1.len() > 1 && swept_at(r4.0, r4.1, r4.1.len() - 2, c),
    ensures
        ran(r.0, r.1, r4.0, r4.1, Some(tn)),
        flushed(r.0, r.1, r.0.len() - 1) ==> flushed(r4.0, r4.1, r4.0.len() - 1),
{
    lemma_ran_trans(r.0, r.1, rp.0, rp.1, r3.0, r3.1, None, Some(tn));
    lemma_ran_trans(r.0, r.1, r3.0, r3.1, r4.0, r4.1, Some(tn), None);
    let w = if ahead { Some(d) } else { t };
    lemma_flushed_but_on(v3, r3.0, r3.1, v4, r4.0, r4.1, w, t, None);
    lemma_explained_len(v4, r4.0, r4.1);
    if ahead && t is None {
        crate::flushed::lemma_flushed_gone(r4.0, r4.1, r4.0.len() - 1, d);
    } else {
        lemma_flushed_close(r4.0, r4.1, r4.0.len() - 1, w);
    }
}

/// Slot `c`'s timer served ahead of work on it, when it is due: a path validation that is over is acted on before anything is
/// taken from, or sent on, that path (RFC 9000 §9.3.2). On `part`, which no unit of the turn has used; the timer issues
/// connection IDs from it only when it holds four new ones. `r.0`: the work is to be put off (never). `r.1`: the
/// slot, if its timer ran and it is still there, to be transmitted to. `r.2`: its unit's views (`lemma_ahead_ran`).
fn serve_first<'a, U: Units<'a>>(u: &mut U, c: ConnId, now: u64, part: &Pool, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, Option<ConnId>, Ghost<Seq<SpecServer>>))
    requires
        old(u).wf(),
        old(b).n() >= x_spare() + x_timer(old(u).view().size),
    ensures
        final(u).wf(),
        // nothing is put off: the timer is served on any draw
        !r.0,
        r.1 is None ==> final(u).view() == old(u).view(),
        !r.0 ==> timers_run(final(u).view(), c, now),
        r.1 matches Some(d) ==> ahead_ran(old(u).view(), final(u).view(), now, part@, c, r.2@) && d == c && !r.0,
        old(b).n() - final(b).n() <= x_spare() + if r.1 is Some { x_timer(old(u).view().size) } else { 0 },
        U::capped() ==> final(b).asked() <= old(b).asked() + if r.1 is Some { m_timer() } else { 0 },
{
    proof {
        u.lemma_wf();
    }
    if !u.due(c, now) {
        proof {
            lemma_armed_run(u.view(), c, now);
        }
        return (false, None, Ghost(Seq::empty()));
    }
    let (t, _, Ghost(vs)) = u.on_timer_of(c, now, part, Tracked(b));
    (false, t, Ghost(vs))
}

/// What `serve_first` did when it ran slot `c`'s timer, from `v` to `w`, on the pool `p`: the unit, its views `vs`.
pub open spec fn ahead_ran(v: SpecServer, w: SpecServer, now: u64, p: Seq<u8>, c: ConnId, vs: Seq<SpecServer>) -> bool {
    &&& unit_ok(v, Unit::Timer { now, rnd: rand_of(p) }, vs[0])
    &&& unit_served(v, c, vs)
    &&& slot_tail(c, vs)
    &&& vs.last() == w
    &&& units_frame(v, w, Some(c))
    &&& ring_grew(v.backlog, w.backlog)
    &&& v.slots.contains_key(c) && w.slots.contains_key(c)
    &&& slot_due(v, c, now)
    &&& w.size <= v.size + size_step()
    &&& cids_drawn(v.route, w.route, p, 4)
    &&& quictls::api_spec::qs_ensures::qs_swept(w.slots[c].q)
    // the connection keeps its place in the table, once none of its updates waited
    &&& v.slots[c].q.v_conn_spec().v_updates_spec().len() == 0 ==> forall|k: Seq<u8>| #[trigger] find_key(v.route.cids, k)
        == Some(c) ==> find_key(w.route.cids, k) == Some(c)
}

/// The unit ahead of the work in the turn's run: the draw moves on past it, whether or not it ran.
proof fn lemma_ahead_ran(
    v: SpecServer, w: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, p: Seq<u8>, m: Seq<u8>, c: ConnId,
    ran_it: bool, vs: Seq<SpecServer>,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        slots_sound(v),
        at_draw(v.hist, run, units, 1, p, m),
        ran_it ==> ahead_ran(v, w, now, ahead_of(p), c, vs),
        !ran_it ==> w == v,
    ensures
        explained(w, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        at_draw(w.hist, r.0, r.1, 2, p, m),
        told_kept(v, w),
        w.hist == v.hist,
        // no slot is dropped
        none_new(w, v),
{
    if ran_it {
        lemma_timer_run(v, run, units, now, p, p, m, 3, c, vs)
    } else {
        lemma_draw_seen(v.hist, run, units, 1, p, m);
        lemma_drawn_refl(p);
        lemma_quiet_same(v.hist);
        lemma_none_drew_refl(run, units);
        lemma_kept_draw(v.hist, run, units, v.hist, run, units);
        lemma_draw_on(v.hist, run, units, v.hist, run, units, 1, 2, p, p, m);
        lemma_told_refl(v);
        lemma_ran_refl(v, run, units);
        (run, units)
    }
}

/// Ahead of the turn's work, the due timer of the connection it is for (`aim`), if that is not the one the first half
/// served: on the first pool's third part. `r.0`: the pools gave no IDs for it, and the work is put off. `r.1`: the slot
/// whose timer ran. `r.2`: what `aim` gave; `r.3`: the views of the unit.
fn unit_ahead<'a, U: Units<'a>>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    served: Option<ConnId>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(q): Ghost<Seq<u8>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (bool, Option<ConnId>, Ghost<Option<ConnId>>, Ghost<Seq<SpecServer>>))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        pool@.len() == RAND_POOL,
        served matches Some(c) ==> old(u).view().slots.contains_key(c),
        served matches Some(c) ==> timers_run(old(u).view(), c, now),
        old(b).n() >= 2 * x_spare() + x_timer(old(u).view().size),
    ensures
        final(u).wf(),
        !r.0 ==> (r.2@ matches Some(c) ==> timers_run(final(u).view(), c, now)),
        // nothing is put off
        !r.0,
        r.1 is None ==> final(u).view() == old(u).view(),
        r.1 matches Some(c) ==> served != Some(c),
        r.1 matches Some(c) ==> r.2@ == Some(c) && ahead_ran(old(u).view(), final(u).view(), now, ahead_of(pool@), c, r.3@),
        r.2@ matches Some(c) ==> old(u).view().slots.contains_key(c),
        old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some) ==> r.2@ == Some(old(u).view().backlog[0]),
        !(old(u).view().backlog.len() > 0 && !(dgrams_next && held is Some)) ==> match held {
            None => r.2@ is None,
            Some((len, _)) => {
                &&& r.2@ matches Some(c) ==> route_spec(old(u).view().route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(c)
                &&& forall|c: ConnId| route_spec(old(u).view().route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(c)
                    && #[trigger] old(u).view().slots.contains_key(c) ==> r.2@ == Some(c)
            },
        },
        old(b).n() - final(b).n() <= 2 * x_spare() + if r.1 is Some { x_timer(old(u).view().size) } else { 0 },
        // only a Version Negotiation datagram's look makes anything besides the unit
        U::capped() ==> final(b).asked() <= old(b).asked() + (if r.1 is Some { m_timer() } else { 0 }) + (match held {
            Some((len, _)) if !(old(u).view().backlog.len() > 0 && !dgrams_next) && route_spec(old(u).view().route, rx@.subrange(0, len as int))
                is VersionNegotiation => quic::api_spec::mem_ask::m_vn(),
            _ => 0,
        }),
{
    let ghost vt = u.view();
    proof {
        u.lemma_wf();
    }
    let aimed = if u.has_backlog() && !(dgrams_next && held.is_some()) {
        u.aim(None, Tracked(b))
    } else if let Some((len, _)) = held {
        u.aim(Some(slice_subrange(array_as_slice(rx), 0, len)), Tracked(b))
    } else {
        None
    };
    let other = match (aimed, served) {
        (Some(c), Some(d)) => c != d,
        (Some(_), None) => true,
        (None, _) => false,
    };
    if !other {
        return (false, None, Ghost(aimed), Ghost(Seq::empty()));
    }
    let c = aimed.unwrap();
    let mut part = ahead(pool);
    let (off, t, Ghost(vs)) = serve_first(u, c, now, &part, Tracked(b));
    part.wipe();
    (off, t, Ghost(aimed), Ghost(vs))
}

/// The work's unit, from the view after the unit ahead (`vp`, of `vt`): the slot it leaves to transmit is the one it
/// touched, or else the one served ahead, `ran_ahead`, which still has what its timer queued.
#[verifier::spinoff_prover]
fn work_one<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    more: &mut Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    ran_ahead: Option<ConnId>,
    Ghost(aimed): Ghost<Option<ConnId>>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(ask): Ghost<Option<Ask>>,
    io: &mut I,
    Ghost(runp): Ghost<Seq<SpecServer>>,
    Ghost(unitsp): Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<ConnId>, Option<(usize, Addr)>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, bool, Ghost<Turn>))
    requires
        crate::order::clean(run@, units@),
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(old(u).view(), runp, unitsp),
        at_draw(old(u).view().hist, runp, unitsp, 2, pool@, old(more)@),
        old(u).view().last_now == now,
        old(u).view().hist == vt.hist,
        ran_ahead is None ==> old(u).view() == vt,
        ran_ahead matches Some(d) ==> aimed == Some(d) && old(u).view().slots.contains_key(d),
        flushed_but(runp, unitsp, runp.len() - 1, ran_ahead),
        aimed matches Some(d) ==> timers_run(old(u).view(), d, now),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> forall|x: ConnId|
            route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            && #[trigger] vt.slots.contains_key(x) ==> aimed == Some(x)),
        tokens_synced(old(u).view()),
        vt.backlog.len() > 0 ==> old(u).view().backlog.len() > 0 && old(u).view().backlog[0] == vt.backlog[0],
        ran_ahead matches Some(d) ==> (vt.backlog.len() == 0 && old(u).view().backlog.len() > 0 ==> old(u).view().backlog[0] == d),
        ran_ahead matches Some(d) ==> vt.slots.contains_key(d) && keys_held(vt.route, old(u).view().route, d),
        vt.backlog.len() > 0 && !(dgrams_next && held is Some) ==> aimed == Some(vt.backlog[0]),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> (aimed matches Some(d)
            ==> route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(d))),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) && held is None ==> aimed is None,
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        dgrams_next || old(u).view().backlog.len() == 0 ==> held is Some || nothing_came(ask),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.1, rx@),
        ),
        final(u).wf(),
        r.1 matches Some((len, _)) ==> len <= MAX_RECV,
        explained(final(u).view(), r.2@, r.3@),
        ran(runp, unitsp, r.2@, r.3@, Some(r.6@)),
        flushed_but(r.2@, r.3@, r.2@.len() - 1, if ran_ahead is Some { ran_ahead } else { r.0 }),
        crate::told_token::all_told(runp, unitsp) ==> crate::told_token::all_told(r.2@, r.3@),
        at_draw(final(u).view().hist, r.2@, r.3@, 3, pool@, old(more)@),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == now,
        final(u).view().size <= old(u).view().size + size_step(),
        final(u).view().size <= n_max(),
        r.0 matches Some(c) ==> final(u).view().slots.contains_key(c),
        work_fair(dgrams_next, r.6@, r.5),
        // the connection served ahead of the work may still be sent from
        ran_ahead is Some && now < u64::MAX ==> (r.0 matches Some(c) ==> crate::served_paths::may_send(final(u).view().slots[c].q, now)),
        !(r.6@.src is Timer),
        !r.6@.late,
        r.6@.ask == ask,
        r.6@.fore == old(u).view().backlog,
        ring_kept(r.6@.mid, final(u).view().backlog),
        unit_tied(old(u).view(), now, old(more)@, r.6@, r.0, final(u).view()),
        timer_kept(old(u).view(), now, r.0, final(u).view()),
        ran_ahead is None && (r.0 matches Some(c) && old(u).view().slots.contains_key(c)) ==> cids_after(old(u).view().route, final(u).view().route, old(more)@),
        unit_hist(old(u).view().hist, final(u).view().hist, r.4@),
        r.4@ <= MAX_RECV,
        told_kept(old(u).view(), final(u).view()),
        ran_ahead matches Some(d) ==> (r.0 == Some(d) || r.0 is None && !final(u).view().slots.contains_key(d)),
        old(b).n() - final(b).n() <= x_datagram(r.4@, old(u).view().size),
        U::capped() ==> final(b).asked() <= old(b).asked() + m_middle(r.4@),
        U::capped() && !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) && ran_ahead is None ==> (held matches Some((len, from))
            ==> route_spec(vt.route, rx@.subrange(0, len as int)) is VersionNegotiation ==> final(b).asked() + quic::api_spec::mem_ask::m_vn()
            <= old(b).asked() + m_middle(r.4@)),
{
    let ghost vp = u.view();
    let ghost q0 = more@;
    let ghost backlogged = vt.backlog.len() > 0 && !(dgrams_next && held is Some);
    proof {
        u.lemma_wf();
        // the connection the unit is for is the one aimed at, whose timers were served
        if let Some((len, _)) = held {
            if !(vp.backlog.len() > 0 && !(dgrams_next && held is Some)) {
                let dg = rx@.subrange(0, len as int);
                assert forall|x: ConnId| route_spec(vp.route, dg) == quic::route::SpecRoute::Existing(x)
                    implies #[trigger] timers_run(vp, x, now) by {
                    if let Some(d) = ran_ahead {
                        lemma_route_ahead(vt, vp, d, dg);
                    } else if vp.slots.contains_key(x) {
                        assert(vt.slots.contains_key(x));
                    }
                }
            }
        }
    }
    proof {
        // the slot left unswept, if any, is the one the datagram names
        if let Some((len, _)) = held {
            if !backlogged {
                let dg = rx@.subrange(0, len as int);
                if let Some(d) = ran_ahead {
                    lemma_route_ahead(vt, vp, d, dg);
                } else {
                    crate::flushed::lemma_but_any(runp, unitsp, runp.len() - 1, routed_to(vp.route, dg));
                }
            }
        }
    }
    let (touched, held2, Ghost(run3), Ghost(units3), Ghost(din), next2, Ghost(tn)) = one_unit(
        u,
        now,
        more,
        Ghost(pool@),
        rx,
        held,
        dgrams_next,
        Ghost(ask),
        io,
        Ghost(runp),
        Ghost(unitsp),
        Tracked(b),
    );
    let ghost v3 = u.view();
    proof {
        u.lemma_wf();
        lemma_work_src(dgrams_next, tn, next2);
        lemma_on_time(vp, now, q0, tn, touched, v3);
        lemma_fore_head(dgrams_next, tn, next2);
        if let Some(d) = ran_ahead {
            // the work is for the slot served ahead, if for any
            if let Some((len, _)) = held {
                if !backlogged {
                    lemma_route_ahead(vt, vp, d, rx@.subrange(0, len as int));
                }
            }
            assert(touched matches Some(x) ==> x == d);
            assert(tn.pumped matches Some(x) ==> x == d);
        }
        lemma_flush_over(runp, unitsp, run3, units3, touched, ran_ahead);
    }
    // nothing else touched: the slot served ahead still has what its timer queued
    let touched = match touched {
        None => match ran_ahead {
            Some(d) => if u.holds(d) {
                proof {
                    lemma_ahead_touched(vp, v3, now, q0, tn, None, d);
                }
                Some(d)
            } else {
                None
            },
            None => None,
        },
        x => x,
    };
    proof {
        u.lemma_wf();
        if let (Some(d), Some(c)) = (ran_ahead, touched) {
            if now < u64::MAX {
                assert(c == d);
                lemma_part_may(vp, runp, unitsp, u.view(), run3, units3, d, now, Some(tn));
            }
        }
    }
    (touched, held2, Ghost(run3), Ghost(units3), Ghost(din), next2, Ghost(tn))
}

/// `second_half` from the view after the unit ahead (`vp`; `ran_ahead` the slot it ran, if any): the work's unit, what it
/// leaves to transmit, and what the whole half makes of it. `vt`: the view the half started from, with its run `r` and budget `c`.
#[verifier::spinoff_prover]
fn work_half<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    more: &mut Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    served: Option<ConnId>,
    ran_ahead: Option<ConnId>,
    Ghost(aimed): Ghost<Option<ConnId>>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(p0): Ghost<Seq<u8>>,
    Ghost(ask): Ghost<Option<Ask>>,
    Ghost(c): Ghost<(nat, nat)>,
    io: &mut I,
    Ghost(r): Ghost<(Seq<SpecServer>, Seq<Unit>)>,
    Ghost(runp): Ghost<Seq<SpecServer>>,
    Ghost(unitsp): Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (out: (Option<(usize, Addr)>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, Ghost<nat>, bool, Ghost<Turn>, Ghost<nat>))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(vt, r.0, r.1),
        explained(old(u).view(), runp, unitsp),
        ran(r.0, r.1, runp, unitsp, None),
        flushed_but(runp, unitsp, runp.len() - 1, ran_ahead),
        at_draw(old(u).view().hist, runp, unitsp, 2, pool@, old(more)@),
        vt.last_now == now,
        vt.size <= n_max(),
        old(u).view().size <= n_max(),
        old(u).view().last_now == now,
        old(u).view().cfg == vt.cfg,
        old(u).view().hist == vt.hist,
        old(u).view().size <= vt.size + size_step(),
        ran_ahead is None ==> old(u).view() == vt,
        ran_ahead matches Some(d) ==> aimed == Some(d) && served != Some(d) && units_frame(vt, old(u).view(), Some(d))
            && old(u).view().slots.contains_key(d),
        told_kept(vt, old(u).view()),
        none_new(old(u).view(), vt),
        tokens_synced(old(u).view()),
        ahead_of_work(vt, old(u).view(), now, p0),
        ring_grew(vt.backlog, old(u).view().backlog) || old(u).view().backlog == vt.backlog,
        vt.backlog.len() > 0 ==> old(u).view().backlog.len() > 0 && old(u).view().backlog[0] == vt.backlog[0],
        ran_ahead matches Some(d) ==> (vt.backlog.len() == 0 && old(u).view().backlog.len() > 0 ==> old(u).view().backlog[0] == d),
        ran_ahead matches Some(d) ==> keys_held(vt.route, old(u).view().route, d),
        ran_ahead is Some ==> timer_due(vt, now),
        aimed matches Some(d) ==> vt.slots.contains_key(d),
        aimed matches Some(d) ==> timers_run(old(u).view(), d, now),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> forall|x: ConnId|
            route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            && #[trigger] vt.slots.contains_key(x) ==> aimed == Some(x)),
        vt.backlog.len() > 0 && !(dgrams_next && held is Some) ==> aimed == Some(vt.backlog[0]),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> (aimed matches Some(d)
            ==> route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(d))),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) && held is None ==> aimed is None,
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        c.0 >= x_half_max() + 2 * x_spare(),
        c.0 - old(b).n() <= 2 * x_spare() + if ran_ahead is Some { x_timer(vt.size) } else { 0 },
        U::capped() ==> old(b).asked() <= c.1 + (if ran_ahead is Some { m_timer() } else { 0 }) + (match held {
            Some((len, _)) if !(vt.backlog.len() > 0 && !dgrams_next) && route_spec(vt.route, rx@.subrange(0, len as int))
                is VersionNegotiation => quic::api_spec::mem_ask::m_vn(),
            _ => 0,
        }),
        dgrams_next || vt.backlog.len() == 0 ==> held is Some || nothing_came(ask),
        served is Some ==> timer_due(v2, now),
        !timer_due(v2, now) ==> !timer_due(vt, now),
        served matches Some(d) ==> vt.slots.contains_key(d),
        flushed(r.0, r.1, r.0.len() - 1),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), vt.hist, waiting(held, rx@)) ==> tallies(final(io).seen(), final(u).view().hist, waiting(out.0, rx@)),
        final(u).wf(),
        out.0 matches Some((len, _)) ==> len <= MAX_RECV,
        explained(final(u).view(), out.1@, out.2@),
        ran(r.0, r.1, out.1@, out.2@, Some(out.6@)),
        final(u).view().cfg == vt.cfg,
        final(u).view().last_now == now,
        out.6@.ask == ask,
        ring_kept(vt.backlog, out.6@.fore),
        !timer_due(v2, now) ==> out.6@.fore == vt.backlog,
        ring_kept(out.6@.mid, final(u).view().backlog),
        !(out.6@.src is Timer),
        !out.6@.late,
        work_fair(dgrams_next, out.6@, out.5),
        work_tied(vt, final(u).view(), now, p0, old(more)@, out.6@, timer_due(v2, now)),
        flushed(out.1@, out.2@, out.1@.len() - 1),
        crate::told_token::all_told(r.0, r.1) ==> crate::told_token::all_told(out.1@, out.2@),
        half_two(vt, final(u).view(), now, served, timer_due(v2, now), (out.3@, out.4@, out.7@), (c.0, final(b).n()), (c.1, final(b).asked()), U::capped()),
{
    let ghost vp = u.view();
    let ghost q0 = more@;
    let ghost (b0, a0) = c;
    let ghost (b1, a1) = (b.n(), b.asked());
    let ghost backlogged = vt.backlog.len() > 0 && !(dgrams_next && held is Some);
    let ghost slot: ConnId = match ran_ahead {
        Some(d) => d,
        None => 0,
    };
    let ahead_ran_it = ran_ahead.is_some();
    proof {
        if crate::told_token::all_told(r.0, r.1) {
            crate::told_token::lemma_told_ran(r.0, r.1, runp, unitsp, None);
        }
    }
    let (touched, held2, Ghost(run3), Ghost(units3), Ghost(din), next2, Ghost(tn)) = work_one(
        u,
        now,
        pool,
        more,
        rx,
        held,
        dgrams_next,
        ran_ahead,
        Ghost(aimed),
        Ghost(vt),
        Ghost(ask),
        io,
        Ghost(runp),
        Ghost(unitsp),
        Tracked(b),
    );
    let ghost v3 = u.view();
    let ghost (b3, a3) = (b.n(), b.asked());
    proof {
        lemma_work_room(vt.size, vp.size, v3.size, b0, b1, b3, din, ahead_ran_it);
        if U::capped() {
            lemma_looked_asked(din);
        }
    }
    proof {
        if !timer_due(v2, now) {
            lemma_hist_on(vt.hist, v3.hist, din);
            crate::draws::lemma_as_drawn_on(vt.hist, v3.hist, pool@);
        }
    }
    let (Ghost(run4), Ghost(units4), Ghost(k)) = work_rest(
        u,
        now,
        pool,
        touched,
        served,
        Ghost(q0),
        Ghost(v2),
        Ghost(vp),
        Ghost(tn),
        Ghost(din),
        ahead_ran_it,
        io,
        Ghost(run3),
        Ghost(units3),
        Tracked(b),
    );
    let ghost v4 = u.view();
    proof {
        if crate::told_token::all_told(run3, units3) {
            crate::told_token::lemma_told_ran(run3, units3, run4, units4, None);
        }
        lemma_wf_sized(u);
        lemma_ahead_left(vt, vp, v3, v4, now, served, ran_ahead, touched);
        lemma_kept_trans(tn.mid, v3.backlog, v4.backlog);
        lemma_half_end(vt, vp, v3, v4, now, served, timer_due(v2, now), din, k, b0, b1, b3, b.n(), a0, a1, a3, b.asked(), U::capped(), p0, q0, tn,
            touched, ahead_ran_it, slot, r.0, r.1, runp, unitsp, run3, units3, run4, units4);
    }
    (held2, Ghost(run4), Ghost(units4), Ghost(din), Ghost(sent_since(vt, v4)), next2, Ghost(tn), Ghost(k))
}

/// What `work_half` needs of the slot served ahead, `ran`: it is not the one the first half served, whose quiet timer stays
/// so, and it is transmitted to unless it is gone.
proof fn lemma_ahead_left(vt: SpecServer, vp: SpecServer, v3: SpecServer, v4: SpecServer, now: u64, served: Option<ConnId>, ran: Option<ConnId>, t: Option<ConnId>)
    requires
        ran is None ==> vp == vt,
        ran matches Some(d) ==> served != Some(d) && units_frame(vt, vp, Some(d)),
        ran matches Some(d) ==> (t == Some(d) || t is None && !v3.slots.contains_key(d)),
        none_new(v3, v4),
    ensures
        served matches Some(c) ==> (timer_quiet(vt, c, now) ==> timer_quiet(vp, c, now)),
        ran matches Some(d) ==> units_frame(vt, vp, Some(d)) && (t == Some(d) || t is None && !v4.slots.contains_key(d)),
{
    if let (Some(c), Some(d)) = (served, ran) {
        if timer_quiet(vt, c, now) {
            assert(vp.slots.contains_key(c));
            assert(vp.timers.contains_key(c) <==> vt.timers.contains_key(c));
        }
    }
}

/// The end of `work_half`: from the view after the unit ahead (`v.1`), the work's unit (`v.2`) and the rest (`v.3`).
proof fn lemma_half_end(
    vt: SpecServer,
    vp: SpecServer,
    v3: SpecServer,
    v4: SpecServer,
    now: u64,
    served: Option<ConnId>,
    due: bool,
    din: nat,
    kk: nat,
    b0: nat,
    b1: nat,
    b3: nat,
    b4: nat,
    a0: nat,
    a1: nat,
    a3: nat,
    a4: nat,
    capped: bool,
    p0: Seq<u8>,
    q0: Seq<u8>,
    tn: Turn,
    t: Option<ConnId>,
    ahead: bool,
    d: ConnId,
    r0: Seq<SpecServer>,
    u0: Seq<Unit>,
    r1: Seq<SpecServer>,
    u1: Seq<Unit>,
    r3: Seq<SpecServer>,
    u3: Seq<Unit>,
    r4: Seq<SpecServer>,
    u4: Seq<Unit>,
)
    requires
        told_kept(vt, vp) && told_kept(vp, v3) && told_kept(v3, v4),
        none_new(vp, vt) && none_new(v3, v4),
        vp.hist == vt.hist,
        vp.size <= vt.size + size_step(),
        !ahead ==> vp == vt,
        din <= MAX_RECV,
        b0 - b1 <= 2 * x_spare() + if ahead { x_timer(vt.size) } else { 0 },
        b1 - b3 <= x_datagram(din, vp.size),
        capped ==> a3 <= a0 + m_middle(din) + if ahead { m_timer() } else { 0 },
        served matches Some(c) ==> (timer_quiet(vt, c, now) ==> timer_quiet(vp, c, now)),
        rest_two(vp, v4, now, served, due, (din, kk), (b3, b4), (a3, a4), capped, ahead),
        ahead_of_work(vt, vp, now, p0),
        work_at(vp, v4, now, q0, tn, due),
        explained(vt, r0, u0),
        explained(v3, r3, u3),
        explained(v4, r4, u4),
        ran(r0, u0, r1, u1, None),
        ran(r1, u1, r3, u3, Some(tn)),
        ran(r3, u3, r4, u4, None),
        ahead ==> units_frame(vt, vp, Some(d)) && (t == Some(d) || t is None && !v4.slots.contains_key(d)),
        others_kept(v3, t, v4),
        flushed_but(r3, u3, r3.len() - 1, if ahead { Some(d) } else { t }),
        t matches Some(c) ==> u4.len() > 1 && swept_at(r4, u4, u4.len() - 2, c),
        ring_grew(vt.backlog, vp.backlog) || vp.backlog == vt.backlog,
    ensures
        work_tied(vt, v4, now, p0, q0, tn, due),
        half_two(vt, v4, now, served, due, (din, sent_since(vt, v4), kk), (b0, b4), (a0, a4), capped),
        ran(r0, u0, r4, u4, Some(tn)),
        flushed(r0, u0, r0.len() - 1) ==> flushed(r4, u4, r4.len() - 1),
        ring_kept(vt.backlog, vp.backlog),
{
    lemma_tied_over(vt, vp, v4, now, p0, q0, tn, due);
    lemma_half_two(vt, vp, v3, v4, now, served, due, (din, sent_since(vt, v4), kk), (b0, b1, b3, b4), (a0, a1, a3, a4), capped, ahead);
    lemma_half_runs(vt, vp, v3, v4, t, ahead, d, tn, (r0, u0), (r1, u1), (r3, u3), (r4, u4));
    lemma_ahead_ring(vt.backlog, vp.backlog);
}

/// What the second half is given covers the unit ahead's timer.
proof fn lemma_ahead_room(n: nat)
    requires
        n <= n_max(),
    ensures
        x_timer(n) <= x_half_max(),
        x_datagram(MAX_RECV as nat, n_max()) + x_timer(n) <= x_half_max(),
{
    lemma_x_mono(n, n_max());
}

/// Where `unit_ahead` leaves the run and the view, `v` to `w`, whether or not slot `c`'s timer ran (`ran_it`): what the
/// work's unit starts from.
proof fn lemma_after_ahead(
    v: SpecServer, w: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, now: u64, p: Seq<u8>, p0: Seq<u8>, m: Seq<u8>, c: ConnId,
    ran_it: bool, vs: Seq<SpecServer>,
) -> (r: (Seq<SpecServer>, Seq<Unit>))
    requires
        now == v.last_now,
        explained(v, run, units),
        slots_sound(w),
        slots_sound(v),
        at_draw(v.hist, run, units, 1, p, m),
        drawn_pool(p, p0),
        flushed(run, units, run.len() - 1),
        ran_it ==> ahead_ran(v, w, now, ahead_of(p), c, vs),
        !ran_it ==> w == v,
    ensures
        explained(w, r.0, r.1),
        ran(run, units, r.0, r.1, None),
        flushed_but(r.0, r.1, r.0.len() - 1, if ran_it { Some(c) } else { None }),
        at_draw(w.hist, r.0, r.1, 2, p, m),
        told_kept(v, w),
        none_new(w, v),
        w.hist == v.hist,
        w.last_now == v.last_now,
        w.size <= v.size + size_step(),
        !ran_it ==> w.size == v.size,
        tokens_synced(w),
        ahead_of_work(v, w, now, p0),
        ring_grew(v.backlog, w.backlog) || w.backlog == v.backlog,
        v.backlog.len() > 0 ==> w.backlog.len() > 0 && w.backlog[0] == v.backlog[0],
        ran_it && v.backlog.len() == 0 && w.backlog.len() > 0 ==> w.backlog[0] == c,
        // no update of the connection's IDs waited, so it keeps its keys
        ran_it ==> v.slots.contains_key(c) && keys_held(v.route, w.route, c) && timer_due(v, now),
{
    if ran_it {
        assert(slot_due(v, c, now));
    }
    let r = lemma_ahead_ran(v, w, run, units, now, p, m, c, ran_it, vs);
    lemma_explained_len(v, run, units);
    let j = if ran_it { Some(c) } else { None };
    assert(others_kept(v, j, w)) by {
        reveal(others_kept);
    }
    lemma_flushed_but(run, units, run.len() - 1, j);
    lemma_flushed_but_on(v, run, units, w, r.0, r.1, j, j, None);
    crate::flushed::lemma_flushed_synced(run, units, run.len() - 1);
    if ran_it {
        lemma_of_ahead(v, w, now, p, p0, c, vs);
        lemma_head_ahead(v, w, c);
        crate::flushed::lemma_ahead_synced(v, w, c);
        lemma_flushed_settled(run, units, run.len() - 1);
        reveal(keys_held);
    } else {
        reveal(crate::fair::work_tied);
    }
    r
}

/// `second_half` once the unit ahead has run or not: `vt` the view before it (split from it for the rlimit).
#[verifier::spinoff_prover]
fn after_half<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    more: &mut Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    served: Option<ConnId>,
    ran_ahead: Option<ConnId>,
    Ghost(aimed): Ghost<Option<ConnId>>,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(vt): Ghost<SpecServer>,
    Ghost(p0): Ghost<Seq<u8>>,
    Ghost(ask): Ghost<Option<Ask>>,
    Ghost(c): Ghost<(nat, nat)>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Ghost(vs): Ghost<Seq<SpecServer>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<(usize, Addr)>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, Ghost<nat>, bool, Ghost<Turn>, Ghost<nat>))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(vt, run@, units@),
        at_draw(vt.hist, run@, units@, 1, pool@, old(more)@),
        vt.last_now == now,
        vt.size <= n_max(),
        slots_sound(vt),
        drawn_pool(pool@, p0),
        flushed(run@, units@, run@.len() - 1),
        ran_ahead matches Some(d) ==> aimed == Some(d) && served != Some(d) && ahead_ran(vt, old(u).view(), now, ahead_of(pool@), d, vs),
        ran_ahead is None ==> old(u).view() == vt,
        aimed matches Some(d) ==> vt.slots.contains_key(d),
        aimed matches Some(d) ==> timers_run(old(u).view(), d, now),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> forall|x: ConnId|
            route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(x)
            && #[trigger] vt.slots.contains_key(x) ==> aimed == Some(x)),
        vt.backlog.len() > 0 && !(dgrams_next && held is Some) ==> aimed == Some(vt.backlog[0]),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) ==> (held matches Some((len, _)) ==> (aimed matches Some(d)
            ==> route_spec(vt.route, rx@.subrange(0, len as int)) == quic::route::SpecRoute::Existing(d))),
        !(vt.backlog.len() > 0 && !(dgrams_next && held is Some)) && held is None ==> aimed is None,
        old(b).n() >= x_datagram(MAX_RECV as nat, n_max()),
        c.0 >= x_half_max() + 2 * x_spare(),
        c.0 - old(b).n() <= 2 * x_spare() + if ran_ahead is Some { x_timer(vt.size) } else { 0 },
        U::capped() ==> old(b).asked() <= c.1 + (if ran_ahead is Some { m_timer() } else { 0 }) + (match held {
            Some((len, _)) if !(vt.backlog.len() > 0 && !dgrams_next) && route_spec(vt.route, rx@.subrange(0, len as int))
                is VersionNegotiation => quic::api_spec::mem_ask::m_vn(),
            _ => 0,
        }),
        dgrams_next || vt.backlog.len() == 0 ==> held is Some || nothing_came(ask),
        served is Some ==> timer_due(v2, now),
        !timer_due(v2, now) ==> !timer_due(vt, now),
        served matches Some(d) ==> vt.slots.contains_key(d),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), vt.hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.0, rx@),
        ),
        final(u).wf(),
        r.0 matches Some((len, _)) ==> len <= MAX_RECV,
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(r.6@)),
        final(u).view().cfg == vt.cfg,
        final(u).view().last_now == now,
        r.6@.ask == ask,
        // the unit ahead of the work may have queued its connection at the ring's end
        ring_kept(vt.backlog, r.6@.fore),
        !timer_due(v2, now) ==> r.6@.fore == vt.backlog,
        ring_kept(r.6@.mid, final(u).view().backlog),
        !r.6@.late,
        if r.6@.src is Timer {
            // no work: the pools clash, or the first half put its timer off and the unit ahead of the work found no IDs either
            &&& final(u).view() == vt
            &&& r.6@.mid == r.6@.fore && r.6@.pumped is None && !r.6@.starved && r.5 == dgrams_next
            &&& served is None && timer_due(v2, now)
        } else {
            &&& work_fair(dgrams_next, r.6@, r.5)
            &&& work_tied(vt, final(u).view(), now, p0, old(more)@, r.6@, timer_due(v2, now))
        },
        flushed(r.1@, r.2@, r.1@.len() - 1),
        crate::told_token::all_told(run@, units@) ==> crate::told_token::all_told(r.1@, r.2@),
        half_two(vt, final(u).view(), now, served, timer_due(v2, now), (r.3@, r.4@, r.7@), (c.0, final(b).n()), (c.1, final(b).asked()), U::capped()),
{
    let ghost slot: ConnId = match ran_ahead {
        Some(d) => d,
        None => 0,
    };
    let ahead_ran_it = ran_ahead.is_some();
    let ghost vp = u.view();
    let ghost mut runp = run@;
    let ghost mut unitsp = units@;
    proof {
        lemma_wf_sized(u);
        let (x, z) = lemma_after_ahead(vt, vp, run@, units@, now, pool@, p0, more@, slot, ahead_ran_it, vs);
        runp = x;
        unitsp = z;
    }
    work_half(
        u,
        now,
        pool,
        more,
        rx,
        held,
        dgrams_next,
        served,
        ran_ahead,
        Ghost(aimed),
        Ghost(v2),
        Ghost(vt),
        Ghost(p0),
        Ghost(ask),
        Ghost(c),
        io,
        Ghost((run@, units@)),
        Ghost(runp),
        Ghost(unitsp),
        Tracked(b),
    )
}

/// What `second_half` starts from (split from it for the rlimit).
proof fn lemma_half_opens<'a, U: Units<'a>>(u: &U, run: Seq<SpecServer>, units: Seq<Unit>, p: Seq<u8>, m: Seq<u8>)
    requires
        u.wf(),
        explained(u.view(), run, units),
        at_draw(u.view().hist, run, units, 1, p, m),
    ensures
        u.view().size <= n_max(),
        slots_sound(u.view()),
        x_timer(u.view().size) <= x_half_max(),
        x_datagram(MAX_RECV as nat, n_max()) + x_timer(u.view().size) <= x_half_max(),
        run.len() == units.len() + 1,
        p.len() == RAND_POOL,
{
    lemma_wf_sized(u);
    lemma_ahead_room(u.view().size);
    lemma_explained_len(u.view(), run, units);
    lemma_draw_seen(u.view().hist, run, units, 1, p, m);
}

/// The turn's work, on the draw's second pool (`more`): one unit (`one_unit`), its connection's timer once more if the first
/// half served it and it is due again, then the transmit. Nothing if the draw's pools have an ID in common (`clash`).
#[verifier::spinoff_prover]
fn second_half<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    now: u64,
    pool: &Pool,
    more: &mut Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    served: Option<ConnId>,
    clash: bool,
    Ghost(v2): Ghost<SpecServer>,
    Ghost(p0): Ghost<Seq<u8>>,
    Ghost(ask): Ghost<Option<Ask>>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Option<(usize, Addr)>, Ghost<Seq<SpecServer>>, Ghost<Seq<Unit>>, Ghost<nat>, Ghost<nat>, bool, Ghost<Turn>, Ghost<nat>))
    requires
        old(u).wf(),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 1, pool@, old(more)@),
        old(u).view().last_now == now,
        tokens_synced(old(u).view()),
        old(b).n() >= x_half_max() + 2 * x_spare(),
        flushed(run@, units@, run@.len() - 1),
        dgrams_next || old(u).view().backlog.len() == 0 ==> held is Some || nothing_came(ask),
        served is Some || clash ==> timer_due(v2, now),
        !timer_due(v2, now) ==> !timer_due(old(u).view(), now),
        served matches Some(c) ==> old(u).view().slots.contains_key(c),
        served matches Some(c) ==> timers_run(old(u).view(), c, now),
        drawn_pool(pool@, p0),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.0, rx@),
        ),
        final(u).wf(),
        r.0 matches Some((len, _)) ==> len <= MAX_RECV,
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.1@, r.2@, Some(r.6@)),
        final(u).view().cfg == old(u).view().cfg,
        final(u).view().last_now == now,
        r.6@.ask == ask,
        // the unit ahead of the work may have queued its connection at the ring's end
        ring_kept(old(u).view().backlog, r.6@.fore),
        !timer_due(v2, now) ==> r.6@.fore == old(u).view().backlog,
        ring_kept(r.6@.mid, final(u).view().backlog),
        clash ==> r.6@.src is Timer,
        !r.6@.late,
        if r.6@.src is Timer {
            // no work: the pools clash, or the first half put its timer off and the unit ahead of the work found no IDs either
            &&& final(u).view() == old(u).view()
            &&& r.6@.mid == r.6@.fore && r.6@.pumped is None && !r.6@.starved && r.5 == dgrams_next
            &&& clash || served is None && timer_due(v2, now)
        } else {
            &&& work_fair(dgrams_next, r.6@, r.5)
            &&& work_tied(old(u).view(), final(u).view(), now, p0, old(more)@, r.6@, timer_due(v2, now))
        },
        flushed(r.1@, r.2@, r.1@.len() - 1),
        crate::told_token::all_told(run@, units@) && flushed(run@, units@, run@.len() - 1) ==> crate::told_token::all_told(r.1@, r.2@),
        half_two(old(u).view(), final(u).view(), now, served, timer_due(v2, now), (r.3@, r.4@, r.7@), (old(b).n(), final(b).n()), (old(b).asked(), final(b).asked()), U::capped()),
{
    let ghost vt = u.view();
    let ghost q0 = more@;
    let ghost (b0, a0) = (b.n(), b.asked());
    proof {
        lemma_half_opens(u, run@, units@, pool@, more@);
    }
    let (off, ran_ahead, Ghost(aimed), Ghost(ahead_vs)) = if clash {
        (true, None, Ghost(None), Ghost(Seq::empty()))
    } else {
        unit_ahead(u, now, pool, rx, held, dgrams_next, served, Ghost(v2), Ghost(more@), Tracked(b))
    };
    if off {
        // nothing is taken: the datagram stays held, the backlog as it is, and the next turn draws again
        let ghost tn = Turn { src: Src::Timer, pumped: None, fore: vt.backlog, mid: vt.backlog, ask, starved: false, late: false };
        proof {
            lemma_half_idle(vt, run@, units@, tn, now, served, timer_due(v2, now), (b0, a0), (b.n(), b.asked()), U::capped());
        }
        return (held, run, units, Ghost(0), Ghost(0), dgrams_next, Ghost(tn), Ghost(0));
    }
    after_half(u, now, pool, more, rx, held, dgrams_next, served, ran_ahead, Ghost(aimed), Ghost(v2), Ghost(vt), Ghost(p0), Ghost(ask), Ghost((b0, a0)), io, run, units, Ghost(ahead_vs), Tracked(b))
}

/// `told_kept` over a turn's observations and its two halves (split from `halves` for the rlimit).
proof fn lemma_halves_told(v0: SpecServer, v2: SpecServer, vt: SpecServer, v4: SpecServer)
    requires
        v2.slots == v0.slots,
        told_kept(v0, v2),
        told_kept(v2, vt),
        half_left(v2, vt),
        told_kept(vt, v4),
    ensures
        told_kept(v0, v4),
{
    lemma_told_trans(v0, v2, vt);
    assert(none_new(vt, v0)) by {
        reveal(half_left);
    }
    lemma_told_trans(v0, vt, v4);
}

/// What a turn's two halves keep, and what became of its due timers (split from `halves` for the rlimit).
proof fn lemma_halves_views(
    v0: SpecServer,
    v2: SpecServer,
    vt: SpecServer,
    v4: SpecServer,
    e1: Ev,
    now: u64,
    p: Seq<u8>,
    q: Seq<u8>,
    served: Option<ConnId>,
    at: ConnId,
)
    requires
        v2 == (SpecServer { hist: v0.hist.push(e1).push(Ev::Rand { bytes: p + q }), last_now: now, ..v0 }),
        p.len() == RAND_POOL,
        now < u64::MAX && timer_due(v2, now) ==> half_woke(v2, now, served, p, vt),
        now < u64::MAX ==> (served matches Some(c) ==> (timer_quiet(vt, c, now) ==> !slot_due(v4, c, now))),
        v4.hist.len() >= v2.hist.len(),
        v4.hist.take(v2.hist.len() as int) == v2.hist,
        v4.last_now == now,
        slot_due(v2, at, now) && served is Some ==> served == Some(at),
        told_kept(v0, v2),
        told_kept(v2, vt),
        half_left(v2, vt),
        told_kept(vt, v4),
    ensures
        timer_due(v0, now) && now < u64::MAX ==> woke_ok(v0, v4),
        served is Some || !timer_due(v0, now) ==> slot_looked(v0, v4, at),
        told_kept(v0, v4),
        v4.hist[v0.hist.len() as int] == e1,
{
    lemma_halves_told(v0, v2, vt, v4);
    assert(v4.hist.take(v2.hist.len() as int)[v0.hist.len() as int] == e1);
    lemma_due_same(v0, v2, now, now);
    if now < u64::MAX && timer_due(v0, now) {
        lemma_turn_woke(v0, v2, v4, e1, now, p, q, served, at);
    }
    assert(slot_due(v0, at, now) ==> timer_due(v0, now));
}

/// What the halves asked for is within the turn's cap.
proof fn lemma_halves_asked(v: (SpecServer, SpecServer, SpecServer, SpecServer), din: nat, k: nat, e1: Ev, e2: Ev, a1: nat, asked: nat)
    requires
        v.1.hist == v.0.hist.push(e1).push(e2),
        e1 matches Ev::Clock { read, now, .. } && now == if read > v.0.last_now {
            read
        } else {
            v.0.last_now
        },
        e2 is Rand,
        timer_half(v.1, v.2),
        half_hist(v.2.hist, v.3.hist, din),
        din <= MAX_RECV,
        grown(v.1.hist, v.2.hist) <= MAX_POLL_DGRAMS,
        k <= MAX_POLL_DGRAMS && k <= turn_sends(v.2.hist, v.3.hist),
        a1 <= m_timer() + m_drain() + m_unit_transmit(grown(v.1.hist, v.2.hist)),
        asked <= a1 + m_middle(din) + m_timer() + m_drain() + m_unit_transmit(k),
    ensures
        turn_asked(v.0.hist, v.3.hist, asked),
{
    let (v0, v2, vt, v4) = v;
    let j = grown(v2.hist, vt.hist);
    reveal(timer_half);
    assert(half_hist(v2.hist, vt.hist, 0));
    lemma_turn_accounting(v0.hist, v2.hist, vt.hist, v4.hist, v0.last_now, din, e1, e2);
    lemma_turn_asked(v0.hist, v2.hist, vt.hist, v4.hist, din, j, k, asked);
}

/// What a stopping server's step asked for is within a turn's cap.
proof fn lemma_part_peak(h0: Seq<Ev>, v3: SpecServer, v4: SpecServer, t: Option<ConnId>, now: u64, e1: Ev, e2: Ev, asked: nat)
    requires
        v3.hist == h0.push(e1).push(e2),
        e1 is Clock && e2 is Rand,
        sent_quiet(v3, t, now, v4),
        v3.hist.len() <= v4.hist.len(),
        v4.hist.take(v3.hist.len() as int) == v3.hist,
        all_sent(v4.hist, v3.hist.len() as int, v4.hist.len() as int),
        asked <= m_timer() + m_unit_part() + m_drain() + m_unit_transmit(grown(v3.hist, v4.hist)),
    ensures
        turn_asked(h0, v4.hist, asked),
{
    reveal(sent_quiet);
    lemma_quiet_in(h0, v3.hist, v4.hist, e1, e2);
    lemma_part_asked(h0, v3.hist, v4.hist, asked);
}

/// A stopping server's step takes nothing in: a clock read, a draw and sends.
proof fn lemma_quiet_in(h0: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>, e1: Ev, e2: Ev)
    requires
        h3 == h0.push(e1).push(e2),
        e1 is Clock && e2 is Rand,
        h3.len() <= h4.len(),
        h4.take(h3.len() as int) == h3,
        all_sent(h4, h3.len() as int, h4.len() as int),
    ensures
        turn_in(h0, h4) == 0,
{
    let (n, m) = (h0.len() as int, h3.len() as int);
    lemma_bytes_split(h4, n, m, h4.len() as int);
    lemma_all_sent_recv(h4, m, h4.len() as int);
    let two = h4.subrange(n, m);
    assert(two =~= seq![e1, e2]) by {
        assert(h4.take(m)[n] == h4[n] && h4.take(m)[n + 1] == h4[n + 1]);
    }
    assert(two.drop_last() =~= seq![e1]);
    assert(seq![e1].drop_last() =~= Seq::<Ev>::empty());
    reveal_with_fuel(recv_bytes, 3);
}

/// That its timer was put off (`Turn::late`) says nothing of a turn's steps.
proof fn lemma_late(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, a: Turn, b: Turn)
    requires
        ran(run0, units0, run, units, Some(a)),
        b == (Turn { late: b.late, ..a }),
    ensures
        ran(run0, units0, run, units, Some(b)),
{
    crate::compose::lemma_ran_late(run0, units0, run, units, a, b);
}

/// Nor of its work.
proof fn lemma_late_work(vt: SpecServer, v4: SpecServer, now: u64, p: Seq<u8>, q: Seq<u8>, a: Turn, b: Turn, due: bool, an: bool, zn: bool)
    requires
        work_tied(vt, v4, now, p, q, a, due),
        work_fair(an, a, zn),
        b == (Turn { late: b.late, ..a }),
    ensures
        work_tied(vt, v4, now, p, q, b, due),
        work_fair(an, b, zn),
{
    reveal(work_tied);
    reveal(work_fair);
    let vm = choose|vm: SpecServer| ahead_of_work(vt, vm, now, p) && #[trigger] work_at(vm, v4, now, q, a, due);
    reveal(work_at);
    assert(work_at(vm, v4, now, q, b, due));
}

/// The label of a turn's work, with whether its timer was put off (`lemma_late`, `lemma_late_work`).
proof fn lemma_late_both(
    vt: SpecServer, v4: SpecServer, now: u64, p: Seq<u8>, q: Seq<u8>, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, a: Turn, late: bool,
    due: bool, an: bool, zn: bool,
) -> (b: Turn)
    requires
        ran(run0, units0, run, units, Some(a)),
        a.src is Timer || work_tied(vt, v4, now, p, q, a, due) && work_fair(an, a, zn),
    ensures
        ran(run0, units0, run, units, Some(b)),
        a.src is Timer || work_tied(vt, v4, now, p, q, b, due) && work_fair(an, b, zn),
        b.late == late && b.src == a.src && b.pumped == a.pumped && b.fore == a.fore && b.mid == a.mid && b.ask == a.ask && b.starved == a.starved,
{
    let b = Turn { late, ..a };
    lemma_late(run0, units0, run, units, a, b);
    if !(a.src is Timer) {
        lemma_late_work(vt, v4, now, p, q, a, b, due, an, zn);
    }
    b
}

/// What a turn's two halves make of the whole: its history, its cost and its timers (`lemma_turn_done`, `lemma_halves_asked`, `lemma_halves_views`).
/// `n`: the bytes in, those out of each half and the datagrams of the second; `c`: the budget after each half, and what each had asked for.
#[verifier::spinoff_prover]
proof fn lemma_halves_whole(
    v: (SpecServer, SpecServer, SpecServer, SpecServer), run: Seq<SpecServer>, units: Seq<Unit>, now: u64, n: (nat, nat, nat, nat), e1: Ev, e2: Ev,
    c: (nat, nat, nat, nat), p: Seq<u8>, q: Seq<u8>, served: Option<ConnId>, at: ConnId, capped: bool,
)
    requires
        units_inv(v.0),
        v.1 == (SpecServer { hist: v.0.hist.push(e1).push(e2), last_now: now, ..v.0 }),
        e1 matches Ev::Clock { read, now: at, .. } && at == now && now == if read > v.0.last_now {
            read
        } else {
            v.0.last_now
        },
        e2 == (Ev::Rand { bytes: p + q }),
        p.len() == RAND_POOL,
        explained(v.3, run, units),
        v.3.last_now == now,
        timer_half(v.1, v.2) && half_left(v.1, v.2),
        told_kept(v.0, v.1),
        half_one(v.1, v.2, now, served, at, p, n.1, c.0, (0, c.2), capped),
        half_two(v.2, v.3, now, served, timer_due(v.1, now), (n.0, n.2, n.3), (c.0, c.1), (c.2, c.3), capped),
    ensures
        server_ok(v.3.hist, v.3.cfg),
        turn_events_ok(v.0.hist, v.3.hist, v.0.last_now),
        v.3.hist.len() >= v.0.hist.len(),
        v.3.hist.take(v.0.hist.len() as int) == v.0.hist,
        v.3.hist[v.0.hist.len() as int] == e1,
        X_TURN() - c.1 <= x_turn(turn_in(v.0.hist, v.3.hist), turn_out(v.0.hist, v.3.hist), v.0.size),
        X_TURN() - c.1 <= X_TURN(),
        capped ==> turn_asked(v.0.hist, v.3.hist, c.3),
        timer_due(v.0, now) && now < u64::MAX ==> woke_ok(v.0, v.3),
        served is Some || !timer_due(v.0, now) ==> slot_looked(v.0, v.3, at),
        told_kept(v.0, v.3),
{
    hide(units_inv);
    hide(turn_events_ok);
    hide(turn_in);
    hide(turn_out);
    hide(x_turn);
    hide(half_cost);
    hide(work_cost);
    hide(grown);
    hide(sent_since);
    hide(half_hist);
    hide(half_woke);
    hide(woke_ok);
    hide(slot_looked);
    reveal(half_one);
    reveal(half_two);
    let used: nat = if X_TURN() >= c.1 {
        (X_TURN() - c.1) as nat
    } else {
        0
    };
    lemma_turn_done(v.0, v.1, v.2, v.3, run, units, now, n.0, n.1, n.2, e1, e2, c.0, c.1, used);
    if capped {
        lemma_halves_asked(v, n.0, n.3, e1, e2, c.2, c.3);
    }
    lemma_halves_views(v.0, v.1, v.2, v.3, e1, now, p, q, served, at);
}

/// `halves`' record of the redraws whose wait is over (`marks::lemma_turn_left`).
#[verifier::spinoff_prover]
proof fn lemma_halves_left(v0: SpecServer, v2: SpecServer, vt: SpecServer, v4: SpecServer, now: u64, e1: Ev, p: Seq<u8>, m: Seq<u8>,
    served: Option<ConnId>, late: bool, run: Seq<SpecServer>, units: Seq<Unit>, rt: Seq<SpecServer>, ut: Seq<Unit>, r: Seq<SpecServer>,
    u: Seq<Unit>, t: Turn, pw: Seq<u8>)
    requires
        crate::marks::turn_start(run, units, v0),
        explained(v2, run, units),
        explained(v4, r, u),
        v2 == (SpecServer { hist: v0.hist.push(e1).push(Ev::Rand { bytes: p + m }), last_now: now, ..v0 }),
        e1 is Clock,
        p.len() == RAND_POOL && m.len() == RAND_POOL,
        ran(run, units, rt, ut, None),
        ran(rt, ut, r, u, Some(t)),
        !timer_due(v2, now) ==> rt == run && ut == units && vt == v2,
        late == (timer_due(v2, now) && served is None),
        served is Some ==> timer_due(v2, now),
        late ==> starved(p, v2.route, None),
        late ==> units.len() < ut.len() && units.len() < rt.len() && rt[units.len() as int] == v2 && ut[units.len() as int]
            == (Unit::Deferred { pool: p }),
        served is Some ==> units_frame(v2, vt, served),
        now < u64::MAX ==> (served matches Some(d) ==> timer_quiet(vt, d, now)),
        served matches Some(d) ==> vt.slots.contains_key(d),
        crate::wake::served_calm(served, vt, now),
        !timer_due(v2, now) ==> pw == p,
        crate::redue::half_noted(vt, v4, now, timer_due(v2, now), served, pw, ut.len() as int, r, u),
    ensures
        crate::redue::turn_left(r, u, run.len() - 3, u.len() as int, now),
{
    reveal(crate::compose::explained);
    crate::marks::lemma_turn_left(v0, v2, vt, now, e1, p, m, timer_due(v2, now), served, late, run, units, rt, ut, r, u, t, pw);
}

/// A turn after its observations (`v0` with `e1` and `e2` gives `v2`): its two halves, and what they make of the whole.
/// `r.3`: it is the datagrams' turn next, and the due timer was put off; `r.4`: the turn's labels; `r.5`, `r.6`, `r.7`: the view and the run between the halves.
#[verifier::spinoff_prover]
fn halves<'a, U: Units<'a>, I: Io>(
    u: &mut U,
    at: ConnId,
    now: u64,
    pool: &mut Pool,
    more: &mut Pool,
    rx: &[u8; MAX_RECV],
    held: Option<(usize, Addr)>,
    dgrams_next: bool,
    Ghost(v0): Ghost<SpecServer>,
    Ghost(e1): Ghost<Ev>,
    Ghost(e2): Ghost<Ev>,
    Ghost(ask): Ghost<Option<Ask>>,
    io: &mut I,
    run: Ghost<Seq<SpecServer>>,
    units: Ghost<Seq<Unit>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (
    Option<(usize, Addr)>,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
    (bool, bool),
    Ghost<Turn>,
    Ghost<SpecServer>,
    Ghost<Seq<SpecServer>>,
    Ghost<Seq<Unit>>,
))
    requires
        crate::order::clean(run@, units@),
        old(u).wf(),
        units_inv(v0),
        held matches Some((len, _)) ==> len <= MAX_RECV,
        explained(old(u).view(), run@, units@),
        at_draw(old(u).view().hist, run@, units@, 0, old(pool)@, old(more)@),
        old(u).view() == (SpecServer { hist: v0.hist.push(e1).push(e2), last_now: now, ..v0 }),
        told_kept(v0, old(u).view()),
        e1 matches Ev::Clock { read, now: at, .. } && at == now && now == if read > v0.last_now {
            read
        } else {
            v0.last_now
        },
        e2 == (Ev::Rand { bytes: old(pool)@ + old(more)@ }),
        old(b).n() == X_TURN(),
        flushed(run@, units@, run@.len() - 1),
        crate::marks::turn_start(run@, units@, v0),
        old(b).asked() == 0,
        dgrams_next || v0.backlog.len() == 0 ==> held is Some || nothing_came(ask),
    ensures
        kept(*old(io), *final(io)),
        final(io).seen().asks == old(io).seen().asks,
        tallies(old(io).seen(), old(u).view().hist, waiting(held, rx@)) ==> tallies(
            final(io).seen(),
            final(u).view().hist,
            waiting(r.0, rx@),
        ),
        final(u).wf(),
        r.0 matches Some((len, _)) ==> len <= MAX_RECV,
        explained(final(u).view(), r.1@, r.2@),
        ran(run@, units@, r.6@, r.7@, None) && ran(r.6@, r.7@, r.1@, r.2@, Some(r.4@)),
        told_kept(v0, final(u).view()),
        final(u).view().cfg == v0.cfg,
        final(u).view().last_now == now,
        r.4@.ask == ask,
        timer_half(old(u).view(), r.5@),
        half_left(old(u).view(), r.5@),
        cids_after(v0.route, r.5@.route, old(pool)@),
        if r.4@.src is Timer {
            final(u).view() == r.5@ && r.4@.pumped is None && !r.4@.starved && (r.4@.late || pools_clash(old(pool)@, old(more)@))
        } else {
            work_tied(r.5@, final(u).view(), now, old(pool)@, old(more)@, r.4@, timer_due(old(u).view(), now))
        },
        turn_fair(v0.backlog, dgrams_next, timer_due(v0, now), r.4@, final(u).view().backlog, r.3.0),
        timer_due(v0, now) && now < u64::MAX ==> woke_ok(v0, final(u).view()),
        r.3.1 == r.4@.late,
        r.3.1 ==> starved(old(pool)@, v0.route, None),
        r.3.1 || slot_looked(v0, final(u).view(), at),
        server_ok(final(u).view().hist, final(u).view().cfg),
        turn_events_ok(v0.hist, final(u).view().hist, v0.last_now),
        final(u).view().hist.len() >= v0.hist.len(),
        final(u).view().hist.take(v0.hist.len() as int) == v0.hist,
        final(u).view().hist[v0.hist.len() as int] == e1,
        X_TURN() - final(b).n() <= x_turn(
            turn_in(v0.hist, final(u).view().hist),
            turn_out(v0.hist, final(u).view().hist),
            v0.size,
        ),
        X_TURN() - final(b).n() <= X_TURN(),
        U::capped() ==> turn_asked(v0.hist, final(u).view().hist, final(b).asked()),
        flushed(r.1@, r.2@, r.1@.len() - 1),
        crate::told_token::all_told(run@, units@) ==> crate::told_token::all_told(r.1@, r.2@),
{
    hide(units_inv);
    hide(turn_events_ok);
    hide(turn_in);
    hide(turn_out);
    hide(x_turn);
    hide(cids_after);
    hide(timer_due);
    hide(waiting);
    hide(starved);
    hide(nothing_came);
    hide(pools_clash);
    hide(woke_ok);
    hide(slot_looked);
    let ghost v2 = u.view();
    let ghost (p0, q0) = (pool@, more@);
    proof {
        lemma_due_same(v0, v2, now, now);
    }
    let (served, clash, Ghost(runt), Ghost(unitst), Ghost(out1), late) = first_half(u, at, now, pool, more, io, run, units, Tracked(b));
    let ghost vt = u.view();
    let ghost bt = b.n();
    let ghost at1 = b.asked();
    proof {
        if crate::told_token::all_told(run@, units@) {
            crate::told_token::lemma_told_ran(run@, units@, runt, unitst, None);
        }
        lemma_kept_empty(v0.backlog, vt.backlog);
        assert(tokens_synced(vt)) by {
            crate::flushed::lemma_flushed_synced(runt, unitst, runt.len() - 1);
            lemma_explained_len(vt, runt, unitst);
        }
    }
    let (held, Ghost(run4), Ghost(units4), Ghost(din), Ghost(out2), next2, Ghost(last0), Ghost(k)) = second_half(
        u,
        now,
        pool,
        more,
        rx,
        held,
        dgrams_next,
        served,
        clash,
        Ghost(v2),
        Ghost(p0),
        Ghost(ask),
        io,
        Ghost(runt),
        Ghost(unitst),
        Tracked(b),
    );
    let ghost v4 = u.view();
    let ghost mut last = last0;
    proof {
        last = lemma_late_both(vt, v4, now, p0, q0, runt, unitst, run4, units4, last0, late, timer_due(v2, now), dgrams_next, next2);
        lemma_halves_whole((v0, v2, vt, v4), run4, units4, now, (din, out1, out2, k), e1, e2, (bt, b.n(), at1, b.asked()), p0, q0, served, at, U::capped());
        lemma_kept_trans(v0.backlog, vt.backlog, last.fore);
        lemma_halves_fair(v0.backlog, dgrams_next, timer_due(v0, now), last, v4.backlog, next2);
        assert(crate::redue::turn_left(run4, units4, run@.len() - 3, units4.len() as int, now)) by {
            lemma_halves_left(v0, v2, vt, v4, now, e1, p0, q0, served, late, run@, units@, runt, unitst, run4, units4, last, pool@);
        }
    }
    (held, Ghost(run4), Ghost(units4), (next2, late), Ghost(last), Ghost(vt), Ghost(runt), Ghost(unitst))
}

} // verus!
