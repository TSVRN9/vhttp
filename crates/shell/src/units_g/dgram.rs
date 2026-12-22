//! The datagram unit (T1, T6; UNITS-2): the route over the table as it was decides the branch (`dispatch_ok`):
//! delivered to its connection on its path (a new one recorded, or dropped when every path holds another address,
//! aud-s6), a client Initial by its admission (`initial_ok`: a new connection, a Retry sent, or nothing), a Version
//! Negotiation answer sent, a reset candidate handed to its connection, or nothing.
use vstd::array::array_as_slice;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

use super::costs::*;
use super::events::*;
use super::impl_units::*;
use super::needs::*;
use super::state::*;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::{Io, RAND_POOL};
#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;
use super::draw::*;
#[allow(unused_imports)]
use super::routes::*;
#[cfg(verus_keep_ghost)]
use super::tail_view::lemma_slot_hs;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use quic::admission::{initial_parts, retry_params, InitialParts};
use quic::api::p10a::AdmissionApi;
use quic::api_spec::p10a::{Admission, Token};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, token_check, token_view, tp_for};
use quic::api::route::RouteApi;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::path::MAX_PATHS;
use quic::route::{ConnId, Route, MAX_CONNS};
use quic::tp::TransportParams;
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]
use quictls::api::qs_rand;

#[allow(unused_imports)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accepted_ok, qs_ev_cap, receive_step};
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::h3s_event::AppEvent;

verus! {

/// Every path holds another address: the slot's paths are full for `from`.
proof fn lemma_full(a: [Option<Addr>; MAX_PATHS], s: SpecSlot, from: Addr)
    requires
        addrs_ok(a, s.addrs),
        forall|p: int| 0 <= p < MAX_PATHS ==> #[trigger] a@[p] is Some && a@[p] != Some(from),
    ensures
        paths_full(s, from),
{
    assert forall|p: PathId| p < MAX_PATHS implies #[trigger] s.addrs.contains_key(p) && s.addrs[p] != from by {
        assert(a@[p as int] is Some);
        assert(s.addrs.contains_key(p));
        assert(a@[p as int] == Some(s.addrs[p]));
    }
}

/// The last 16 bytes of `d` (a reset candidate's token, RFC 9000 §10.3.1).
fn last16(d: &[u8]) -> (r: [u8; 16])
    requires
        d@.len() >= 16,
    ensures
        r@ == d@.subrange(d@.len() - 16, d@.len() as int),
{
    let n = d.len();
    let mut r = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            n == d@.len(),
            n >= 16,
            forall|j: int| 0 <= j < i ==> r@[j] == d@[n - 16 + j],
        decreases 16 - i,
    {
        r[i] = d[n - 16 + i];
        i += 1;
    }
    assert(r@ =~= d@.subrange(d@.len() - 16, d@.len() as int));
    r
}

/// The transport parameters `tp`, or `d` when there are none.
pub open spec fn tp_or(tp: Option<TransportParams>, d: TransportParams) -> TransportParams {
    match tp {
        Some(t) => t,
        None => d,
    }
}

/// `open`'s calls: the draw, `accept` on the datagram, and `finish`.
pub open spec fn x_open(d: nat) -> nat {
    x_q(d + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_draw() + x_finish()
}

/// The token check and the admission for client Initial `d` (`initial_adm`, `token_of`).
#[verifier::spinoff_prover]
fn gate<'a, S: QsNeeds<'a>, R: RouteApi>(
    u: &UnitsG<'a, S, R>,
    p: &InitialParts,
    Ghost(d): Ghost<Seq<u8>>,
    from: &Addr,
    now: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (Admission, Token<Vec<u8>>))
    requires
        u.inv(),
        d.len() <= MAX_RECV,
        p.token@.len() <= d.len(),
        initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
        old(b).n() >= x_adm(d.len()),
    ensures
        r.0 == initial_adm(u.v@, d, *from, now),
        token_view(r.1) == token_of(u.v@, d, *from, now),
        old(b).n() - final(b).n() <= quic::api::cost::x_conn(d.len() + 19),
{
    hide(token_check);
    let ghost v0 = u.v@;
    proof {
        quic::api::cost::lemma_conn_cost_values();
    }
    let live = MAX_CONNS - u.free.count();
    let (tok, addr) = (p.token.as_slice(), from.b.as_slice());
    proof {
        assert(live == v0.slots.dom().len());
        assert(addr@ == from.b@);
    }
    u.adm.decide(u.hs as u64, live as u64, MAX_CONNS as u64, tok, addr, now, Tracked(b))
}

/// `open_conn`'s new connection `q` is ready for `finish`: its CIDs are among the pool's fresh ones and `d`'s own DCID, and
/// none is routed yet.
#[verifier::spinoff_prover]
proof fn lemma_open_pre<'a, S: QsNeeds<'a>>(
    v0: SpecServer,
    cc: ConnId,
    q: SpecQuicServer,
    d: Seq<u8>,
    now: u64,
    p: Seq<u8>,
    tp: TransportParams,
    ev: Seq<AppEvent>,
)
    requires
        accepted_ok(d, 0, now, rand_of(p), tp, Some(q), ev),
        p.len() == RAND_POOL,
        fresh_pool(p, v0.route, initial_od(d)),
        route_spec(v0.route, d) == quic::route::SpecRoute::NewInitial,
        initial_od(d) is Some,
        routes_ok::<S>(v0.slots, v0.route),
        !v0.slots.contains_key(cc),
    ensures
        tail_pre::<S>(v0.route, cc, q, rand_ranges(rand_of(p)).push(initial_od(d)->Some_0)),
{
    let od0 = initial_od(d)->Some_0;
    S::lemma_issues(arbitrary(), q, d, 0, now, rand_of(p), arbitrary(), ev, arbitrary(), tp, arbitrary(), arbitrary());
    S::lemma_routed(arbitrary(), q, arbitrary(), d, 0, now, rand_of(p), arbitrary(), ev, arbitrary(), tp, arbitrary(),
        arbitrary());
    lemma_od_fresh(d, v0.route);
    lemma_ks_pool(p, v0.route, initial_od(d), rand_ranges(rand_of(p)));
    lemma_ks_push(v0.route, rand_ranges(rand_of(p)), od0);
    lemma_pre_new::<S>(v0, cc, q, rand_ranges(rand_of(p)).push(od0));
}

/// What `open_conn` leaves to `open_new`: `z` is `a` without free slot `cc`, and connection `q` took client Initial `d`.
#[verifier::opaque]
spec fn open_pre<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>,
    z: UnitsG<'a, S, R>,
    cc: ConnId,
    q: SpecQuicServer,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    p: Seq<u8>,
    tp: TransportParams,
    ev: Seq<AppEvent>,
) -> bool {
    &&& a.inv()
    &&& z == (UnitsG { free: z.free, ..a })
    &&& a.hs < RETRY_THRESHOLD
    &&& cc < MAX_CONNS
    &&& !a.v@.slots.contains_key(cc)
    &&& z.free.wf()
    &&& z.free.cap() == MAX_CONNS
    &&& z.free.items().len() + 1 + a.v@.slots.dom().len() == MAX_CONNS
    &&& forall|x: ConnId| x < MAX_CONNS ==> (#[trigger] z.free.items().contains(x as u32) <==> !(a.v@.slots.contains_key(x) || x == cc))
    &&& accepted_ok(d, 0, now, rand_of(p), tp, Some(q), ev)
    &&& p.len() == RAND_POOL
    &&& fresh_pool(p, a.v@.route, initial_od(d))
    &&& route_spec(a.v@.route, d) == quic::route::SpecRoute::NewInitial
    &&& initial_od(d) is Some
    &&& initial_adm(a.v@, d, from, now) is New
    &&& tp_for(tp, a.tp, token_od(a.v@, d, from, now))
}

/// `v0` with the new connection `q` in slot `cc`, and its datagram in the history.
#[verifier::opaque]
spec fn opened_base(v0: SpecServer, cc: ConnId, q: SpecQuicServer, mem: nat, d: Seq<u8>, from: Addr, now: u64) -> SpecServer {
    SpecServer {
        slots: v0.slots.insert(cc, SpecSlot { q, mem, addrs: Map::empty().insert(0, from), started: now }),
        hist: v0.hist.push(Ev::Recv { now, from, bytes: d }),
        size: v0.size + 1,
        ..v0
    }
}

/// A slot for new connection `q`: its path 0 is the client's address.
fn new_slot<'a, S: QsNeeds<'a>>(q: S, from: Addr) -> (g: SlotG<S>)
    ensures
        g.q == q,
        !g.hshake,
        addrs_ok(g.addrs, Map::empty().insert(0, from)),
{
    let mut addrs: [Option<Addr>; MAX_PATHS] = [None; MAX_PATHS];
    addrs[0] = Some(from);
    SlotG { q, addrs, hshake: false }
}

/// `open_new`'s state before `finish`: `z` is `a` without its free slot `cc`, and `base0` is `a`'s view with the new slot.
#[verifier::spinoff_prover]
proof fn lemma_open_holed<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>,
    z: UnitsG<'a, S, R>,
    cc: ConnId,
    g: SlotG<S>,
    base0: SpecServer,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    p: Seq<u8>,
    tp: TransportParams,
    ev: Seq<AppEvent>,
)
    requires
        open_pre(a, z, cc, g.q.view(), d, from, now, p, tp, ev),
        g.q.wf(),
        !g.hshake,
        addrs_ok(g.addrs, Map::empty().insert(0, from)),
        base0 == opened_base(a.v@, cc, g.q.view(), g.q.mem_len(), d, from, now),
    ensures
        holed(a, z, cc, g, false, base0),
        base0.slots.dom().len() <= MAX_CONNS,
        tail_pre::<S>(a.v@.route, cc, g.q.view(), rand_ranges(rand_of(p)).push(initial_od(d)->Some_0)),
{
    reveal(opened_base);
    reveal(open_pre);
    let v0 = a.v@;
    S::lemma_paths(g.q.view(), g.q.view(), 0);
    quictls::api::lemma_hs_dl(g.q.view(), g.q.view());
    lemma_open_pre::<S>(v0, cc, g.q.view(), d, now, p, tp, ev);
    assert(base0.hist.take(v0.hist.len() as int) =~= v0.hist);
    assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
    assert(!handshakes(v0).contains(cc));
    assert(z.slots@ =~= a.slots@.update(cc as int, None));
}

/// `open_new`'s first state `s1`, just after the new connection's first step, is what `dispatch_ok` asks for `d`.
#[verifier::spinoff_prover]
proof fn lemma_open_ok<'a, S: QsNeeds<'a>, R: RouteApi>(
    a: UnitsG<'a, S, R>,
    z: UnitsG<'a, S, R>,
    base0: SpecServer,
    q: SpecQuicServer,
    mem: nat,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    p: Seq<u8>,
    tp: TransportParams,
    ev: Seq<AppEvent>,
    cc: ConnId,
    s1: SpecServer,
)
    requires
        open_pre(a, z, cc, q, d, from, now, p, tp, ev),
        base0 == opened_base(a.v@, cc, q, mem, d, from, now),
        base0.slots.dom().len() <= MAX_CONNS,
        s1.slots[cc].q == q,
        s1.route == base0.route,
        s1.slots.dom() == base0.slots.dom(),
        s1.slots[cc].addrs == base0.slots[cc].addrs,
        s1.slots[cc].started == base0.slots[cc].started,
        s1.hist == base0.hist,
        units_frame(a.v@, s1, Some(cc)),
    ensures
        dispatch_ok(a.v@, d, from, now, rand_of(p), s1),
        admitted_ok(a.v@, s1),
{
    reveal(opened_base);
    reveal(open_pre);
    let v0 = a.v@;
    assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
    assert(base0.slots.dom().contains(cc));
    assert(accepted(v0, d, from, now, rand_of(p), s1));
    assert forall|c: ConnId| #[trigger] s1.slots.contains_key(c) && !v0.slots.contains_key(c) implies handshakes(v0).len()
        < RETRY_THRESHOLD by {
        assert(base0.slots.dom().contains(c));
    }
}

impl<'a, S: QsNeeds<'a>, R: RouteApi> UnitsG<'a, S, R> {
    /// `Units::on_datagram`.
    pub fn datagram<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut [u8; RAND_POOL],
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_datagram(d@.len() as nat, old(self).v@.size),
        ensures
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_datagram(d@.len() as nat, old(self).v@.size),
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost b0 = b.n();
        proof {
            lemma_drawn_refl(rnd@);
            lemma_unit_covers(d@.len() as nat, v0.size);
            self.route.lemma_wf();
            lemma_route_size(self.route.view());
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
        }
        let rt = self.route.lookup(d, Tracked(b));
        match rt {
            Route::Existing(c) => {
                if c < MAX_CONNS as u64 && self.slots[c as usize].is_some() {
                    self.existing(c as usize, d, from, now, rnd, Tracked(b))
                } else {
                    proof {
                        if v0.slots.contains_key(c) {
                            assert(self.slots@[c as int] is Some);
                        }
                    }
                    self.no_slot(Ghost(recv))
                }
            },
            Route::NewInitial => self.initial(d, from, now, rnd, io, Tracked(b)),
            Route::VersionNegotiation(v) => {
                let ok = io.send(v.as_slice(), from);
                let ghost h = recv.push(Ev::Sent { now, to: from, bytes: v@, ok });
                proof {
                    assert(h.take(v0.hist.len() as int) =~= v0.hist);
                    assert(h.take(recv.len() as int) =~= recv);
                }
                self.no_slot(Ghost(h))
            },
            Route::Reset(c) => {
                if c < MAX_CONNS as u64 && self.slots[c as usize].is_some() {
                    self.reset(c as usize, d, from, now, Tracked(b))
                } else {
                    proof {
                        if v0.slots.contains_key(c) {
                            assert(self.slots@[c as int] is Some);
                        }
                    }
                    self.no_slot(Ghost(recv))
                }
            },
            Route::Drop => self.no_slot(Ghost(recv)),
        }
    }

    /// `existing`'s delivery once path `p` is chosen and the pool drawn fresh: `receive` on slot `c` (`g`, out of the
    /// table), the path recorded, then `finish`.
    #[verifier::spinoff_prover]
    fn deliver(
        &mut self,
        c: usize,
        g: SlotG<S>,
        p: usize,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &[u8; RAND_POOL],
        Ghost(a): Ghost<Self>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            a.inv(),
            c < MAX_CONNS,
            a.slots@[c as int] == Some(g),
            old(self).slots@ == a.slots@.update(c as int, None),
            old(self).cfg == a.cfg && old(self).tp == a.tp && old(self).names == a.names && old(self).adm == a.adm && old(self).route == a.route && old(self).timers == a.timers,
            old(self).v == a.v && old(self).backlog == a.backlog && old(self).free == a.free && old(self).hs == a.hs,
            route_spec(a.v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            p < MAX_PATHS && (g.addrs@[p as int] == Some(from) || g.addrs@[p as int] is None),
            fresh_pool(rnd@, a.v@.route, None),
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + x_finish(),
        ensures
            final(self).inv(),
            dispatch_ok(a.v@, d@, from, now, rand_of(rnd@), r.2@[0]),
            admitted_ok(a.v@, r.2@[0]),
            unit_end(a.v@, r, final(self).v@),
            old(b).n() - final(b).n() + SHELL_OPS <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + x_finish(),
    {
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        let ghost s0 = v0.slots[cc];
        let mut g = g;
        proof {
            assert(v0.slots.contains_key(cc));
            assert(slot_ok(a.slots@[c as int]->Some_0, s0));
        }
        let rr = pool_rand(rnd);
        let ghost q0 = g.q.view();
        proof {
            g.q.lemma_wf();
            g.q.lemma_wf();
            lemma_q_le(
                d@.len() + quictls::api::qs_events(q0),
                d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat,
                g.q.mem_len(),
            );
        }
        let ev = g.q.receive(d, p as u64, now, &rr, Tracked(b));
        let ghost ks = rand_ranges(rand_of(rnd@));
        proof {
            assert(receive_step(q0, d@, p as u64, now, qs_rand(rr), g.q.view(), ev@));
            quictls::api::lemma_hs_dl(q0, g.q.view());
            lemma_slot_hs(v0, cc, g.q.view());
            assert(tail_pre::<S>(v0.route, cc, g.q.view(), ks)) by {
                assert(q0 == v0.slots[cc].q);
                S::lemma_routed(q0, g.q.view(), arbitrary(), d@, p as u64, now, qs_rand(rr), arbitrary(), ev@,
                    arbitrary(), arbitrary(), arbitrary(), arbitrary());
                S::lemma_issues(q0, g.q.view(), d@, p as u64, now, qs_rand(rr), arbitrary(), ev@, arbitrary(),
                    arbitrary(), arbitrary(), arbitrary());
                lemma_ks_pool(rnd@, v0.route, None, ks);
                lemma_pre_slot::<S>(v0, cc, g.q.view(), ks);
            }
        }
        let ghost a0 = g.addrs;
        g.addrs[p] = Some(from);
        let ghost sl = SpecSlot { q: g.q.view(), mem: g.q.mem_len(), addrs: s0.addrs.insert(p as u64, from), started: s0.started };
        let ghost base0 = SpecServer { slots: v0.slots.insert(cc, sl), hist: recv, ..v0 };
        proof {
            assert(receive_step(q0, d@, p as u64, now, qs_rand(rr), g.q.view(), ev@));
            S::lemma_paths(q0, g.q.view(), p as u64);
            assert forall|x: PathId| #[trigger] sl.addrs.contains_key(x) <==> (x < MAX_PATHS && g.addrs@[x as int] is Some) by {
                if x != p as u64 && x < MAX_PATHS {
                    assert(g.addrs@[x as int] == a0@[x as int]);
                }
            }
            assert forall|x: PathId| #[trigger] sl.addrs.contains_key(x) implies g.addrs@[x as int] == Some(sl.addrs[x]) by {
                if x != p as u64 {
                    assert(g.addrs@[x as int] == a0@[x as int]);
                }
            }
            assert(addrs_ok(g.addrs, sl.addrs));
            assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
            assert(handshakes(v0).contains(cc) == g.hshake);
        }
        proof {
            assert(a.inv() && c < MAX_CONNS);
            assert(self.slots@ == a.slots@.update(c as int, None));
            assert(self.cfg == a.cfg && self.tp == a.tp && self.names == a.names && self.adm == a.adm && self.route == a.route && self.timers == a.timers);
            assert(self.v == a.v);
            assert(self.backlog.wf() && self.backlog.cap() == MAX_CONNS && self.backlog.items() == a.backlog.items());
            assert(self.free.wf() && self.free.cap() == MAX_CONNS);
            assert(self.free.items().len() + base0.slots.dom().len() == MAX_CONNS);
            assert(forall|d: ConnId| d < MAX_CONNS ==> (#[trigger] self.free.items().contains(d as u32) <==> !base0.slots.contains_key(d)));
            assert(self.hs == a.hs);
            assert(g.hshake == handshakes(a.v@).contains(cc));
            assert(g.q.wf());
            assert(addrs_ok(g.addrs, base0.slots[cc].addrs));
            assert(S::qs_paths(g.q.view()).subset_of(base0.slots[cc].addrs.dom()));
            assert(base0.cfg == a.v@.cfg && base0.last_now == a.v@.last_now);
            assert(base0.slots.contains_key(cc) && base0.slots.dom() == a.v@.slots.dom().insert(cc));
            assert(forall|d: ConnId| d != cc && #[trigger] a.v@.slots.contains_key(d) ==> base0.slots[d] == a.v@.slots[d]);
            assert(base0.timers == a.v@.timers && base0.route == a.v@.route && base0.backlog == a.v@.backlog);
            assert(base0.size == base0.slots.dom().len());
            assert(base0.slots.dom().len() <= MAX_CONNS);
            assert(base0.hist.len() >= a.v@.hist.len() && base0.hist.take(a.v@.hist.len() as int) == a.v@.hist);
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            let s1 = r.2@[0];
            assert(path_of(s0, from, p as u64, s1.slots[cc]));
            assert(receive_step(s0.q, d@, p as u64, now, rand_of(rnd@), s1.slots[cc].q, ev@));
            assert(delivered(v0, cc, d@, from, now, rand_of(rnd@), s1));
            assert(s1.slots.dom() =~= v0.slots.dom());
            assert(admitted_ok(v0, s1));
        }
        r
    }

    /// The route names existing slot `c`: `receive` on the path `from` takes, or nothing when every path holds
    /// another address.
    #[verifier::spinoff_prover]
    fn existing(
        &mut self,
        c: usize,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut [u8; RAND_POOL],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Existing(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_draw() + x_finish(),
        ensures
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + x_draw() + x_finish(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(v0.slots.contains_key(cc));
            lemma_drawn_refl(rnd@);
            quictls::api::lemma_qs_cost_values();
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(recv));
            },
        };
        let ghost s0 = v0.slots[cc];
        match path_for(&g.addrs, &from, Tracked(b)) {
            None => {
                proof {
                    assert(slot_ok(a.slots@[c as int]->Some_0, s0));
                    assert(addrs_ok(g.addrs, s0.addrs));
                    lemma_full(g.addrs, s0, from);
                }
                self.set_slot(c, Some(g), Tracked(b));
                proof {
                    assert(self.slots@ =~= a.slots@);
                    assert(recv.take(v0.hist.len() as int) =~= v0.hist);
                }
                self.no_slot(Ghost(recv))
            },
            Some(p) => {
                let ghost p0 = rnd@;
                let none: Option<Vec<u8>> = None;
                if !draw(rnd, &self.route, &none, Tracked(b)) {
                    self.set_slot(c, Some(g), Tracked(b));
                    proof {
                        assert(self.slots@ =~= a.slots@);
                        assert(recv.take(v0.hist.len() as int) =~= v0.hist);
                    }
                    let r = self.no_slot(Ghost(recv));
                    proof {
                        assert(draw_od(v0.route, d@) == od_view(none));
                        assert(starved(p0, v0.route, draw_od(v0.route, d@)));
                        assert(unit_step(v0, Unit::Dropped { d: d@, from, now, pool: p0 }, r.2@[0]));
                        assert(admitted_ok(v0, r.2@[0]));
                    }
                    return r;
                }
                self.deliver(c, g, p, d, from, now, rnd, Ghost(a), Tracked(b))
            },
        }
    }

    /// A client Initial that matches no connection: its token checked and the admission decided (`initial_adm`,
    /// `AdmissionApi::decide`) before any connection is made; then nothing, a Retry, or `open`.
    #[verifier::spinoff_prover]
    fn initial<I: Io>(
        &mut self,
        d: &[u8],
        from: Addr,
        now: u64,
        rnd: &mut [u8; RAND_POOL],
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::NewInitial,
            d@.len() <= MAX_RECV,
            old(b).n() >= x_adm(d@.len() as nat) + x_open(d@.len() as nat),
        ensures
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_adm(d@.len() as nat) + x_open(d@.len() as nat),
    {
        proof {
            lemma_drawn_refl(rnd@);
            lemma_od_fresh(d@, self.v@.route);
            quic::api::cost::lemma_conn_cost_values();
        }
        let p = match initial_parts(d) {
            Some(p) => p,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(self.v@.hist));
            },
        };
        let (a, t) = gate(self, &p, Ghost(d@), &from, now, Tracked(b));
        match a {
            Admission::Refuse => self.nothing(Ghost(d@), from, now, Ghost(rand_of(rnd@))),
            Admission::Retry => self.retry(&p, Ghost(d@), from, now, rnd, io, Tracked(b)),
            Admission::New => {
                if self.hs >= RETRY_THRESHOLD {
                    return self.nothing(Ghost(d@), from, now, Ghost(rand_of(rnd@)));
                }
                match t {
                    Token::Valid(o) => {
                        let tp = retry_params(&self.tp, o);
                        self.open_conn(d, p.dcid, from, now, rnd, Some(tp), Tracked(b))
                    },
                    _ => self.open_conn(d, p.dcid, from, now, rnd, None, Tracked(b)),
                }
            },
        }
    }

    /// Client Initial `d` answered with nothing: refused by its admission (`initial_ok`), or under `allowed_refuse_err`.
    #[verifier::spinoff_prover]
    fn nothing(&mut self, Ghost(d): Ghost<Seq<u8>>, from: Addr, now: u64, Ghost(rnd): Ghost<SpecRand>) -> (r: UnitOut)
        requires
            old(self).inv(),
            route_spec(old(self).v@.route, d) == quic::route::SpecRoute::NewInitial,
            ({
                let a = initial_adm(old(self).v@, d, from, now);
                a is Refuse || a is New && old(self).hs >= RETRY_THRESHOLD
            }),
        ensures
            final(self).inv(),
            dispatch_ok(old(self).v@, d, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
    {
        let ghost v0 = self.v@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            lemma_od_fresh(d, v0.route);
        }
        self.no_slot(Ghost(recv))
    }

    /// The Retry for client Initial `d` (RFC 9000 §8.1.2, §17.2.5): a fresh CID drawn as its Source Connection ID, the
    /// packet built and sent (`retry_sent`), no state kept.
    #[verifier::spinoff_prover]
    fn retry<I: Io>(
        &mut self,
        p: &InitialParts,
        Ghost(d): Ghost<Seq<u8>>,
        from: Addr,
        now: u64,
        rnd: &mut [u8; RAND_POOL],
        io: &mut I,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            route_spec(old(self).v@.route, d) == quic::route::SpecRoute::NewInitial,
            d.len() <= MAX_RECV,
            initial_of(d) == Some((p.dcid@, p.scid@, p.token@)),
            p.dcid@.len() <= 20 && p.scid@.len() <= 20,
            initial_adm(old(self).v@, d, from, now) is Retry,
            old(b).n() >= x_draw() + quic::api::cost::x_conn(256) + 0x100,
        ensures
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_draw() + quic::api::cost::x_conn(256) + 0x100,
    {
        let ghost v0 = self.v@;
        let ghost p0 = rnd@;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            self.route.lemma_wf();
            lemma_od_fresh(d, v0.route);
        }
        let od = Some(slice_to_vec(p.dcid.as_slice()));
        if !draw(rnd, &self.route, &od, Tracked(b)) {
            let r = self.no_slot(Ghost(recv));
            proof {
                assert(draw_od(v0.route, d) == od_view(od));
                assert(starved(p0, v0.route, draw_od(v0.route, d)));
                assert(unit_step(v0, Unit::Dropped { d, from, now, pool: p0 }, r.2@[0]));
            }
            return r;
        }
        let scid = slice_subrange(array_as_slice(rnd), 0, 8);
        let ghost rs = rand_of(rnd@);
        proof {
            assert(scid@ =~= retry_scid(rs));
            assert(scid@ =~= cand(rnd@, 0));
        }
        let n = 65 + p.scid.len() + 8 + p.dcid.len() + 19;
        tick(Tracked(b), (n + 1) as u64);
        let mut out: CapVec<u8> = CapVec::new(n);
        // the last time whose expiry a u64 holds (`retry_stamp`)
        let at = if now <= u64::MAX - 10_000_000 {
            now
        } else {
            u64::MAX - 10_000_000
        };
        self.adm.retry(p.scid.as_slice(), scid, p.dcid.as_slice(), from.b.as_slice(), at, &mut out, Tracked(b));
        proof {
            out.lemma_wf();
            assert(Seq::<u8>::empty() + out@ =~= out@);
        }
        let pkt = out.as_slice();
        let ok = io.send(pkt, from);
        let ghost h = recv.push(Ev::Sent { now, to: from, bytes: pkt@, ok });
        proof {
            assert(h.take(v0.hist.len() as int) =~= v0.hist);
            assert(h.take(recv.len() as int) =~= recv);
        }
        let r = self.no_slot(Ghost(h));
        proof {
            assert(retry_sent(v0, d, from, now, rs, r.2@[0]));
        }
        r
    }

    /// `open_conn`'s end, once the connection took `d` as `q`: into free slot `c`, already off the free list (split for the
    /// rlimit). `a` is the state before, `rnd` the pool drawn.
    #[verifier::spinoff_prover]
    fn open_new(
        &mut self,
        c: usize,
        q: S,
        ev: CapVec<AppEvent>,
        d: &[u8],
        from: Addr,
        now: u64,
        Ghost(rnd): Ghost<Seq<u8>>,
        Ghost(tpg): Ghost<TransportParams>,
        Ghost(a): Ghost<Self>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            open_pre(a, *old(self), c as u64, q.view(), d@, from, now, rnd, tpg, ev@),
            c < MAX_CONNS,
            q.wf(),
            ev.wf(),
            ev.cap() <= qs_ev_cap(),
            old(b).n() >= x_finish(),
        ensures
            final(self).inv(),
            dispatch_ok(a.v@, d@, from, now, rand_of(rnd), r.2@[0]),
            admitted_ok(a.v@, r.2@[0]),
            unit_end(a.v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_finish(),
    {
        let ghost v0 = a.v@;
        let ghost cc = c as u64;
        let g = new_slot(q, from);
        let ghost base0 = opened_base(v0, cc, g.q.view(), g.q.mem_len(), d@, from, now);
        let ghost z = *self;
        let ghost ks = rand_ranges(rand_of(rnd)).push(initial_od(d@)->Some_0);
        let ghost g0 = g;
        proof {
            lemma_open_holed(a, *self, cc, g, base0, d@, from, now, rnd, tpg, ev@);
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            lemma_open_ok(a, z, base0, g0.q.view(), g0.q.mem_len(), d@, from, now, rnd, tpg, ev@, cc, r.2@[0]);
        }
        r
    }

    /// A new connection for client Initial `d` (`dcid` its DCID) on path 0 in a free slot, with parameters `tp` (after a
    /// Retry; `None`: the server's own), or nothing when the connection refuses it.
    #[verifier::spinoff_prover]
    fn open_conn(
        &mut self,
        d: &[u8],
        dcid: Vec<u8>,
        from: Addr,
        now: u64,
        rnd: &mut [u8; RAND_POOL],
        tp: Option<TransportParams>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: UnitOut)
        requires
            old(self).inv(),
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::NewInitial,
            initial_od(d@) == Some(dcid@),
            initial_adm(old(self).v@, d@, from, now) is New,
            old(self).hs < RETRY_THRESHOLD,
            tp_for(
                tp_or(tp, old(self).tp),
                old(self).tp,
                token_od(old(self).v@, d@, from, now),
            ),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_open(d@.len() as nat),
        ensures
            final(self).inv(),
            drawn_pool(final(rnd)@, old(rnd)@),
            dispatch_ok(old(self).v@, d@, from, now, rand_of(final(rnd)@), r.2@[0]) || unit_ok(
                old(self).v@,
                Unit::Dropped { d: d@, from, now, pool: old(rnd)@ },
                r.2@[0],
            ),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_open(d@.len() as nat),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost tpg = tp_or(tp, self.tp);
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
        }
        let od = Some(dcid);
        let ghost p0 = rnd@;
        proof {
            a.route.lemma_wf();
            assert(draw_od(v0.route, d@) == od_view(od));
        }
        if !draw(rnd, &self.route, &od, Tracked(b)) {
            let r = self.no_slot(Ghost(recv));
            proof {
                assert(starved(p0, v0.route, draw_od(v0.route, d@)));
                assert(unit_step(v0, Unit::Dropped { d: d@, from, now, pool: p0 }, r.2@[0]));
                assert(admitted_ok(v0, r.2@[0]));
            }
            return r;
        }
        proof {
            assert(a.free.items().len() > 0);
        }
        let s = match self.free.pop(Tracked(b)) {
            Some(s) => s,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(recv));
            },
        };
        let c = s as usize;
        let ghost cc = c as u64;
        proof {
            a.free.lemma_unique();
            assert(a.free.items()[0] == s);
            assert(s < MAX_CONNS);
            assert(a.free.items().contains(s));
            assert((cc as u32) == s);
            assert(a.free.items().contains(cc as u32));
            assert(!v0.slots.contains_key(cc));
            assert(!self.free.items().contains(s));
            lemma_free_popped(a.free.items(), self.free.items(), v0.slots.dom(), cc);
        }
        let rr = pool_rand(rnd);
        proof {
            lemma_q_le(d@.len() as nat, d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat, 0);
        }
        let tpr = match &tp {
            Some(t) => t,
            None => &self.tp,
        };
        let (qo, ev) = S::accept(self.cfg, d, 0, now, &rr, tpr, Tracked(b));
        match qo {
            None => {
                let ghost f1 = self.free.items();
                proof {
                    lemma_envelope_values();
                    lemma_ev_drop_values();
                }
                drop_events(ev, QS_EV_CAP, Tracked(b));
                self.free.push(s, Tracked(b));
                proof {
                    assert(f1 == a.free.items().drop_first());
                    assert(self.free.items() == a.free.items().drop_first().push(a.free.items()[0]));
                    lemma_rotate_contains(a.free.items());
                    assert(accepted_ok(d@, 0, now, rand_of(rnd@), tpg, None, ev@));
                    assert forall|x: ConnId| x < MAX_CONNS implies (#[trigger] self.free.items().contains(x as u32)
                        <==> !v0.slots.contains_key(x)) by {
                        if x != cc {
                            assert(self.free.items().contains(x as u32) == a.free.items().contains(x as u32));
                        }
                    }
                }
                self.no_slot(Ghost(recv))
            },
            Some(q) => {
                proof {
                    assert(self.free.items() == a.free.items().drop_first());
                    assert(open_pre(a, *self, c as u64, q.view(), d@, from, now, rnd@, tpg, ev@)) by {
                        reveal(open_pre);
                    }
                }
                self.open_new(c, q, ev, d, from, now, Ghost(rnd@), Ghost(tpg), Ghost(a), Tracked(b))
            },
        }
    }

    /// A reset candidate for existing slot `c` (RFC 9000 §10.3.1): its last 16 bytes to the connection.
    fn reset(&mut self, c: usize, d: &[u8], from: Addr, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: UnitOut)
        requires
            old(self).inv(),
            c < MAX_CONNS,
            old(self).slots@[c as int] is Some,
            route_spec(old(self).v@.route, d@) == quic::route::SpecRoute::Reset(c as u64),
            d@.len() <= MAX_RECV,
            old(b).n() >= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat) + quictls::api::mem_qs() + x_finish(),
        ensures
            final(self).inv(),
            forall|rnd: SpecRand| dispatch_ok(old(self).v@, d@, from, now, rnd, r.2@[0]),
            admitted_ok(old(self).v@, r.2@[0]),
            unit_end(old(self).v@, r, final(self).v@),
            old(b).n() - final(b).n() <= x_q(d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat)
                + x_finish(),
    {
        let ghost a = *self;
        let ghost v0 = self.v@;
        let ghost cc = c as u64;
        let ghost recv = v0.hist.push(Ev::Recv { now, from, bytes: d@ });
        proof {
            assert(v0.slots.contains_key(cc));
            assert(d@.len() >= 16) by {
                reveal_with_fuel(quic::route::rfc_route, 1);
            }
        }
        let tmp = self.take_slot(c, Tracked(b));
        let mut g = match tmp {
            Some(g) => g,
            None => {
                proof {
                    assert(false);
                }
                return self.no_slot(Ghost(recv));
            },
        };
        let tail = last16(d);
        let ghost q0 = g.q.view();
        proof {
            g.q.lemma_wf();
            g.q.lemma_wf();
            lemma_q_le(
                quictls::api::qs_events(q0) + quic::conn::B_PUMP as nat,
                d@.len() + QS_EVENTS_CAP as nat + quic::conn::B_PUMP as nat,
                g.q.mem_len(),
            );
        }
        let ev = g.q.on_reset_candidate(&tail, now, Tracked(b));
        let ghost s0 = v0.slots[cc];
        let ghost base0 = SpecServer {
            slots: v0.slots.insert(cc, SpecSlot { q: g.q.view(), mem: g.q.mem_len(), ..s0 }),
            hist: recv,
            ..v0
        };
        proof {
            assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(q0, g.q.view(), tail@, now, Seq::empty(), ev@));
            assert(quictls::api::qs_reset_step(q0, tail@, now, g.q.view(), ev@));
            S::lemma_paths(q0, g.q.view(), 0);
            g.q.lemma_wf();
            assert(quic::h3_server_api::h3s_held_ok(g.q.view().h3s));
            quictls::api::lemma_hs_dl(q0, g.q.view());
            lemma_slot_hs(v0, cc, g.q.view());
            assert(base0.slots.dom() =~= v0.slots.dom().insert(cc));
            assert(recv.take(v0.hist.len() as int) =~= v0.hist);
            assert(slot_ok(a.slots@[c as int]->Some_0, s0));
            assert(handshakes(v0).contains(cc) == g.hshake);
        }
        let ghost ks = Seq::<Seq<u8>>::empty();
        proof {
            assert(tail_pre::<S>(v0.route, cc, g.q.view(), ks)) by {
                S::lemma_routed(q0, g.q.view(), arbitrary(), tail@, arbitrary(), now, arbitrary(), arbitrary(), ev@,
                    arbitrary(), arbitrary(), arbitrary(), arbitrary());
                S::lemma_issues(q0, g.q.view(), tail@, arbitrary(), now, arbitrary(), arbitrary(), ev@, arbitrary(),
                    arbitrary(), arbitrary(), arbitrary());
                assert(ks_fresh(v0.route, ks));
                lemma_pre_slot::<S>(v0, cc, g.q.view(), ks);
            }
        }
        let r = self.finish(c, g, false, ev, Ghost(a), Ghost(base0), Ghost(ks), Tracked(b));
        proof {
            let s1 = r.2@[0];
            assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(
                s0.q,
                s1.slots[cc].q,
                d@.subrange(d@.len() - 16, d@.len() as int),
                now,
                Seq::empty(),
                ev@,
            ));
            assert(s1.slots.dom() =~= v0.slots.dom());
            assert(admitted_ok(v0, s1));
        }
        r
    }
}

} // verus!
