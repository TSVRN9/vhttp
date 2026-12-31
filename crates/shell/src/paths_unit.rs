//! The entries that a datagram put into the log, of a connection that may have several paths (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): `home_log::lemma_unit_level`'s induction over the weave, with `paths_packet`'s `view_all` and `ledger` in
//! place of `home::sync`. After the entries, every path has the round trip of the acts woven so far and every space recovery still uses
//! has in flight what they have not decided. Of each packet what only the run of the connection can say is a premise (`pkt_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, decided, lemma_agrees_as, lemma_idle_acts, sent_by};
use crate::exact::*;
use crate::fated::tp_is;
use crate::heard::{count, kept};
use crate::heard_step::act_of;
use crate::home::{lemma_mute_add, lemma_mute_push};
use crate::home_ack::{apart_all, lemma_run_idle, lemma_run_split};
use crate::amps::no_drop;
#[cfg(verus_keep_ghost)]
use crate::paths_q_ack::{lemma_ack_queue, lemma_idle_steps, lemma_queue_upto, lemma_queued_push, queued};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::detects;
use crate::paths_agree::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::pkt_end;
use crate::strip::{blank, strip};
use crate::paths_resp::frame_agree;
use quic::path::Paths;
use crate::home_log::{lemma_answers_got, lemma_nth_first, lemma_nth_from, lemma_tp_same};
use crate::judged_run::{lemma_judged_add, lemma_nth_mono};
use crate::master::*;
use crate::paths_fated::*;
use crate::paths_win::lemma_cc_flat;
use crate::paths_packet::*;
#[cfg(verus_keep_ghost)]
use crate::paths_packet::packet_at;
use crate::paths_view::lemma_old_push;
use crate::paths_walk::*;
#[cfg(verus_keep_ghost)]
use crate::paths_walk::no_path;
use crate::recs::{flights, tied};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_sents_grow, lemma_sents_take};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_idle, lemma_idle_refl, ld_frames, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{lemma_frames_led, no_answer};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{lemma_frames_count, lemma_idle_count, lemma_rest_range, lemma_steps_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
use quic::datagram::{PathId, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, tls_fold};
use quictls::glue::TlsCall;

verus! {

/// A datagram's entries: the history `r` after the unit, the table `m`, the acts `b` of the life `l` before the unit, which recovery's
/// steps had reached step `o`; the entries of `log` from the `n0`th, whose steps begin where `c` ends, at time `now`, the datagram
/// `h[at]` and TLS's draw `h[rd]`; `cnt` of `b` are not recovery's.
pub struct Dg {
    pub h: Seq<Ev>,
    pub cfg: SpecConfig,
    pub l: Life,
    pub r: LdRun,
    pub m: Map<PathId, Addr>,
    pub o: int,
    pub b: Seq<Act>,
    pub c: LdRun,
    pub log: Seq<TlsCall>,
    pub n0: nat,
    pub at: int,
    pub rd: int,
    pub cnt: nat,
    pub now: u64,
    /// The path whose time threshold the datagram's loss passes read: the one the connection was on as it arrived
    /// (`quictls::qsg::rans::lemma_read_receive`).
    pub w: PathId,
    /// Recovery's history and the path table before each of the entries, and after the last (`qs_ran::lemma_moved_states`).
    pub ts: Seq<(LdRun, Paths)>,
    /// The handshake's path, and the datagram's.
    pub hs: PathId,
    pub path: PathId,
}

impl Dg {
    /// The acts of the entries before the `k`th.
    pub open spec fn xs(&self, k: int) -> Seq<Act> {
        log_acts(self.log, self.n0 as int, k, self.at, self.rd, self.cnt)
    }

    pub open spec fn all(&self) -> Seq<Act> {
        self.xs(self.log.len() as int)
    }

    /// The acts of the whole life up to them.
    pub open spec fn laid(&self, k: int) -> Seq<Act> {
        weave(self.r, self.m, false, self.o, self.b, self.all(), self.xs(k).len() as int)
    }

    /// Where entry `k` begins, and the one before it ended.
    pub open spec fn state(&self, k: int) -> (LdRun, Paths) {
        self.ts[k - self.n0]
    }

    pub open spec fn time(&self) -> u64 {
        clamped(self.now, self.c.now_state().clock)
    }

    /// The acts where the entries begin: those before the unit, and what the steps up to `c`'s end decided, of no frame.
    pub open spec fn head_acts(&self) -> Seq<Act> {
        self.b + run_acts(self.r, self.m, self.o, self.c.steps.len() as int)
    }

    /// The history, the table and the log.
    #[verifier::opaque]
    pub open spec fn turn_runs(&self) -> bool {
        &&& ld_ok(self.r)
        &&& 0 <= self.o <= self.c.steps.len()
        &&& self.r.grew(self.c)
        &&& no_path(self.c, self.r)
        &&& addrs_apart(self.m)
        &&& self.m.contains_key(self.w)
        &&& ld_on(self.c, self.r, self.w)
        &&& self.r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0
        &&& self.n0 <= self.log.len()
        &&& acts_ok(self.cfg.chains, self.l.tp, self.log)
        &&& forall|k: int| 0 <= k <= self.log.len() ==> tls_fold(self.cfg.chains, self.l.tp, #[trigger] self.log.take(k)).1 == answers(self.log.take(k))
        &&& forall|k: int| self.n0 <= k < self.log.len() && (#[trigger] self.log[k]) is Fed ==> self.log[k]->Fed_rand == tls_rand(self.h, self.rd)
        // the states the entries passed through
        &&& self.ts.len() == self.log.len() - self.n0 + 1
        &&& self.ts[0].0 == self.c
        &&& forall|k: int| self.n0 <= k < self.log.len() ==> entry_moved(self.state(k).0, self.state(k + 1).0, self.state(k).1, self.state(k + 1).1, self.log.take(k),
            #[trigger] self.log[k], self.now, self.hs, self.path) && entry_ran(self.state(k).0, self.state(k + 1).0, self.log.take(k), self.log[k], self.now)
        &&& ld_idle(self.ts.last().0, self.r)
        // a packet processed: the table has the datagram's path, to the datagram's address
        &&& forall|k: int| self.n0 <= k < self.log.len() && (#[trigger] self.log[k]) is Got ==> self.m.contains_key(self.path) && self.m[self.path] == ev_peer(self.h[self.at])
    }

    /// What holds where the entries begin.
    #[verifier::opaque]
    pub open spec fn begun(&self) -> bool {
        let a = self.head_acts();
        &&& self.b.len() > 0
        &&& a.len() > 0
        &&& view_all(self.h, self.cfg, self.l, a, self.c.now_state(), self.m)
        &&& ledger(self.h, a, self.r, self.c.steps.len() as int, self.m)
        &&& time_of(self.h, a) == self.time()
        &&& tls(self.h, self.cfg, self.l, a) == tls_fold(self.cfg.chains, self.l.tp, self.log.take(self.n0 as int))
        &&& nameds(self.r.steps.take(self.c.steps.len() as int)) == nameds(self.r.steps.take(self.o))
        &&& apart_all(pkts(self.h, a))
        &&& forall|i: int| 0 <= i < pkts(self.h, a).len() && (#[trigger] pkts(self.h, a)[i]).counts ==> pkts(self.h, a)[i].eliciting
    }

    /// What the run of the connection is to say of each packet entered, between the states it took the server through.
    #[verifier::opaque]
    pub open spec fn all_held(&self) -> bool {
        forall|k: int| self.n0 <= k < self.log.len() && (#[trigger] self.log[k]) is Got ==> pkt_held(self.h, self.cfg, self.l, self.laid(k),
            moved(self.laid(k), self.all()[self.xs(k).len() as int]), self.m, self.w, self.state(k).0, self.state(k + 1).0, self.now,
            ack_tp_in(self.log.take(k).take(self.log[k]->Got_seen as int)))
    }
}

/// What is left of `all_held`, of each packet entered: the road hypothesis (`m[w]` is where the acts have the connection,
/// RFC 9002 §6.1.2, row mm-path-act), and of a 1-RTT packet that no answer is lost at any of its frames (`paths_agree::pkt_kept`,
/// row mm-past-full).
#[verifier::opaque]
pub open spec fn roads_kept(g: Dg) -> bool {
    forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> g.m[g.w] == current_path(g.h, g.cfg, g.l, g.laid(k)) && (g.log[k]->Got_p.kind is OneRtt
        ==> pkt_kept(g.h, g.laid(k), moved(g.laid(k), g.all()[g.xs(k).len() as int]), g.m, g.state(k).0, g.state(k).1, g.hs, g.path, g.now,
        ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))))
}

/// The acts laid before entry `i`, as `dgram_read` reads them.
spec fn qs_of(g: Dg) -> Seq<Seq<Act>> {
    Seq::new((g.log.len() - g.n0 + 1) as nat, |k: int| g.laid(g.n0 + k))
}

spec fn os_of(g: Dg) -> Seq<Act> {
    Seq::new((g.log.len() - g.n0) as nat, |k: int| moved(g.laid(g.n0 + k), g.all()[g.xs(g.n0 + k).len() as int]))
}

/// Recovery's acts are taken out of each part alone.
proof fn lemma_strip_cat(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        lemma_strip_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// The acts laid before entry `i` are those before the unit and the entries', but for recovery's.
#[verifier::spinoff_prover]
proof fn lemma_laid_strip(g: Dg, i: int)
    requires
        g.n0 <= i <= g.log.len(),
        no_drop(g.b),
    ensures
        strip(g.laid(i)) == strip(g.b) + strip(g.xs(i)),
        no_drop(g.laid(i)),
{
    lemma_xs_grow(g, i, g.log.len() as int);
    let n = g.xs(i).len() as int;
    assert(g.all().take(n) =~= g.xs(i));
    lemma_weave_strip(g.r, g.m, false, g.o, g.b, g.all(), n);
    crate::amps::lemma_log_kinds(g.log, g.n0 as int, i, g.at, g.rd, g.cnt);
    let z = g.b + g.xs(i);
    lemma_strip_cat(g.b, g.xs(i));
    assert(no_drop(z)) by {
        assert forall|v: int| 0 <= v < z.len() implies !((#[trigger] z[v]) is Dropped) by {
            if v >= g.b.len() {
                assert(z[v] == g.xs(i)[v - g.b.len()]);
            }
        }
    }
    crate::paths_load::lemma_no_drop(g.laid(i), z);
}

/// What `dgram_read` asks of entry `i`'s acts.
#[verifier::spinoff_prover]
proof fn lemma_read_entry(g: Dg, i: int)
    requires
        g.n0 <= i < g.log.len(),
        no_drop(g.b),
    ensures
        g.log[i] is Got ==> ({
            let o = moved(g.laid(i), g.all()[g.xs(i).len() as int]);
            &&& o is Opened && o->Opened_p == g.log[i]->Got_p && o->Opened_at == g.at
            &&& same_agree(g.h, g.laid(i + 1), g.laid(i).push(o))
        }),
        !(g.log[i] is Got) ==> same_agree(g.h, g.laid(i + 1), g.laid(i)),
{
    lemma_xs_at(g, i);
    lemma_laid_strip(g, i);
    lemma_laid_strip(g, i + 1);
    let a = g.laid(i);
    if kept(g.log[i]) {
        let y = g.all()[g.xs(i).len() as int];
        assert(g.xs(i + 1) =~= g.xs(i).push(y)) by {
            reveal_with_fuel(log_acts, 1);
        }
        assert(y == act_of(g.log[i], g.at, g.rd, seen_acts(g.log, g.n0 as int, g.log[i], g.cnt)));
        assert(y is Opened || y is Tls || y is Refused);
        let o = moved(a, y);
        assert(a.push(o).drop_last() =~= a);
        assert(g.xs(i).push(y).drop_last() =~= g.xs(i));
        assert(blank(o) == blank(y));
        assert(strip(a.push(o)) =~= strip(g.laid(i + 1)));
        lemma_same_strip(g.h, g.laid(i + 1), a.push(o));
        if !(g.log[i] is Got) {
            lemma_same_flat(g.h, a, o);
        }
    } else {
        assert(g.xs(i + 1) =~= g.xs(i));
        assert(strip(g.laid(i + 1)) =~= strip(a));
        lemma_same_strip(g.h, g.laid(i + 1), a);
    }
}

/// The road hypothesis and no answer lost, of entry `i`.
proof fn lemma_roads_at(g: Dg, i: int)
    requires
        roads_kept(g),
        g.n0 <= i < g.log.len(),
        g.log[i] is Got,
    ensures
        g.m[g.w] == current_path(g.h, g.cfg, g.l, g.laid(i)),
        g.log[i]->Got_p.kind is OneRtt ==> pkt_kept(g.h, g.laid(i), moved(g.laid(i), g.all()[g.xs(i).len() as int]), g.m, g.state(i).0, g.state(i).1, g.hs, g.path, g.now,
            ack_tp_in(g.log.take(i).take(g.log[i]->Got_seen as int))),
{
    hide(pkt_kept);
    hide(current_path);
    reveal(roads_kept);
}

#[verifier::spinoff_prover]
proof fn lemma_read_at(g: Dg, k: int)
    requires
        g.turn_runs(),
        roads_kept(g),
        no_drop(g.b),
        0 <= k < g.log.len() - g.n0,
        g.log[g.n0 + k] matches TlsCall::Got { p, .. } && p.kind is OneRtt ==> frame_agree(g.h, qs_of(g)[0], g.ts[0].1, g.hs, g.m) || shook(g.log, g.n0 as int, k),
    ensures
        read_at(g.h, g.m, g.ts, qs_of(g), os_of(g), g.log, g.n0 as int, g.hs, g.path, g.now, k),
{
    hide(pkt_kept);
    hide(frame_agree);
    hide(same_agree);
    hide(shook);
    let i = g.n0 + k;
    lemma_read_parts(g, k);
    lemma_read_entry(g, i);
    if g.log[i] is Got {
        lemma_roads_at(g, i);
    }
}

/// What `qs_of`, `os_of` and `runs` say at entry `k`.
proof fn lemma_read_parts(g: Dg, k: int)
    requires
        g.turn_runs(),
        0 <= k < g.log.len() - g.n0,
    ensures
        qs_of(g)[k] == g.laid(g.n0 + k),
        qs_of(g)[k + 1] == g.laid(g.n0 + k + 1),
        os_of(g)[k] == moved(g.laid(g.n0 + k), g.all()[g.xs(g.n0 + k).len() as int]),
        g.ts[k] == g.state(g.n0 + k),
        g.log[g.n0 + k] is Got ==> g.m[g.path] == ev_peer(g.h[g.at]),
{
    reveal(Dg::turn_runs);
    let e = g.log[g.n0 + k];
}

/// `dgram_read` of the datagram's entries.
#[verifier::spinoff_prover]
proof fn lemma_read_make(g: Dg)
    requires
        g.turn_runs(),
        roads_kept(g),
        no_drop(g.b),
        g.m.contains_key(g.path),
        frame_agree(g.h, g.b, g.state(g.n0 as int).1, g.hs, g.m) || forall|k: int| g.n0 <= k < g.log.len() && ((#[trigger] g.log[k]) matches TlsCall::Got { p, .. } && p.kind is OneRtt)
            ==> shook(g.log, g.n0 as int, k - g.n0),
    ensures
        dgram_read(g.h, g.m, g.ts, qs_of(g), os_of(g), g.log, g.n0 as int, g.hs, g.path, g.now),
        same_agree(g.h, g.b, qs_of(g)[0]),
{
    hide(pkt_kept);
    hide(frame_agree);
    hide(same_agree);
    hide(shook);
    let (qs, os, i0) = (qs_of(g), os_of(g), g.n0 as int);
    let len = g.log.len() - i0;
    assert(g.n0 <= g.log.len() && g.ts.len() == len + 1 && addrs_apart(g.m)) by {
        reveal(Dg::turn_runs);
    }
    lemma_laid_strip(g, i0);
    assert(g.xs(i0) =~= Seq::<Act>::empty());
    assert(strip(g.xs(i0)) =~= Seq::<Act>::empty());
    assert(strip(g.laid(i0)) =~= strip(g.b));
    assert(qs[0] == g.laid(i0));
    lemma_same_strip(g.h, g.b, g.laid(i0));
    lemma_same_agrees(g.h, g.b, qs[0], g.ts[0].1, g.hs, g.m);
    assert(g.ts[0] == g.state(i0));
    assert forall|k: int| 0 <= k <= len implies no_drop(#[trigger] qs[k]) by {
        lemma_laid_strip(g, i0 + k);
        assert(qs[k] == g.laid(i0 + k));
    }
    assert forall|k: int| 0 <= k < len implies entry_moved(g.ts[k].0, (#[trigger] g.ts[k + 1]).0, g.ts[k].1, g.ts[k + 1].1, g.log.take(i0 + k), g.log[i0 + k], g.now, g.hs, g.path) by {
        lemma_moved_at_entry(g, i0 + k);
        assert(g.state(i0 + k) == g.ts[k] && g.state(i0 + k + 1) == g.ts[k + 1]);
    }
    assert forall|k: int| #![trigger qs[k + 1]] 0 <= k < len implies read_at(g.h, g.m, g.ts, qs, os, g.log, i0, g.hs, g.path, g.now, k) by {
        if g.log[i0 + k] matches TlsCall::Got { p, .. } && p.kind is OneRtt {
            assert(frame_agree(g.h, qs[0], g.ts[0].1, g.hs, g.m) || shook(g.log, i0, k)) by {
                assert(g.log[i0 + k] matches TlsCall::Got { p, .. } && p.kind is OneRtt);
                assert((i0 + k) - i0 == k);
            }
        }
        lemma_read_at(g, k);
    }
}

proof fn lemma_moved_at_entry(g: Dg, i: int)
    requires
        g.turn_runs(),
        g.n0 <= i < g.log.len(),
    ensures
        entry_moved(g.state(i).0, g.state(i + 1).0, g.state(i).1, g.state(i + 1).1, g.log.take(i), g.log[i], g.now, g.hs, g.path),
{
    reveal(Dg::turn_runs);
    let e = g.log[i];
}

/// `all_held` from `roads_kept`: the frames' account of each packet is the chain's (`paths_agree::lemma_dgram_told`), and a space
/// outlives its own packet (`ld_resp::taken_left`).
#[verifier::spinoff_prover]
pub proof fn lemma_all_held(g: Dg)
    requires
        g.turn_runs(),
        roads_kept(g),
        no_drop(g.b),
        near_agree(g.h, g.b, g.state(g.n0 as int).1, g.hs, g.m),
        frame_agree(g.h, g.b, g.state(g.n0 as int).1, g.hs, g.m) || forall|k: int| g.n0 <= k < g.log.len() && ((#[trigger] g.log[k]) matches TlsCall::Got { p, .. } && p.kind is OneRtt)
            ==> shook(g.log, g.n0 as int, k - g.n0),
    ensures
        g.all_held(),
{
    let i0 = g.n0 as int;
    assert forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got implies pkt_held(g.h, g.cfg, g.l, g.laid(k),
        moved(g.laid(k), g.all()[g.xs(k).len() as int]), g.m, g.w, g.state(k).0, g.state(k + 1).0, g.now, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))) by {
        assert(g.m.contains_key(g.path)) by {
            reveal(Dg::turn_runs);
        }
        lemma_read_make(g);
        let (qs, os) = (qs_of(g), os_of(g));
        lemma_same_agrees(g.h, g.b, qs[0], g.ts[0].1, g.hs, g.m);
        assert(g.ts[0] == g.state(i0));
        let n = g.log.len() - i0;
        lemma_dgram_told(g.h, g.m, g.ts, qs, os, g.log, i0, g.hs, g.path, g.now, n);
        let j = k - i0;
        assert(g.log[i0 + j] is Got);
        assert(qs[j] == g.laid(k) && os[j] == moved(g.laid(k), g.all()[g.xs(k).len() as int]));
        assert(g.ts[j] == g.state(k) && g.ts[j + 1] == g.state(k + 1));
        lemma_moved_at_entry(g, k);
        let p = g.log[k]->Got_p;
        assert(!(p.kind is OneRtt) ==> g.state(k + 1).0.now_state().v.space_gen[sp(p.kind)] == 0) by {
            reveal(pkt_end);
        }
        lemma_read_entry(g, k);
        lemma_roads_at(g, k);
        reveal(pkt_held);
    }
    reveal(Dg::all_held);
}

/// Of the packet that `o` opened after the acts `a`, whose frames took the history from `d` to `e`: the path `w` whose time threshold
/// its loss passes read is to where the acts have the connection (the road hypothesis, RFC 9002 §6.1.2, row mm-path-act);
/// a PATH_RESPONSE started a path again iff it confirmed its address (`paths_walk::frames_told`); and recovery still has the keys of an
/// Initial or Handshake packet's space after it (RFC 9001 §4.9).
pub open spec fn pkt_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, m: Map<PathId, Addr>, w: PathId, d: LdRun, e: LdRun, at: u64, tp: AckTp) -> bool {
    &&& m[w] == current_path(h, cfg, l, a)
    &&& frames_told(h, a, o, m, d, e, o->Opened_p.frames.len() as int, at, tp)
    &&& !(o->Opened_p.kind is OneRtt) ==> e.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0
}

/// A step that acts may be made of.
pub open spec fn loud(act: LdAct) -> bool {
    act is Acked || act is Lost || act is Evicted || act is Pto || act is Pump
}

/// From `i` to `j`, such a step comes after an ACK frame's first.
pub open spec fn led(r: LdRun, i: int, j: int) -> bool {
    forall|q: int| i <= q < j && loud((#[trigger] r.steps[q]).act) ==> exists|n: int| i <= n <= q && (#[trigger] r.steps[n]).act is Named
}

proof fn lemma_led_cat(r: LdRun, i: int, j: int, k: int)
    requires
        i <= j <= k,
        led(r, i, j),
        led(r, j, k),
    ensures
        led(r, i, k),
{
    assert forall|q: int| i <= q < k && loud((#[trigger] r.steps[q]).act) implies exists|n: int| i <= n <= q && (#[trigger] r.steps[n]).act is Named by {
        if q < j {
            let n = choose|n: int| i <= n <= q && (#[trigger] r.steps[n]).act is Named;
        } else {
            let n = choose|n: int| j <= n <= q && (#[trigger] r.steps[n]).act is Named;
        }
    }
}

/// Steps that are not loud say nothing.
pub proof fn lemma_run_silent(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !loud((#[trigger] r.steps[v]).act),
    ensures
        run_acts(r, m, i, j) == Seq::<Act>::empty(),
    decreases j - i,
{
    if i < j {
        lemma_run_silent(r, m, i, j - 1);
        assert(!loud(r.steps[j - 1].act));
        assert(run_acts(r, m, i, j) =~= Seq::<Act>::empty());
    }
}

/// Where the entries before the `k`th end.
#[verifier::opaque]
spec fn cut(g: Dg, k: int, e: LdRun) -> bool {
    &&& g.n0 <= k <= g.log.len()
    &&& e == g.state(k).0
    &&& g.r.grew(e)
    &&& led(g.r, e.steps.len() as int, g.r.steps.len() as int)
}

/// From there to the next ACK frame's first, no step says anything.
proof fn lemma_between(g: Dg, k: int, e: LdRun)
    requires
        cut(g, k, e),
    ensures
        e.steps.len() <= nth_mark(g.r.steps, false, e.steps.len() as int, 0) <= g.r.steps.len(),
        run_acts(g.r, g.m, e.steps.len() as int, nth_mark(g.r.steps, false, e.steps.len() as int, 0)) == Seq::<Act>::empty(),
{
    reveal(cut);
    let j = e.steps.len() as int;
    let t = nth_mark(g.r.steps, false, j, 0);
    lemma_grew_refl(e);
    lemma_steps_kept(e, e, g.r);
    lemma_nth_mono(g.r.steps, false, j, 0, 0);
    assert forall|v: int| j <= v < t implies !loud((#[trigger] g.r.steps[v]).act) by {
        if loud(g.r.steps[v].act) {
            let n = choose|n: int| j <= n <= v && (#[trigger] g.r.steps[n]).act is Named;
            lemma_nth_first(g.r.steps, j, n);
        }
    }
    lemma_run_silent(g.r, g.m, j, t);
}

// =====================================================================================================================
// A packet's steps
// =====================================================================================================================

/// The frames of a packet: each ACK frame's steps begin with one `Named`, and nothing else does; and what acts may be made of comes
/// after one.
#[verifier::spinoff_prover]
proof fn lemma_told_steps(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, r: LdRun, e: LdRun, n: int, at: u64, tp: AckTp)
    requires
        o is Opened,
        0 <= n <= o->Opened_p.frames.len(),
        frames_told(h, q, o, m, r, e, n, at, tp),
    ensures
        e.grew(r),
        nameds(e.steps) == nameds(r.steps) + acks_of(o->Opened_p.frames.take(n)),
        led(e, r.steps.len() as int, e.steps.len() as int),
    decreases n,
{
    hide(ld_frame);
    hide(reset_told);
    lemma_told_grew(h, q, o, m, r, e, n, at, tp);
    reveal_with_fuel(frames_told, 1);
    let fs = o->Opened_p.frames;
    if n <= 0 {
        lemma_idle_count(r, e);
        assert(fs.take(0) =~= Seq::<SpecFrame>::empty());
        lemma_idle_led(r, e);
    } else {
        let x = (o->Opened_p.kind, fs[n - 1]);
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, x, at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_steps(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_steps(a, b, x, at, tp);
        lemma_idle_count(b, e);
        lemma_idle_led(b, e);
        assert(fs.take(n).drop_last() =~= fs.take(n - 1));
        assert(fs.take(n).last() == fs[n - 1]);
        lemma_frame_grew(a, b, x, at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_steps_kept(a, b, e);
        lemma_grew_refl(r);
        lemma_before(r, r, a);
        let (i, j, k) = (r.steps.len() as int, a.steps.len() as int, b.steps.len() as int);
        assert(led(e, i, j)) by {
            lemma_led_same(a, e, i, j);
        }
        assert(led(e, j, k)) by {
            lemma_led_same(b, e, j, k);
        }
        lemma_led_cat(e, i, j, k);
        lemma_led_cat(e, i, k, e.steps.len() as int);
    }
}

proof fn lemma_led_same(a: LdRun, e: LdRun, i: int, j: int)
    requires
        0 <= i <= j <= a.steps.len() <= e.steps.len(),
        forall|v: int| 0 <= v < a.steps.len() ==> (#[trigger] a.steps[v]) == e.steps[v],
        led(a, i, j),
    ensures
        led(e, i, j),
{
    assert forall|q: int| i <= q < j && loud((#[trigger] e.steps[q]).act) implies exists|n: int| i <= n <= q && (#[trigger] e.steps[n]).act is Named by {
        assert(a.steps[q] == e.steps[q]);
        let n = choose|n: int| i <= n <= q && (#[trigger] a.steps[n]).act is Named;
        assert(e.steps[n] == a.steps[n]);
    }
}

proof fn lemma_idle_led(a: LdRun, b: LdRun)
    requires
        ld_idle(a, b),
    ensures
        led(b, a.steps.len() as int, b.steps.len() as int),
{
    reveal(ld_idle);
    assert forall|q: int| a.steps.len() <= q < b.steps.len() implies !loud((#[trigger] b.steps[q]).act) by {
        assert(no_frames(b.steps[q].act));
    }
}

/// One frame.
#[verifier::spinoff_prover]
proof fn lemma_frame_steps(a: LdRun, b: LdRun, x: (PacketKind, SpecFrame), at: u64, tp: AckTp)
    requires
        ld_frame(a, b, x, at, tp),
    ensures
        nameds(b.steps) == nameds(a.steps) + if x.1 is Ack { 1nat } else { 0nat },
        led(b, a.steps.len() as int, b.steps.len() as int),
{
    if x.1 is Ack {
        let xs = seq![x];
        lemma_idle_refl(a);
        lemma_idle_refl(b);
        assert(ld_frames(a, b, xs, at, tp)) by {
            reveal_with_fuel(ld_frames, 2);
            assert(xs.drop_last() =~= Seq::<(PacketKind, SpecFrame)>::empty());
            assert(xs.last() == x);
        }
        assert(no_answer(xs));
        lemma_frames_count(a, b, xs, at, tp);
        lemma_frames_led(a, b, xs, at, tp);
        reveal_with_fuel(acks, 2);
        assert(xs.drop_last() =~= Seq::<(PacketKind, SpecFrame)>::empty());
        assert forall|q: int| a.steps.len() <= q < b.steps.len() && loud((#[trigger] b.steps[q]).act) implies exists|n: int|
            a.steps.len() <= n <= q && (#[trigger] b.steps[n]).act is Named by {
            assert(!no_frames(b.steps[q].act));
        }
    } else {
        assert(b == a || exists|p: u64| #[trigger] did_one(a, b, LdAct::Reset { q: p })) by {
            reveal(ld_frame);
        }
        if b != a {
            let p = choose|p: u64| #[trigger] did_one(a, b, LdAct::Reset { q: p });
            let z = a.steps.len() as int;
            assert(b.steps.drop_last() =~= a.steps);
            assert(b.steps.take(z) =~= a.steps);
            assert(b.steps.take(z + 1) =~= b.steps);
            lemma_nameds_on(b.steps, z, z + 1);
        }
    }
}

// =====================================================================================================================
// An act of no packet
// =====================================================================================================================

/// An act that is no packet's, sends nothing and forgets no path.
pub open spec fn flat_act(y: Act) -> bool {
    y is Tls || y is Refused || crate::h3_told::is_said(y)
}

/// It keeps what the views say, the ledger and what else the entries carry.
#[verifier::spinoff_prover]
proof fn lemma_push_flat(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, s: LdState, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        flat_act(y),
        a.len() > 0,
        view_all(h, cfg, l, a, s, m),
        ledger(h, a, r, i, m),
    ensures
        view_all(h, cfg, l, a.push(y), s, m),
        ledger(h, a.push(y), r, i, m),
        pkts(h, a.push(y)) == pkts(h, a),
        flights(h, a.push(y)) == flights(h, a),
        time_of(h, a.push(y)) == time_of(h, a),
        queued(h, a, s, m) ==> queued(h, a.push(y), s, m),
{
    let c = a.push(y);
    assert(c.drop_last() =~= a);
    assert(a + seq![y] =~= c);
    lemma_idle_acts(h, a, seq![y]);
    assert(pkts(h, c) =~= pkts(h, a));
    assert(flights(h, c) =~= flights(h, a));
    lemma_queued_push(h, a, y, s, m);
    lemma_agrees_as(a, c, r, i);
    assert(rtt_all(h, cfg, l, c, s, m)) by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, c, m[p]) by {
            lemma_mute_push(h, cfg, l, a, y, m[p]);
        }
    }
    lemma_mute_push(h, cfg, l, a, y, arbitrary());
    lemma_cc_flat(h, a, y, s, m);
    assert forall|k: PacketKind| s.v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, c, k, s, m) by {
        lemma_flat_space(h, a, y, k, s, m);
    }
}

/// ... and so do any number of them.
pub proof fn lemma_push_flats(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        forall|n: int| 0 <= n < ys.len() ==> flat_act(#[trigger] ys[n]),
        a.len() > 0,
        view_all(h, cfg, l, a, s, m),
        ledger(h, a, r, i, m),
    ensures
        view_all(h, cfg, l, a + ys, s, m),
        ledger(h, a + ys, r, i, m),
        queued(h, a, s, m) ==> queued(h, a + ys, s, m),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies flat_act(#[trigger] zs[n]) by {
            assert(zs[n] == ys[n]);
        }
        lemma_push_flats(h, cfg, l, a, zs, s, r, i, m);
        assert(flat_act(ys[ys.len() - 1]));
        lemma_push_flat(h, cfg, l, a + zs, ys.last(), s, r, i, m);
        assert(a + ys =~= (a + zs).push(ys.last()));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flat_space(h: Seq<Ev>, a: Seq<Act>, y: Act, k: PacketKind, s: LdState, m: Map<PathId, Addr>)
    requires
        flat_act(y),
        space_tab(h, a, k, s, m),
        frames_in(h, a.push(y)) == frames_in(h, a),
        pkts(h, a.push(y)) == pkts(h, a),
        forall|pn: u64| #[trigger] decided(a.push(y), k, pn) == decided(a, k, pn),
    ensures
        space_tab(h, a.push(y), k, s, m),
{
    reveal(space_tab);
    let c = a.push(y);
    let xs = pkts(h, a);
    assert(aloft_tab(h, a, k, s, m, undecided(a)));
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == k && xs[i].counts implies undecided(c)(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m) by {
        assert(undecided(a)(xs[i]) == aloft_at(s.fl[sp(k)], xs[i], m));
        assert(decided(c, k, xs[i].pn) == decided(a, k, xs[i].pn));
    }
    assert forall|v: int| 0 <= v < s.fl[sp(k)].len() implies #[trigger] of_tab(h, c, k, s, m, v) by {
        assert(of_tab(h, a, k, s, m, v));
        reveal(of_tab);
        assert forall|x: Pkt| #[trigger] too_old(h, c, x) == too_old(h, a, x) by {
            lemma_old_push(h, a, y, x);
        }
    }
    assert(aloft_tab(h, c, k, s, m, undecided(c)));
}

// =====================================================================================================================
// Entry by entry
// =====================================================================================================================

/// After the entries before the `k`th, whose steps end at `i`, with the acts `a`.
#[verifier::opaque]
spec fn level(g: Dg, k: int, a: Seq<Act>, i: int) -> bool {
    &&& g.o <= i <= g.r.steps.len()
    &&& a.len() > 0
    &&& view_all(g.h, g.cfg, g.l, a, g.r.at(i), g.m)
    &&& ledger(g.h, a, g.r, i, g.m)
    &&& nameds(g.r.steps.take(i)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int)
    &&& pkts(g.h, a) == pkts(g.h, g.head_acts())
    &&& time_of(g.h, a) == g.time()
    &&& tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(k))
    &&& queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.at(i), g.m)
}

/// `level` from its parts.
proof fn lemma_level_make(g: Dg, k: int, a: Seq<Act>, i: int)
    requires
        g.o <= i <= g.r.steps.len(),
        a.len() > 0,
        view_all(g.h, g.cfg, g.l, a, g.r.at(i), g.m),
        ledger(g.h, a, g.r, i, g.m),
        nameds(g.r.steps.take(i)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int),
        pkts(g.h, a) == pkts(g.h, g.head_acts()),
        time_of(g.h, a) == g.time(),
        tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)),
        queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.at(i), g.m),
    ensures
        level(g, k, a, i),
{
    reveal(level);
}

/// What `level` says.
proof fn lemma_level_parts(g: Dg, k: int, a: Seq<Act>, i: int)
    requires
        level(g, k, a, i),
    ensures
        g.o <= i <= g.r.steps.len(),
        a.len() > 0,
        view_all(g.h, g.cfg, g.l, a, g.r.at(i), g.m),
        ledger(g.h, a, g.r, i, g.m),
        nameds(g.r.steps.take(i)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int),
        pkts(g.h, a) == pkts(g.h, g.head_acts()),
        time_of(g.h, a) == g.time(),
        tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)),
        queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.at(i), g.m),
{
    reveal(level);
}

/// The acts of the entries before one are the first of all.
proof fn lemma_xs_grow(g: Dg, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        g.xs(i).len() <= g.xs(j).len(),
        forall|v: int| 0 <= v < g.xs(i).len() ==> #[trigger] g.xs(i)[v] == g.xs(j)[v],
    decreases j - i,
{
    if i < j {
        lemma_xs_grow(g, i, j - 1);
    }
}

/// Entry `k`'s act, if it is kept.
proof fn lemma_xs_at(g: Dg, k: int)
    requires
        g.n0 <= k < g.log.len(),
    ensures
        kept(g.log[k]) ==> g.xs(k + 1).len() == g.xs(k).len() + 1 && g.xs(k).len() < g.all().len() && g.all()[g.xs(k).len() as int] == act_of(
            g.log[k],
            g.at,
            g.rd,
            seen_acts(g.log, g.n0 as int, g.log[k], g.cnt),
        ),
        !kept(g.log[k]) ==> g.xs(k + 1) == g.xs(k),
{
    lemma_xs_grow(g, k + 1, g.log.len() as int);
    if kept(g.log[k]) {
        assert(g.xs(k + 1)[g.xs(k).len() as int] == act_of(g.log[k], g.at, g.rd, seen_acts(g.log, g.n0 as int, g.log[k], g.cnt)));
    }
}

/// Its ACK Delays were read by the parameters that the acts' TLS gave.
#[verifier::spinoff_prover]
proof fn lemma_got_tp(g: Dg, k: int, a: Seq<Act>)
    requires
        g.turn_runs(),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)),
    ensures
        tp_is(g.h, g.cfg, g.l, a, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))),
{
    hide(tls::server::spec_on_crypto);
    let c = g.log.take(k);
    let s = g.log[k]->Got_seen as int;
    assert(may_follow(g.cfg.chains, g.l.tp, c, g.log[k])) by {
        reveal(Dg::turn_runs);
        reveal(acts_ok);
    }
    let d = g.log[k]->Got_d;
    assert(s <= k && forall|i: int| s <= i < k ==> got_from(#[trigger] c[i], d)) by {
        reveal(got_ok);
        reveal(may_take);
    }
    lemma_answers_got(c, s, d);
    assert(tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)).1 == answers(g.log.take(k))) by {
        reveal(Dg::turn_runs);
    }
    lemma_tp_same(c);
    assert(ack_tp_in(c.take(s)) == ack_tp_in(c)) by {
        reveal(ack_tp_in);
    }
}

/// The steps of entry `k`, from `d` to `e`, and where they begin.
#[verifier::spinoff_prover]
proof fn lemma_cut_prev(g: Dg, k: int, e: LdRun) -> (d: LdRun)
    requires
        g.turn_runs(),
        g.all_held(),
        g.n0 <= k,
        cut(g, k + 1, e),
    ensures
        d == g.state(k).0,
        cut(g, k, d),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
{
    assert(g.n0 <= k < g.log.len() && e == g.state(k + 1).0 && g.r.grew(e) && led(g.r, e.steps.len() as int, g.r.steps.len() as int)) by {
        reveal(cut);
    }
    let d = g.state(k).0;
    lemma_entry_at(g, k);
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    lemma_entry_steps(g, k, d, e);
    lemma_grew_trans(d, e, g.r);
    lemma_steps_kept(d, e, g.r);
    lemma_led_same(e, g.r, i, j);
    lemma_led_cat(g.r, i, j, g.r.steps.len() as int);
    reveal(cut);
    d
}

/// What `runs` says of one entry.
proof fn lemma_entry_at(g: Dg, k: int)
    requires
        g.turn_runs(),
        g.n0 <= k < g.log.len(),
    ensures
        entry_ran(g.state(k).0, g.state(k + 1).0, g.log.take(k), g.log[k], g.now),
{
    reveal(Dg::turn_runs);
    let e = g.log[k];
}

#[verifier::spinoff_prover]
proof fn lemma_entry_steps(g: Dg, k: int, d: LdRun, e: LdRun)
    requires
        g.all_held(),
        g.n0 <= k < g.log.len(),
        d == g.state(k).0,
        e == g.state(k + 1).0,
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
    ensures
        e.grew(d),
        led(e, d.steps.len() as int, e.steps.len() as int),
{
    hide(pkt_held);
    match g.log[k] {
        TlsCall::Got { p, seen, .. } => {
            let o = moved(g.laid(k), g.all()[g.xs(k).len() as int]);
            let tp = ack_tp_in(g.log.take(k).take(seen as int));
            lemma_held_at(g, k, d, e, g.laid(k), o, tp);
            lemma_xs_at(g, k);
            assert(o is Opened && o->Opened_p == p);
            assert(frames_told(g.h, g.laid(k), o, g.m, d, e, p.frames.len() as int, g.now, tp)) by {
                reveal(pkt_held);
            }
            lemma_told_steps(g.h, g.laid(k), o, g.m, d, e, p.frames.len() as int, g.now, tp);
        },
        _ => {
            lemma_idle_grew(d, e);
            lemma_idle_led(d, e);
        },
    }
}

/// How many ACK frames began by the end of entry `k`'s steps.
#[verifier::spinoff_prover]
proof fn lemma_entry_count(g: Dg, k: int, d: LdRun, e: LdRun)
    requires
        g.n0 <= k < g.log.len(),
        e.grew(d),
        g.r.grew(e),
        g.log[k] is Got ==> frames_told(g.h, g.laid(k), moved(g.laid(k), g.all()[g.xs(k).len() as int]), g.m, d, e, g.log[k]->Got_p.frames.len() as int,
            g.now, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))),
        !(g.log[k] is Got) ==> ld_idle(d, e),
    ensures
        nameds(g.r.steps.take(e.steps.len() as int)) + marks_in(g.all(), false, g.xs(k).len() as int) == nameds(g.r.steps.take(d.steps.len() as int)) + marks_in(
            g.all(),
            false,
            g.xs(k + 1).len() as int,
        ),
{
    lemma_xs_at(g, k);
    lemma_steps_kept(d, e, g.r);
    assert(g.r.steps.take(e.steps.len() as int) =~= e.steps);
    assert(g.r.steps.take(d.steps.len() as int) =~= d.steps);
    match g.log[k] {
        TlsCall::Got { p, seen, .. } => {
            let o = moved(g.laid(k), g.all()[g.xs(k).len() as int]);
            assert(o is Opened && o->Opened_p == p);
            lemma_told_steps(g.h, g.laid(k), o, g.m, d, e, p.frames.len() as int, g.now, ack_tp_in(g.log.take(k).take(seen as int)));
            assert(p.frames.take(p.frames.len() as int) =~= p.frames);
        },
        _ => {
            lemma_idle_count(d, e);
        },
    }
}

/// The acts laid at the steps' ends are the whole life's.
#[verifier::spinoff_prover]
proof fn lemma_laid_next(g: Dg, k: int, d: LdRun, e: LdRun)
    requires
        cut(g, k, d),
        cut(g, k + 1, e),
        e.grew(d),
        g.n0 <= k < g.log.len(),
        0 <= g.o <= d.steps.len(),
        nameds(g.r.steps.take(d.steps.len() as int)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int),
        nameds(g.r.steps.take(e.steps.len() as int)) + marks_in(g.all(), false, g.xs(k).len() as int) == nameds(g.r.steps.take(d.steps.len() as int))
            + marks_in(g.all(), false, g.xs(k + 1).len() as int),
        kept(g.log[k]),
    ensures
        g.laid(k + 1) == join(
            put(g.laid(k), g.all()[g.xs(k).len() as int]),
            run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int),
        ),
{
    let (i, j, c) = (d.steps.len() as int, e.steps.len() as int, g.xs(k).len() as int);
    let s = g.r.steps;
    lemma_xs_at(g, k);
    lemma_between(g, k, d);
    lemma_between(g, k + 1, e);
    assert(g.r.grew(e)) by {
        reveal(cut);
    }
    lemma_steps_kept(d, e, g.r);
    let (m0, m1) = (marks_in(g.all(), false, c), marks_in(g.all(), false, c + 1));
    lemma_nth_from(s, g.o, i, m0);
    lemma_nth_from(s, g.o, j, m1);
    let (s0, s1) = (stop(g.r, false, g.o, g.all(), c), stop(g.r, false, g.o, g.all(), c + 1));
    lemma_nth_mono(s, false, g.o, m0, m1);
    lemma_run_split(g.r, g.m, i, s0, s1);
    lemma_run_split(g.r, g.m, i, j, s1);
    assert(run_acts(g.r, g.m, s0, s1) =~= run_acts(g.r, g.m, i, j));
}

/// Entry `k` is no packet: no step of its is a frame's, and the acts it adds, if any, say nothing of the paths.
#[verifier::spinoff_prover]
proof fn lemma_idle_level(g: Dg, k: int, d: LdRun, e: LdRun, a: Seq<Act>, z: Seq<Act>)
    requires
        g.turn_runs(),
        g.r.grew(e),
        ld_idle(d, e),
        g.c.steps.len() <= d.steps.len(),
        view_all(g.h, g.cfg, g.l, z, g.r.at(d.steps.len() as int), g.m),
        ledger(g.h, z, g.r, d.steps.len() as int, g.m),
        z.len() > 0,
    ensures
        run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int) == Seq::<Act>::empty(),
        view_all(g.h, g.cfg, g.l, z, g.r.at(e.steps.len() as int), g.m),
        ledger(g.h, z, g.r, e.steps.len() as int, g.m),
{
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    lemma_idle_grew(d, e);
    assert(ld_ok(g.r) && g.r.grew(g.c) && no_path(g.c, g.r)) by {
        reveal(Dg::turn_runs);
    }
    lemma_grew_trans(d, e, g.r);
    lemma_before(d, e, g.r);
    lemma_grew_refl(d);
    lemma_before(d, d, g.r);
    lemma_steps_kept(d, e, g.r);
    assert forall|v: int| i <= v < j implies no_frames((#[trigger] g.r.steps[v]).act) by {
        reveal(ld_idle);
        assert(no_frames(e.steps[v].act));
    }
    lemma_run_idle(g.r, g.m, i, j);
    assert(no_path(d, e)) by {
        reveal(LdRun::grew);
        assert forall|v: int| i <= v < j implies !((#[trigger] e.steps[v]).act is Path) by {
            assert(e.steps[v] == g.r.steps[v]);
        }
    }
    lemma_all_idle(g.h, g.cfg, g.l, z, d, e, g.m);
    lemma_judge_idle(g.h, z, g.r, i, j, g.m);
}

/// Steps that say nothing keep the ledger.
#[verifier::spinoff_prover]
pub proof fn lemma_judge_idle(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, m: Map<PathId, Addr>)
    requires
        ledger(h, a, r, i, m),
        i <= j <= r.steps.len(),
        run_acts(r, m, i, j) == Seq::<Act>::empty(),
    ensures
        ledger(h, a, r, j, m),
{
    let n = r.steps.len() as int;
    let fs = flights(h, a);
    lemma_sents_grow(r.steps, i, j);
    lemma_sents_grow(r.steps, j, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(j)) =~= sents(r.steps)) by {
        let c = sents(r.steps.take(j));
        assert(c.take(c.len() as int) =~= c);
        assert(sents(r.steps).take(c.len() as int) =~= sents(r.steps));
    }
    assert(sent_by(h, a, r, j, fs, m)) by {
        reveal(tied);
        assert(fs.take(fs.len() as int) =~= fs);
    }
    lemma_judged_add(h, a, r, m, i, j, fs, m);
    assert(join(a, Seq::<Act>::empty()) =~= a) by {
        assert(a + Seq::<Act>::empty() =~= a);
    }
}

/// Steps of no frame keep the queue.
proof fn lemma_idle_queued(g: Dg, d: LdRun, e: LdRun, z: Seq<Act>)
    requires
        g.turn_runs(),
        g.r.grew(e),
        ld_idle(d, e),
        g.c.steps.len() <= d.steps.len(),
    ensures
        queued(g.h, z, g.r.at(d.steps.len() as int), g.m) ==> queued(g.h, z, g.r.at(e.steps.len() as int), g.m),
{
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    lemma_idle_grew(d, e);
    assert(ld_ok(g.r) && g.r.grew(g.c) && no_path(g.c, g.r)) by {
        reveal(Dg::turn_runs);
    }
    lemma_grew_trans(d, e, g.r);
    lemma_before(d, e, g.r);
    assert(no_path(d, g.r));
    lemma_idle_steps(d, e, g.r);
    lemma_steps_kept(d, e, g.r);
    assert forall|v: int| i <= v < j implies no_frames((#[trigger] g.r.steps[v]).act) by {
        reveal(ld_idle);
        reveal(LdRun::grew);
        assert(g.r.steps.subrange(0, j)[v] == e.steps[v]);
        assert(no_frames(e.steps[v].act));
    }
    lemma_run_idle(g.r, g.m, i, j);
    assert forall|v: int| i <= v < j implies detects(g.r.at(v), (#[trigger] g.r.steps[v]).act).len() == 0 by {
        assert(no_frames(g.r.steps[v].act));
    }
    if queued(g.h, z, g.r.at(i), g.m) {
        lemma_ack_queue(g.h, z, g.r, g.m, i, j);
        assert(z + run_acts(g.r, g.m, i, j) =~= z);
    }
}

/// Entry `k` is no packet.
#[verifier::spinoff_prover]
proof fn lemma_level_idle(g: Dg, k: int, d: LdRun, e: LdRun)
    requires
        g.turn_runs(),
        g.begun(),
        cut(g, k, d),
        cut(g, k + 1, e),
        e.grew(d),
        g.c.steps.len() <= d.steps.len(),
        g.n0 <= k < g.log.len(),
        !(g.log[k] is Got),
        ld_idle(d, e),
        level(g, k, g.laid(k), d.steps.len() as int),
    ensures
        level(g, k + 1, g.laid(k + 1), e.steps.len() as int),
{
    hide(tls::server::spec_on_crypto);
    let (a, i, j) = (g.laid(k), d.steps.len() as int, e.steps.len() as int);
    let c = g.log.take(k + 1);
    assert(c.drop_last() =~= g.log.take(k));
    assert(c.last() == g.log[k]);
    assert(g.r.grew(e)) by {
        reveal(cut);
    }
    assert(0 <= g.o) by {
        reveal(Dg::turn_runs);
    }
    reveal(level);
    lemma_xs_at(g, k);
    lemma_entry_count(g, k, d, e);
    lemma_idle_grew(d, e);
    lemma_steps_kept(d, e, g.r);
    lemma_idle_queued(g, d, e, if kept(g.log[k]) { a.push(moved(a, g.all()[g.xs(k).len() as int])) } else { a });
    if kept(g.log[k]) {
        let x = g.all()[g.xs(k).len() as int];
        let y = moved(a, x);
        assert(x == act_of(g.log[k], g.at, g.rd, seen_acts(g.log, g.n0 as int, g.log[k], g.cnt)));
        assert(g.log[k] is Fed || g.log[k] is Bad);
        assert(flat_act(y));
        let b = a.push(y);
        assert(b.drop_last() =~= a);
        lemma_push_flat(g.h, g.cfg, g.l, a, y, g.r.at(i), g.r, i, g.m);
        lemma_idle_level(g, k, d, e, a, b);
        lemma_laid_next(g, k, d, e);
        assert(g.laid(k + 1) =~= b) by {
            assert(b + Seq::<Act>::empty() =~= b);
        }
        assert(g.log[k] is Fed ==> g.log[k]->Fed_rand == tls_rand(g.h, g.rd)) by {
            reveal(Dg::turn_runs);
        }
    } else {
        assert(g.laid(k + 1) == a);
        lemma_idle_level(g, k, d, e, a, a);
    }
}

/// What `runs` says of the history and the table.
proof fn lemma_runs_hist(g: Dg)
    requires
        g.turn_runs(),
    ensures
        ld_ok(g.r),
        0 <= g.o <= g.c.steps.len(),
        g.r.grew(g.c),
        no_path(g.c, g.r),
        addrs_apart(g.m),
        g.m.contains_key(g.w),
        ld_on(g.c, g.r, g.w),
        g.r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
{
    reveal(Dg::turn_runs);
}

/// A stretch of a history whose loss passes are by `w`'s threshold is one too.
proof fn lemma_on_part(c: LdRun, d: LdRun, e: LdRun, r: LdRun, w: PathId)
    requires
        ld_on(c, r, w),
        r.grew(e),
        e.grew(d),
        c.steps.len() <= d.steps.len(),
    ensures
        ld_on(d, e, w),
{
    reveal(LdRun::grew);
    assert forall|x: int| d.steps.len() <= x < e.steps.len() implies quic::api_spec::ld_heard::act_on((#[trigger] e.steps[x]).act, w) by {
        assert(r.steps.subrange(0, e.steps.len() as int)[x] == e.steps[x]);
        assert(r.steps[x] == e.steps[x]);
    }
}

/// `pkt_held` of entry `k`'s packet.
#[verifier::spinoff_prover]
proof fn lemma_held_at(g: Dg, k: int, d: LdRun, e: LdRun, a: Seq<Act>, o: Act, tp: AckTp)
    requires
        g.all_held(),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        d == g.state(k).0,
        e == g.state(k + 1).0,
        a == g.laid(k),
        o == moved(a, g.all()[g.xs(k).len() as int]),
        tp == ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int)),
    ensures
        pkt_held(g.h, g.cfg, g.l, a, o, g.m, g.w, d, e, g.now, tp),
{
    hide(pkt_held);
    reveal(Dg::all_held);
}

/// Nothing sent since the step `z`, the clock is where it was.
#[verifier::spinoff_prover]
proof fn lemma_clock_same(r: LdRun, z: int, i: int)
    requires
        ld_ok(r),
        0 <= z <= i <= r.steps.len(),
        sents(r.steps.take(z)) == sents(r.steps),
    ensures
        r.at(i).clock == r.at(z).clock,
{
    let s = r.steps;
    let n = s.len() as int;
    assert forall|v: int| z <= v < i implies !((#[trigger] s[v]).act is Sent) by {
        lemma_sents_grow(s, z, v);
        lemma_sents_take(s, v);
        lemma_sents_grow(s, v + 1, n);
        assert(s.take(n) =~= s);
    }
    lemma_rest_range(r, z, i, PacketKind::OneRtt);
}

/// What `paths_packet` asks of the packet that `o` opened after the acts `a`, whose frames took the history from `d` to `e`, of a
/// history `r` in which nothing was sent since `c`.
#[verifier::spinoff_prover]
proof fn lemma_packet_ready(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, c: LdRun, d: LdRun, e: LdRun, m: Map<PathId, Addr>, w: PathId, now: u64, tp: AckTp)
    requires
        pkt_held(h, cfg, l, a, o, m, w, d, e, now, tp),
        m.contains_key(w),
        ld_on(c, r, w),
        tp_is(h, cfg, l, a, tp),
        ld_ok(r),
        r.grew(c),
        r.grew(e),
        e.grew(d),
        c.steps.len() <= d.steps.len(),
        no_path(c, r),
        addrs_apart(m),
        r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        sents(r.steps.take(c.steps.len() as int)) == sents(r.steps),
        o is Opened,
        a.len() > 0,
        time_of(h, a) == clamped(now, c.now_state().clock),
        apart_all(pkts(h, a)),
        forall|v: int| 0 <= v < pkts(h, a).len() && (#[trigger] pkts(h, a)[v]).counts ==> pkts(h, a)[v].eliciting,
    ensures
        packet_at(h, cfg, l, a, o, d, e, m, w, now, tp),
        e.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
{
    hide(tp_is);
    hide(current_path);
    hide(tls);
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    lemma_grew_trans(d, e, r);
    lemma_before(d, e, r);
    lemma_grew_refl(d);
    lemma_before(d, d, r);
    lemma_grew_refl(c);
    lemma_before(c, c, r);
    lemma_steps_kept(d, e, r);
    lemma_clock_same(r, c.steps.len() as int, i);
    assert(d.now_state().clock == c.now_state().clock);
    assert(no_path(d, e)) by {
        assert forall|v: int| i <= v < j implies !((#[trigger] e.steps[v]).act is Path) by {
            assert(e.steps[v] == r.steps[v]);
        }
    }
    assert(ld_on(d, e, w)) by {
        lemma_on_part(c, d, e, r, w);
    }
    assert(a.push(o).drop_last() =~= a);
    if o->Opened_p.kind is OneRtt {
        lemma_grew_refl(e);
        lemma_before(e, e, r);
        assert(r.at(r.steps.len() as int) == r.now_state());
        lemma_rest_range(r, j, r.steps.len() as int, PacketKind::OneRtt);
    }
}

/// The packet, after the acts `a`: what holds after it of the acts that record it.
#[verifier::spinoff_prover]
proof fn lemma_packet_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, d: LdRun, e: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        packet_at(h, cfg, l, a, o, d, e, m, w, at, tp),
        e.now_state().v.space_gen[sp(o->Opened_p.kind)] == 0,
        r.grew(e),
        a.len() > 0,
        view_all(h, cfg, l, a, r.at(d.steps.len() as int), m),
        ledger(h, a, r, d.steps.len() as int, m),
        apart_all(pkts(h, a)),
    ensures
        ({
            let b = a.push(o) + run_acts(r, m, d.steps.len() as int, e.steps.len() as int);
            &&& b.len() > 0
            &&& view_all(h, cfg, l, b, r.at(e.steps.len() as int), m)
            &&& ledger(h, b, r, e.steps.len() as int, m)
            &&& pkts(h, b) == pkts(h, a)
            &&& time_of(h, b) == time_of(h, a)
            &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
        }),
{
    hide(tls::server::spec_on_crypto);
    hide(tp_is);
    hide(current_path);
    hide(rtt);
    hide(run_acts);
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    let p = o->Opened_p;
    lemma_grew_trans(d, e, r);
    lemma_before(d, e, r);
    lemma_grew_refl(d);
    lemma_before(d, d, r);
    lemma_all_packet(h, cfg, l, a, o, r, d, e, m, w, at, tp);
    let q = a.push(o);
    assert(q.drop_last() =~= a);
    assert(q.last() == o);
    assert(time_of(h, q) == time_of(h, a));
    assert(tls(h, cfg, l, q) == tls(h, cfg, l, a));
    let ys = run_acts(r, m, i, j);
    lemma_told_quiet(h, a, o, m, d, e, p.frames.len() as int, at, tp, r);
    lemma_rec_kept(h, cfg, l, q, ys);
}

/// What `begun` says of the packets and the history.
proof fn lemma_begun_facts(g: Dg)
    requires
        g.begun(),
    ensures
        sents(g.r.steps.take(g.c.steps.len() as int)) == sents(g.r.steps),
        apart_all(pkts(g.h, g.head_acts())),
        forall|v: int| 0 <= v < pkts(g.h, g.head_acts()).len() && (#[trigger] pkts(g.h, g.head_acts())[v]).counts ==> pkts(g.h, g.head_acts())[v].eliciting,
{
    reveal(Dg::begun);
}

/// TLS takes nothing from a packet.
proof fn lemma_log_next(g: Dg, k: int)
    requires
        0 <= k < g.log.len(),
        g.log[k] is Got,
    ensures
        tls_fold(g.cfg.chains, g.l.tp, g.log.take(k + 1)) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)),
{
    let c = g.log.take(k + 1);
    assert(c.drop_last() =~= g.log.take(k));
    assert(c.last() == g.log[k]);
}

/// Where a packet's entry lays the acts after it.
#[verifier::spinoff_prover]
proof fn lemma_got_laid(g: Dg, k: int, d: LdRun, e: LdRun, a: Seq<Act>, o: Act)
    requires
        cut(g, k, d),
        cut(g, k + 1, e),
        e.grew(d),
        g.r.grew(e),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        0 <= g.o <= d.steps.len(),
        nameds(g.r.steps.take(d.steps.len() as int)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int),
        a == g.laid(k),
        a.len() > 0,
        o == moved(a, g.all()[g.xs(k).len() as int]),
        frames_told(g.h, a, o, g.m, d, e, g.log[k]->Got_p.frames.len() as int, g.now, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))),
    ensures
        g.laid(k + 1) == a.push(o) + run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int),
        nameds(g.r.steps.take(e.steps.len() as int)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k + 1).len() as int),
{
    hide(run_acts);
    lemma_xs_at(g, k);
    assert(g.all()[g.xs(k).len() as int] is Opened);
    lemma_entry_count(g, k, d, e);
    lemma_laid_next(g, k, d, e);
}

/// A packet's entry kept: what holds after it of the acts, `lemma_packet_step`'s, is what holds after the entries with it.
#[verifier::spinoff_prover]
proof fn lemma_got_close(g: Dg, k: int, d: LdRun, e: LdRun, a: Seq<Act>, o: Act)
    requires
        cut(g, k, d),
        cut(g, k + 1, e),
        e.grew(d),
        g.r.grew(e),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        0 <= g.o <= d.steps.len(),
        e.steps.len() <= g.r.steps.len(),
        level(g, k, g.laid(k), d.steps.len() as int),
        a == g.laid(k),
        o == moved(a, g.all()[g.xs(k).len() as int]),
        frames_told(g.h, a, o, g.m, d, e, g.log[k]->Got_p.frames.len() as int, g.now, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))),
        ({
            let b = a.push(o) + run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int);
            &&& b.len() > 0
            &&& view_all(g.h, g.cfg, g.l, b, g.r.at(e.steps.len() as int), g.m)
            &&& ledger(g.h, b, g.r, e.steps.len() as int, g.m)
            &&& pkts(g.h, b) == pkts(g.h, a)
            &&& time_of(g.h, b) == time_of(g.h, a)
            &&& tls(g.h, g.cfg, g.l, b) == tls(g.h, g.cfg, g.l, a)
        }),
        queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a.push(o) + run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int),
            g.r.at(e.steps.len() as int), g.m),
    ensures
        level(g, k + 1, g.laid(k + 1), e.steps.len() as int),
{
    hide(tls::server::spec_on_crypto);
    hide(tls_fold);
    hide(tls);
    hide(view_all);
    hide(ledger);
    hide(run_acts);
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    let b = a.push(o) + run_acts(g.r, g.m, i, j);
    assert(i <= j) by {
        reveal(LdRun::grew);
    }
    lemma_level_parts(g, k, a, i);
    lemma_got_laid(g, k, d, e, a, o);
    lemma_log_next(g, k);
    lemma_level_make(g, k + 1, b, j);
}

/// What the packet of one entry leaves: its frames told, and everything `level` says but the marks and the queue (split from
/// `lemma_level_got` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_got_step(g: Dg, d: LdRun, e: LdRun, a: Seq<Act>, o: Act, tp: AckTp)
    requires
        g.turn_runs(),
        g.begun(),
        pkt_held(g.h, g.cfg, g.l, a, o, g.m, g.w, d, e, g.now, tp),
        tp_is(g.h, g.cfg, g.l, a, tp),
        g.r.grew(e),
        e.grew(d),
        g.c.steps.len() <= d.steps.len(),
        o is Opened,
        a.len() > 0,
        time_of(g.h, a) == g.time(),
        pkts(g.h, a) == pkts(g.h, g.head_acts()),
        view_all(g.h, g.cfg, g.l, a, g.r.at(d.steps.len() as int), g.m),
        ledger(g.h, a, g.r, d.steps.len() as int, g.m),
    ensures
        e.steps.len() <= g.r.steps.len(),
        frames_told(g.h, a, o, g.m, d, e, o->Opened_p.frames.len() as int, g.now, tp),
        ({
            let b = a.push(o) + run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int);
            &&& b.len() > 0
            &&& view_all(g.h, g.cfg, g.l, b, g.r.at(e.steps.len() as int), g.m)
            &&& ledger(g.h, b, g.r, e.steps.len() as int, g.m)
            &&& pkts(g.h, b) == pkts(g.h, a)
            &&& time_of(g.h, b) == time_of(g.h, a)
            &&& tls(g.h, g.cfg, g.l, b) == tls(g.h, g.cfg, g.l, a)
        }),
{
    hide(tls::server::spec_on_crypto);
    hide(tls);
    hide(view_all);
    hide(ledger);
    hide(run_acts);
    lemma_runs_hist(g);
    lemma_begun_facts(g);
    lemma_packet_ready(g.h, g.cfg, g.l, a, o, g.r, g.c, d, e, g.m, g.w, g.now, tp);
    lemma_packet_step(g.h, g.cfg, g.l, a, o, g.r, d, e, g.m, g.w, g.now, tp);
    assert(frames_told(g.h, a, o, g.m, d, e, o->Opened_p.frames.len() as int, g.now, tp)) by {
        reveal(pkt_held);
    }
    assert(e.steps.len() <= g.r.steps.len()) by {
        reveal(LdRun::grew);
    }
}

/// Entry `k` is a packet.
#[verifier::spinoff_prover]
proof fn lemma_level_got(g: Dg, k: int, d: LdRun, e: LdRun)
    requires
        g.turn_runs(),
        g.begun(),
        g.all_held(),
        cut(g, k, d),
        cut(g, k + 1, e),
        e.grew(d),
        g.c.steps.len() <= d.steps.len(),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        level(g, k, g.laid(k), d.steps.len() as int),
    ensures
        level(g, k + 1, g.laid(k + 1), e.steps.len() as int),
{
    hide(tls::server::spec_on_crypto);
    hide(tls_fold);
    hide(tls);
    hide(queued);
    hide(entry_ran);
    hide(view_all);
    hide(ledger);
    hide(run_acts);
    let (a, i, j) = (g.laid(k), d.steps.len() as int, e.steps.len() as int);
    let x = g.all()[g.xs(k).len() as int];
    let o = moved(a, x);
    let p = g.log[k]->Got_p;
    let tp = ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int));
    lemma_xs_at(g, k);
    assert(o is Opened && o->Opened_p == p);
    assert(g.r.grew(e) && d == g.state(k).0 && e == g.state(k + 1).0) by {
        reveal(cut);
    }
    lemma_runs_hist(g);
    lemma_level_parts(g, k, a, i);
    lemma_held_at(g, k, d, e, a, o, tp);
    lemma_got_tp(g, k, a);
    lemma_got_step(g, d, e, a, o, tp);
    lemma_got_queued(g, d, e, a, o, tp);
    lemma_got_close(g, k, d, e, a, o);
}

/// A packet's steps keep the queue.
#[verifier::spinoff_prover]
proof fn lemma_got_queued(g: Dg, d: LdRun, e: LdRun, a: Seq<Act>, o: Act, tp: AckTp)
    requires
        g.turn_runs(),
        g.r.grew(e),
        e.grew(d),
        g.c.steps.len() <= d.steps.len(),
        o is Opened,
        frames_told(g.h, a, o, g.m, d, e, o->Opened_p.frames.len() as int, g.now, tp),
        ledger(g.h, a, g.r, d.steps.len() as int, g.m),
        a.len() > 0,
    ensures
        queued(g.h, a, g.r.at(d.steps.len() as int), g.m) ==> queued(g.h, a.push(o) + run_acts(g.r, g.m, d.steps.len() as int, e.steps.len() as int),
            g.r.at(e.steps.len() as int), g.m),
{
    let (i, j, n) = (d.steps.len() as int, e.steps.len() as int, o->Opened_p.frames.len() as int);
    assert(ld_ok(g.r) && g.r.grew(g.c) && no_path(g.c, g.r) && addrs_apart(g.m)) by {
        reveal(Dg::turn_runs);
    }
    lemma_grew_trans(d, e, g.r);
    lemma_before(d, e, g.r);
    lemma_grew_refl(d);
    lemma_before(d, d, g.r);
    lemma_grew_refl(e);
    lemma_before(e, e, g.r);
    assert(no_path(d, g.r));
    assert forall|v: int| i <= v < j && detects(g.r.at(v), (#[trigger] g.r.steps[v]).act).len() > 0 implies agrees(a + run_acts(g.r, g.m, i, v), g.r, v) by {
        lemma_ledger_agrees(g.h, a, g.r, i, v, g.m);
    }
    if queued(g.h, a, g.r.at(i), g.m) {
        assert(d.now_state() == g.r.at(i));
        lemma_queue_upto(g.h, a, o, n, d, e, g.r, g.m, g.now, tp);
        assert(cut_to(o, n) == o) by {
            assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
        }
    }
}

/// Where the ledger holds, the acts agree with recovery at every later step, the verdicts since among them.
pub proof fn lemma_ledger_agrees(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, v: int, m: Map<PathId, Addr>)
    requires
        ledger(h, a, r, i, m),
        a.len() > 0,
        i <= v <= r.steps.len(),
    ensures
        agrees(a + run_acts(r, m, i, v), r, v),
        all_judged(h, a + run_acts(r, m, i, v)),
        flights(h, a + run_acts(r, m, i, v)) == flights(h, a),
{
    let fs = flights(h, a);
    let n = r.steps.len() as int;
    lemma_sents_grow(r.steps, i, v);
    lemma_sents_grow(r.steps, v, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(v)) =~= sents(r.steps)) by {
        let c = sents(r.steps.take(v));
        assert(c.take(c.len() as int) =~= c);
        assert(sents(r.steps).take(c.len() as int) =~= sents(r.steps));
    }
    assert(sent_by(h, a, r, v, fs, m)) by {
        reveal(tied);
        assert(fs.take(fs.len() as int) =~= fs);
    }
    lemma_judged_add(h, a, r, m, i, v, fs, m);
    assert(join(a, run_acts(r, m, i, v)) =~= a + run_acts(r, m, i, v));
}

/// The acts of a packet's steps acknowledge and lose.
proof fn lemma_told_quiet(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, d: LdRun, e: LdRun, n: int, at: u64, tp: AckTp, r: LdRun)
    requires
        frames_told(h, q, o, m, d, e, n, at, tp),
        r.grew(e),
    ensures
        forall|v: int| 0 <= v < run_acts(r, m, d.steps.len() as int, e.steps.len() as int).len() ==> crate::paths_view::decides(
            #[trigger] run_acts(r, m, d.steps.len() as int, e.steps.len() as int)[v]),
{
    lemma_told_grew(h, q, o, m, d, e, n, at, tp);
    lemma_told_plain(h, q, o, m, d, e, n, at, tp);
    lemma_plain_run(r, e, d.steps.len() as int);
    lemma_steps_kept(d, e, r);
    lemma_plain_acts(r, m, d.steps.len() as int, e.steps.len() as int);
}

/// Such acts change neither the time nor TLS.
proof fn lemma_rec_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        a.len() > 0,
        forall|i: int| 0 <= i < ys.len() ==> crate::paths_view::decides(#[trigger] ys[i]),
    ensures
        time_of(h, a + ys) == time_of(h, a),
        tls(h, cfg, l, a + ys) == tls(h, cfg, l, a),
    decreases ys.len(),
{
    hide(tls::server::spec_on_crypto);
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies crate::paths_view::decides(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rec_kept(h, cfg, l, a, zs);
        assert(crate::paths_view::decides(ys[ys.len() - 1]));
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys.last());
    }
}

/// The entries before the first: the steps from `c` to `e` are no frame's.
#[verifier::spinoff_prover]
proof fn lemma_level_first(g: Dg, e: LdRun)
    requires
        g.turn_runs(),
        g.begun(),
        cut(g, g.n0 as int, e),
    ensures
        g.c.steps.len() <= e.steps.len(),
        level(g, g.n0 as int, g.laid(g.n0 as int), e.steps.len() as int),
{
    hide(tls::server::spec_on_crypto);
    let (k, i, j, o) = (g.n0 as int, g.c.steps.len() as int, e.steps.len() as int, g.o);
    let s = g.r.steps;
    assert(e == g.c) by {
        reveal(cut);
        reveal(Dg::turn_runs);
    }
    assert(g.r.grew(e)) by {
        reveal(cut);
    }
    lemma_idle_refl(g.c);
    assert(ld_ok(g.r) && g.r.grew(g.c) && 0 <= o <= i) by {
        reveal(Dg::turn_runs);
    }
    lemma_idle_grew(g.c, e);
    lemma_steps_kept(g.c, e, g.r);
    let a0 = g.head_acts();
    assert(view_all(g.h, g.cfg, g.l, a0, g.r.at(i), g.m) && ledger(g.h, a0, g.r, i, g.m) && a0.len() > 0) by {
        reveal(Dg::begun);
        lemma_grew_refl(g.c);
        lemma_before(g.c, g.c, g.r);
    }
    lemma_idle_level(g, k, g.c, e, a0, a0);
    assert(g.xs(k) =~= Seq::<Act>::empty());
    assert(nameds(s.take(j)) == nameds(s.take(o))) by {
        lemma_idle_count(g.c, e);
        assert(s.take(j) =~= e.steps);
        assert(s.take(i) =~= g.c.steps);
        reveal(Dg::begun);
    }
    lemma_nth_from(s, o, j, 0);
    lemma_between(g, k, e);
    let t = stop(g.r, false, o, g.all(), 0);
    lemma_run_split(g.r, g.m, o, j, t);
    lemma_run_split(g.r, g.m, o, i, j);
    assert(run_acts(g.r, g.m, o, t) =~= run_acts(g.r, g.m, o, i));
    assert(g.laid(k) == a0) by {
        reveal(Dg::begun);
    }
    reveal(level);
    reveal(Dg::begun);
}

/// After the entries before the `k`th, whose steps end where `e` does.
#[verifier::spinoff_prover]
proof fn lemma_level(g: Dg, k: int, e: LdRun)
    requires
        g.turn_runs(),
        g.begun(),
        g.all_held(),
        cut(g, k, e),
    ensures
        g.c.steps.len() <= e.steps.len(),
        level(g, k, g.laid(k), e.steps.len() as int),
    decreases k,
{
    assert(g.n0 <= k) by {
        reveal(cut);
    }
    if k == g.n0 {
        lemma_level_first(g, e);
    } else {
        let d = lemma_cut_prev(g, k - 1, e);
        lemma_level(g, k - 1, d);
        assert(d.steps.len() <= e.steps.len()) by {
            reveal(LdRun::grew);
        }
        if g.log[k - 1] is Got {
            lemma_level_got(g, k - 1, d, e);
        } else {
            assert(ld_idle(d, e));
            lemma_level_idle(g, k - 1, d, e);
        }
    }
}

/// The whole of a datagram's entries: with the acts woven, every path of the table has their round trip and every space that recovery
/// still uses has in flight what they have not decided, and the ledger of what they decided holds (RFC 9002 §5, §6). Premises: the
/// history, table and log are a connection's (`runs`); what holds where the entries begin (`begun`); and of each packet `pkt_held`.
pub proof fn lemma_dg_views(g: Dg)
    requires
        g.turn_runs(),
        g.begun(),
        g.all_held(),
    ensures
        ({
            let a = woven(g.r, g.m, false, g.o, g.b, g.all());
            &&& view_all(g.h, g.cfg, g.l, a, g.r.now_state(), g.m)
            &&& ledger(g.h, a, g.r, g.r.steps.len() as int, g.m)
            &&& pkts(g.h, a) == pkts(g.h, g.head_acts())
            &&& a.len() > 0 && time_of(g.h, a) == g.time()
            &&& tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log)
            &&& queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.now_state(), g.m)
        }),
        stop(g.r, false, g.o, g.all(), g.all().len() as int) == g.r.steps.len(),
{
    hide(tls::server::spec_on_crypto);
    let (n, len) = (g.log.len() as int, g.r.steps.len() as int);
    assert(g.log.take(n) =~= g.log);
    let e = g.ts.last().0;
    assert(e == g.state(n).0 && ld_idle(e, g.r) && g.n0 <= n) by {
        reveal(Dg::turn_runs);
    }
    lemma_grew_refl(g.r);
    lemma_idle_grew(e, g.r);
    lemma_idle_led(e, g.r);
    assert(cut(g, n, e)) by {
        reveal(cut);
    }
    lemma_level(g, n, e);
    let a = g.laid(n);
    let c = g.all().len() as int;
    let i = e.steps.len() as int;
    assert(0 <= g.o <= i <= len && view_all(g.h, g.cfg, g.l, a, g.r.at(i), g.m) && ledger(g.h, a, g.r, i, g.m) && a.len() > 0) by {
        reveal(Dg::turn_runs);
        reveal(level);
    }
    lemma_idle_level(g, n, e, g.r, a, a);
    assert(g.c.steps.len() <= e.steps.len());
    lemma_idle_queued(g, e, g.r, a);
    assert(queued(g.h, g.head_acts(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.at(len), g.m)) by {
        reveal(level);
    }
    lemma_idle_count(e, g.r);
    assert(g.r.steps.take(len) =~= g.r.steps);
    assert(g.r.steps.take(i) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(g.r.at(len) == g.r.now_state());
    assert(view_all(g.h, g.cfg, g.l, a, g.r.at(len), g.m) && ledger(g.h, a, g.r, len, g.m) && pkts(g.h, a) == pkts(g.h, g.head_acts()) && a.len() > 0
        && time_of(g.h, a) == g.time() && tls(g.h, g.cfg, g.l, a) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(n)) && nameds(g.r.steps.take(len)) == nameds(
        g.r.steps.take(g.o),
    ) + marks_in(g.all(), false, c)) by {
        reveal(level);
    }
    lemma_nth_from(g.r.steps, g.o, len, marks_in(g.all(), false, c));
    assert(stop(g.r, false, g.o, g.all(), c) == len);
    assert(run_acts(g.r, g.m, len, len) =~= Seq::<Act>::empty());
    assert(a + Seq::<Act>::empty() =~= a);
}

} // verus!
