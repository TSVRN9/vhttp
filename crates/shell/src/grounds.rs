//! Each CONNECTION_CLOSE that a life sent has a connection behind it whose record gives the reason (`why_told`), and which had taken in
//! and sent what the life had by then (`ground`). By induction over the run: only a transmit sends, and from the state it leaves the slot in
//! everything can be read, for a transmit takes nothing in.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::aead_worn::{aead_so, lemma_aead_more};
use crate::closed_h3::{out_in, apps_told, ended_so, lemma_apps_upto, lemma_ended_later, lemma_ended_till};
use crate::closing_frame::*;
use crate::heeds::{heeds, lemma_heeds_grows, lemma_heeds_sends, lemma_opens_heed, opens_heed};
use crate::quiet_h3::{lemma_open_quiet, lemma_quiet_sends, quiet};
use crate::credit::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::judged::opened_none;
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::open_sent::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::why_run::*;
use crate::wrote::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::api_spec::credit::{no_data, within_credit};
use quic::api_spec::grants::on_stream;
use quic::codes::KEY_UPDATE_ERROR;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::clean;
use quictls::why_known::{reasoned, refused_in, why_told};
use tls::config::SpecCertChain;
use tls::flight::SpecTlsEvent;

verus! {

/// Connection `q` is behind the close in the packets `ps`, sent after the acts `a` of a life with transport parameters `tp`.
#[verifier::opaque]
pub open spec fn ground(h: Seq<Ev>, chains: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<Act>, ps: Seq<SpecOutPacket>, q: SpecQuicServer) -> bool {
    &&& led_ok_by(a, q)
    &&& q.tls.cfg == chains && q.tls.tp == tp
    &&& norm(raw(h, a)) == norm(q.log)
    &&& sents(a).is_prefix_of(sent_log(q))
    &&& opened_none(frames_out(h, a))
    &&& recorded(ps, q.v_conn_spec())
    &&& has_close(ps) ==> reasoned(q)
    // and for an application error of HTTP/3's by what the life had read
    &&& ended_so(h, a, q)
    &&& has_close(ps) ==> sent_log(q)[sents(a).len() as int] == ps && sents(a).len() < sent_log(q).len()
    // it was open when `ps` went out, unless that is its close
    &&& !only_closes(ps) ==> clean(q) && quiet(q.log, a)
    // a key update that came too early is no act (`kept`)
    &&& forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR)
}

pub open spec fn led_ok_by(a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& first_rx(q.log)
    &&& why_told(q)
    &&& pkts_told(q)
    &&& placed(a, q.h3s.conn.rx_log)
    &&& quic::rfc_conn::conn_lawful(q.h3s.conn)
    &&& quictls::api_spec::qs_link::refused_said(q.h3s.conn, q.log)
}

/// A close that is act `i` of `l` has its ground.
#[verifier::opaque]
pub open spec fn grounded(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life, i: int) -> bool {
    l.acts[i] matches Act::Sent { ps, .. } ==> exists|q: SpecQuicServer| #[trigger] ground(h, cfg.chains, l.tp, l.acts.take(i), ps, q) && early_so(h, cfg, l, l.acts.take(i), q)
        && aead_so(h, o, j, l.acts.take(i), ps, q) && out_in(q, l) && (!only_closes(ps) ==> heeds(h, l, l.acts.take(i))) && shut_by(sents(l.acts.take(i)), q.v_conn_spec())
}

/// If `q` refused a packet with KEY_UPDATE_ERROR, the packets that came by the acts `a` say why (RFC 9001 §6.2, §6.4).
#[verifier::opaque]
pub open spec fn early_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    refused_in(q.log, KEY_UPDATE_ERROR) ==> update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a)
}

/// So before each datagram the life sent from act `n` on.
pub open spec fn early_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: int) -> bool {
    forall|i: int| n <= i < l.acts.len() ==> early_so(h, cfg, l, #[trigger] l.acts.take(i), q)
}

/// So do the closes among them for the AEAD's limits.
pub open spec fn aead_since(h: Seq<Ev>, o: Map<int, int>, j: int, l: Life, q: SpecQuicServer, n: int) -> bool {
    forall|i: int| n <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> aead_so(h, o, j, l.acts.take(i), ps, q))
}

pub open spec fn life_grounded(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] grounded(h, cfg, o, j, l, i)
}

pub open spec fn lives_grounded(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> life_grounded(h, cfg, o, j, #[trigger] ls[j])
}

// ---- a transmit --------------------------------------------------------------------------------------------------------------

/// Data within the client's credit is on no stream of the server's that goes both ways.
proof fn lemma_within_none(ev: Seq<SpecTlsEvent>, g: Seq<SpecFrame>, s: Seq<Fr>)
    requires
        all_within(ev, g, bare(s)),
    ensures
        opened_none(s),
{
    reveal(all_within);
    let fs = bare(s);
    assert forall|id: u64| id % 4 == 1 implies #[trigger] never_opened(s, id) by {
        assert forall|i: int| 0 <= i < s.len() implies stream_of((#[trigger] s[i]).f) != Some(id) by {
            if stream_of(s[i].f) == Some(id) {
                lemma_on_some(fs, id, i);
                assert(on_stream(fs, id));
            }
        }
    }
}

proof fn lemma_on_some(fs: Seq<SpecFrame>, id: u64, i: int)
    requires
        0 <= i < fs.len(),
        stream_of(fs[i]) == Some(id),
    ensures
        on_stream(fs, id),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        lemma_on_some(fs.drop_last(), id, i);
    }
}

/// More acts sent no fewer datagrams.
proof fn lemma_sents_grow(a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        sents(a.take(n)).len() <= sents(a).len(),
{
    assert(a =~= a.take(n) + a.skip(n));
    lemma_sents_more(a.take(n), a.skip(n));
}

/// Up to act `i` the life took in all it did, if it only sent since.
proof fn lemma_placed_till(a: Seq<Act>, rx: Seq<RxPkt>, n: int, i: int)
    requires
        placed(a, rx),
        0 <= n <= i <= a.len(),
        sends_from(a, n),
    ensures
        placed(a.take(i), rx),
    decreases a.len(),
{
    reveal(placed);
    if i == a.len() {
        assert(a.take(i) =~= a);
    } else {
        let q = a.drop_last();
        assert(a[a.len() - 1] is Sent);
        assert(placed(q, rx)) by {
            assert forall|m: int| 0 <= m < q.len() implies #[trigger] placed_at(q, rx, m) by {
                assert(q.take(m) =~= a.take(m));
                assert(placed_at(a, rx, m));
            }
        }
        assert forall|m: int| n <= m < q.len() implies (#[trigger] q[m]) is Sent by {
            assert(a[m] is Sent);
        }
        lemma_placed_till(q, rx, n, i);
        assert(q.take(i) =~= a.take(i));
    }
}

/// The acts up to `i` keep the log, if the life only sent since.
proof fn lemma_norm_till(h: Seq<Ev>, a: Seq<Act>, n: int, i: int)
    requires
        0 <= n <= i <= a.len(),
        sends_from(a, n),
    ensures
        norm(raw(h, a.take(i))) == norm(raw(h, a)),
{
    let (x, y) = (raw(h, a.take(i)), raw(h, a));
    assert(x =~= y.take(i));
    assert forall|m: int| x.len() <= m < y.len() implies !kept(#[trigger] y[m]) by {
        assert(a[m] is Sent);
    }
    lemma_norm_idle(x, y);
}

/// `q` is behind each datagram of `l` sent from act `n` on.
pub open spec fn sends_grounded(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: int) -> bool {
    forall|k: int| n <= k < l.acts.len() ==> ((#[trigger] l.acts[k]) matches Act::Sent { ps, .. } ==> ground(h, cfg.chains, l.tp, l.acts.take(k), ps, q))
}

/// The connection `q` that leads `l` after a transmit is behind each close the transmit sent.
proof fn lemma_ground_sent(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, j: int, l: Life, q: SpecQuicServer, h1: Seq<Ev>, n: int, i: int)
    requires
        just_sent(h, cfg, l, q, h1, n),
        early_since(h, cfg, l, q, n),
        aead_since(h, o, j, l, q, n),
        0 <= n <= i < l.acts.len(),
    ensures
        grounded(h, cfg, o, j, l, i),
        l.acts[i] matches Act::Sent { ps, .. } ==> ground(h, cfg.chains, l.tp, l.acts.take(i), ps, q),
{
    reveal(just_sent);
    reveal(grounded);
    let a = l.acts;
    if let Act::Sent { ps, .. } = a[i] {
        lemma_told_idle(h1, h, cfg.chains, l, l, q.log);
        lemma_norm_till(h, a, n, i);
        assert(norm(raw(h, a)) == norm(q.log)) by {
            reveal(told_by);
        }
        lemma_placed_till(a, q.h3s.conn.rx_log, n, i);
        lemma_sent_start(h, a, i);
        lemma_none_start(h, a, i);
        lemma_sent_place(a, i);
        assert(recorded(ps, q.v_conn_spec())) by {
            reveal(shut_by);
            assert(recorded(sents(a)[sents(a.take(i)).len() as int], q.v_conn_spec()));
        }
        assert(has_close(ps) ==> reasoned(q)) by {
            reveal(close_told);
            assert(sent_log(q)[sents(a.take(i)).len() as int] == ps);
        }
        assert(!only_closes(ps) ==> clean(q)) by {
            reveal(clean_since);
            assert(sent_log(q)[sents(a.take(i)).len() as int] == ps);
            assert(a.take(i).take(n) =~= a.take(n));
            lemma_sents_grow(a.take(i), n);
        }
        assert forall|m: int| 0 <= m < i implies !(#[trigger] a.take(i)[m] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR) by {
            assert(a.take(i)[m] == a[m]);
            reveal(told_by);
            reveal(acts_in);
        }
        lemma_ended_till(h, a, q, n, i);
        assert(!only_closes(ps) ==> quiet(q.log, a.take(i)) && heeds(h, l, a.take(i))) by {
            reveal(quiet_since);
            assert(sent_log(q)[sents(a.take(i)).len() as int] == ps);
            assert(a.take(i).take(n) =~= a.take(n));
            lemma_sents_grow(a.take(i), n);
            if !only_closes(ps) {
                lemma_quiet_sends(q.log, a.take(i), a);
                lemma_heeds_sends(h, l, a.take(i), a);
            }
        }
        assert(ground(h, cfg.chains, l.tp, a.take(i), ps, q)) by {
            reveal(ground);
        }
        assert(shut_by(sents(a.take(i)), q.v_conn_spec())) by {
            reveal(shut_by);
            let s = sents(a.take(i));
            assert forall|m: int| 0 <= m < s.len() implies recorded(#[trigger] s[m], q.v_conn_spec()) by {
                assert(s[m] == sents(a)[m]);
            }
        }
        assert(early_so(h, cfg, l, a.take(i), q));
        assert(aead_so(h, o, j, a.take(i), ps, q));
    }
}

/// `l`, whose slot holds `q` since the view `h1`, only sent from act `n` on, and all it sent is told by `q`.
#[verifier::opaque]
pub open spec fn just_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, h1: Seq<Ev>, n: int) -> bool {
    &&& led_ok(l, q)
    &&& slot_told(h1, cfg, l, q)
    &&& h1.is_prefix_of(h)
    &&& sents(l.acts) == sent_log(q)
    &&& shut_by(sents(l.acts), q.v_conn_spec())
    &&& ended_so(h, l.acts, q)
    &&& out_in(q, l)
    &&& quiet_since(h, l, q, sents(l.acts.take(n)).len() as int)
    &&& opened_none(frames_out(h, l.acts))
    &&& sends_from(l.acts, n)
    &&& clean_since(q, sents(l.acts.take(n)).len() as int)
}

/// Of the datagrams `q` sent, those from the `n`-th on are closes only, or its life `l` read no error on a unidirectional stream, and heeded none
/// on a request stream.
#[verifier::opaque]
pub open spec fn quiet_since(h: Seq<Ev>, l: Life, q: SpecQuicServer, n: int) -> bool {
    forall|i: int| n <= i < sent_log(q).len() && !only_closes(#[trigger] sent_log(q)[i]) ==> quiet(q.log, l.acts) && heeds(h, l, l.acts)
}

/// The life before the transmit was `quiet` if its connection was open, and still is after it.
#[verifier::spinoff_prover]
proof fn lemma_life_quiet(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, m: Life)
    requires
        sent_ok(old, c, now, new),
        all_led(old, w),
        logs_ok(old, w),
        world_ok(old, w),
        opens_quiet(old, w),
        opens_heed(h, old, w),
        w.who.contains_key(c),
        life_grows(w.ls[w.who[c]], m),
        sends_from(m.acts, w.ls[w.who[c]].acts.len() as int),
    ensures
        quiet_since(h, m, new.slots[c].q, sents(m.acts.take(w.ls[w.who[c]].acts.len() as int)).len() as int),
{
    let l = w.ls[w.who[c]];
    assert(led_ok(l, old.slots[c].q)) by {
        reveal(all_led);
    }
    lemma_transmit_clean(old, c, now, new);
    lemma_transmit_led(old, c, now, new, w);
    assert(new.slots[c].q.log == old.slots[c].q.log) by {
        assert(old.slots.contains_key(c) && new.slots.contains_key(c));
    }
    assert(m.acts.take(l.acts.len() as int) =~= l.acts);
    if old.slots[c].q.v_conn_spec().v_phase_spec() is Open {
        reveal(opens_quiet);
        lemma_quiet_sends(old.slots[c].q.log, l.acts, m.acts);
        reveal(opens_heed);
        lemma_heeds_sends(h, l, l.acts, m.acts);
        lemma_heeds_grows(h, l, m, m.acts);
    }
    reveal(quiet_since);
}

/// The life that each open connection leads read no error on a unidirectional stream.
#[verifier::opaque]
pub open spec fn opens_quiet(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open ==> quiet(s.slots[c].q.log, w.ls[w.who[c]].acts)
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_opens_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        opens_quiet(run[k], led_of(run, units, k).0),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::h3_run::lemma_h3_upto(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    assert(slots_held(s)) by { reveal(requests_ok) }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open implies quiet(
        s.slots[c].q.log, w.ls[w.who[c]].acts) by {
        crate::h3_run::lemma_who_in(s, w, c);
        assert forall|x: u64| x % 2 == 1 implies #[trigger] h3_read(w.ls[w.who[c]].acts, x) == (0nat, false) by {
            crate::closed_h3::lemma_odd_unread(s, w, w.who[c], x);
        }
        lemma_open_quiet(s, w, c);
    }
    reveal(opens_quiet);
}

/// The life of the slot before the transmit, `m` after it.
proof fn lemma_life_clean(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World, m: Life)
    requires
        sent_ok(old, c, now, new),
        all_led(old, w),
        logs_ok(old, w),
        w.who.contains_key(c),
        w.ls[w.who[c]].acts.is_prefix_of(m.acts),
    ensures
        clean_since(new.slots[c].q, sents(m.acts.take(w.ls[w.who[c]].acts.len() as int)).len() as int),
{
    let l = w.ls[w.who[c]];
    assert(led_ok(l, old.slots[c].q)) by {
        reveal(all_led);
    }
    lemma_transmit_clean(old, c, now, new);
    assert(m.acts.take(l.acts.len() as int) =~= l.acts);
}

/// The slot a transmit served leads the life it led, and no other life has a new act.
#[verifier::spinoff_prover]
proof fn lemma_transmit_who(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, i: int)
    requires
        u is Transmit,
        i == r.0.who[u->Transmit_slot],
        old.slots.contains_key(u->Transmit_slot),
        world_ok(old, r.0),
        unit_ok(old, u, new),
    ensures
        ({
            let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
            &&& w2.who.contains_key(u->Transmit_slot) && w2.who[u->Transmit_slot] == i
            &&& 0 <= i < w.ls.len() && w2.ls.len() == w.ls.len()
            &&& forall|j: int| 0 <= j < w2.ls.len() && j != i ==> (#[trigger] w2.ls[j]).acts == w.ls[j].acts
        }),
{
    let c = u->Transmit_slot;
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
}

/// What the connection says of the life after the transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_state(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, i: int)
    requires
        u is Transmit,
        i == r.0.who[u->Transmit_slot],
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        all_led(new, led_next(old, u, new, p, r).0),
        lives_shut(new, led_next(old, u, new, p, r).0),
        apps_told(new, led_next(old, u, new, p, r).0),
        lives_out(new, led_next(old, u, new, p, r).0),
    ensures
        ({
            let (m, q) = (led_next(old, u, new, p, r).0.ls[i], new.slots[u->Transmit_slot].q);
            &&& led_ok(m, q)
            &&& slot_told(new.hist, cfg, m, q)
            &&& sents(m.acts) == sent_log(q)
            &&& shut_by(sents(m.acts), q.v_conn_spec())
            &&& ended_so(h, m.acts, q)
            &&& out_in(q, m)
            &&& opened_none(frames_out(h, m.acts))
        }),
{
    reveal(step_of);
    let w2 = led_next(old, u, new, p, r).0;
    let c = u->Transmit_slot;
    lemma_slot_credit(old, c, u->Transmit_now, new);
    lemma_transmit_who(old, u, new, p, r, i);
    let q = new.slots[c].q;
    let m = w2.ls[i];
    assert(slot_told(new.hist, cfg, m, q)) by {
        reveal(heard_ok);
    }
    lemma_led_within(h, cfg, m, q, new.hist);
    lemma_within_none(tls(h, cfg, m, m.acts).1, bare(frames_in(h, m.acts)), frames_out(h, m.acts));
    assert(led_ok(m, q)) by {
        reveal(all_led);
    }
    assert(shut_by(sents(m.acts), q.v_conn_spec())) by {
        reveal(lives_shut);
    }
    assert(ended_so(h, m.acts, q)) by {
        reveal(apps_told);
        lemma_ended_later(new.hist, h, m.acts, q);
    }
    assert(out_in(q, m)) by {
        reveal(lives_out);
    }
}

/// What the transmit added to the life.
#[verifier::spinoff_prover]
proof fn lemma_transmit_since(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, i: int)
    requires
        u is Transmit,
        i == r.0.who[u->Transmit_slot],
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        all_led(old, r.0),
        logs_ok(old, r.0),
        opens_quiet(old, r.0),
        opens_heed(h, old, r.0),
    ensures
        ({
            let (l, m, q) = (r.0.ls[i], led_next(old, u, new, p, r).0.ls[i], new.slots[u->Transmit_slot].q);
            &&& quiet_since(h, m, q, sents(m.acts.take(l.acts.len() as int)).len() as int)
            &&& sends_from(m.acts, l.acts.len() as int)
            &&& clean_since(q, sents(m.acts.take(l.acts.len() as int)).len() as int)
        }),
{
    reveal(step_of);
    let c = u->Transmit_slot;
    let m = led_next(old, u, new, p, r).0.ls[i];
    crate::lifted::lemma_sent_step(old, u, new, p, r);
    assert(sent_ok(old, c, u->Transmit_now, new));
    assert(life_grows(r.0.ls[i], m));
    lemma_life_clean(old, c, u->Transmit_now, new, r.0, m);
    lemma_life_quiet(h, old, c, u->Transmit_now, new, r.0, m);
}

/// The life that each connection leads wrote what the connection did on our control stream.
#[verifier::opaque]
pub open spec fn lives_out(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> out_in(s.slots[c].q, w.ls[w.who[c]])
}

/// At every view of a run.
pub proof fn lemma_lives_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_out(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::wrote::lemma_wrote_upto(h, cfg, run, units, k);
    assert(crate::wrote::wrote(s, w)) by { reveal(crate::wrote::led_at) }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies out_in(s.slots[c].q, w.ls[w.who[c]]) by {
        let q = s.slots[c].q;
        crate::wrote::lemma_out_of(q);
        assert(w.ls[w.who[c]].out == crate::wrote::out_of(q));
        if (q.h3s.emitted)(3).len() > 0 {
            assert(crate::wrote::out_of(q).contains_key(3));
        }
    }
    reveal(lives_out);
}

/// The life of the slot a transmit served; the others stay.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_life(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, i: int)
    requires
        u is Transmit,
        i == r.0.who[u->Transmit_slot],
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        all_led(old, r.0),
        logs_ok(old, r.0),
        all_led(new, led_next(old, u, new, p, r).0),
        lives_shut(new, led_next(old, u, new, p, r).0),
        apps_told(new, led_next(old, u, new, p, r).0),
        lives_out(new, led_next(old, u, new, p, r).0),
        opens_quiet(old, r.0),
        opens_heed(h, old, r.0),
    ensures
        ({
            let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
            &&& 0 <= i < ls.len() && ls2.len() == ls.len()
            &&& forall|j: int| 0 <= j < ls2.len() && j != i ==> (#[trigger] ls2[j]).acts == ls[j].acts
            &&& just_sent(h, cfg, ls2[i], new.slots[u->Transmit_slot].q, new.hist, ls[i].acts.len() as int)
        }),
{
    lemma_transmit_state(h, cfg, old, u, new, p, r, i);
    lemma_transmit_since(h, cfg, old, u, new, p, r, i);
    reveal(step_of);
    lemma_transmit_who(old, u, new, p, r, i);
    reveal(just_sent);
}

/// What the life did not say of itself, but for its acts, is the transport parameters and the client's first ID.
pub proof fn lemma_early_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        l.tp == m.tp && l.odcid == m.odcid,
    ensures
        forall|q: SpecQuicServer| #[trigger] early_so(h, cfg, l, a, q) ==> early_so(h, cfg, m, a, q),
{
    reveal(early_so);
    crate::key_early::lemma_early_life(h, cfg, l, m, a);
}

/// What was grounded stays so as the life grows.
proof fn lemma_ground_kept(h: Seq<Ev>, cfg: SpecConfig, o: Map<int, int>, o2: Map<int, int>, j: int, l: Life, m: Life, i: int)
    requires
        life_grounded(h, cfg, o, j, l),
        o.submap_of(o2),
        l.acts.is_prefix_of(m.acts),
        l.tp == m.tp && l.odcid == m.odcid,
        forall|x: u64| #[trigger] l.out.contains_key(x) ==> m.out.contains_key(x) && l.out[x].is_prefix_of(m.out[x]),
        0 <= i < l.acts.len(),
    ensures
        grounded(h, cfg, o2, j, m, i),
{
    assert(grounded(h, cfg, o, j, l, i));
    reveal(grounded);
    lemma_early_as(h, cfg, l, m, l.acts.take(i));
    if let Act::Sent { ps, .. } = l.acts[i] {
        lemma_aead_more(h, o, o2, j, l.acts.take(i), ps);
        if !only_closes(ps) {
            lemma_heeds_grows(h, l, m, l.acts.take(i));
        }
    }
    assert(l.acts[i] == m.acts[i]);
    assert(l.acts.take(i) =~= m.acts.take(i));
}

proof fn lemma_transmit_ground(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        all_led(old, r.0),
        logs_ok(old, r.0),
        all_led(new, led_next(old, u, new, p, r).0),
        lives_shut(new, led_next(old, u, new, p, r).0),
        apps_told(new, led_next(old, u, new, p, r).0),
        lives_out(new, led_next(old, u, new, p, r).0),
        opens_quiet(old, r.0),
        opens_heed(h, old, r.0),
        lives_grounded(h, cfg, r.0.owner, r.0.ls),
        early_since(h, cfg, led_next(old, u, new, p, r).0.ls[r.0.who[u->Transmit_slot]],
            new.slots[u->Transmit_slot].q, r.0.ls[r.0.who[u->Transmit_slot]].acts.len() as int),
        r.0.owner.submap_of(led_next(old, u, new, p, r).0.owner),
        aead_since(h, led_next(old, u, new, p, r).0.owner, r.0.who[u->Transmit_slot], led_next(old, u, new, p, r).0.ls[r.0.who[u->Transmit_slot]],
            new.slots[u->Transmit_slot].q, r.0.ls[r.0.who[u->Transmit_slot]].acts.len() as int),
    ensures
        lives_grounded(h, cfg, led_next(old, u, new, p, r).0.owner, led_next(old, u, new, p, r).0.ls),
        sends_grounded(h, cfg, led_next(old, u, new, p, r).0.ls[r.0.who[u->Transmit_slot]], new.slots[u->Transmit_slot].q,
            r.0.ls[r.0.who[u->Transmit_slot]].acts.len() as int),
{
    let w2 = led_next(old, u, new, p, r).0;
    let i = r.0.who[u->Transmit_slot];
    lemma_transmit_life(h, cfg, old, u, new, p, r, i);
    let q = new.slots[u->Transmit_slot].q;
    let (o, o2) = (r.0.owner, w2.owner);
    assert(grows(r.0.ls, w2.ls)) by {
        reveal(step_of);
    }
    let n = r.0.ls[i].acts.len() as int;
    assert forall|j: int| 0 <= j < w2.ls.len() implies life_grounded(h, cfg, o2, j, #[trigger] w2.ls[j]) by {
        assert(life_grows(r.0.ls[j], w2.ls[j]));
        assert(life_grounded(h, cfg, o, j, r.0.ls[j]));
        assert forall|k: int| 0 <= k < w2.ls[j].acts.len() implies #[trigger] grounded(h, cfg, o2, j, w2.ls[j], k) by {
            if k < r.0.ls[j].acts.len() {
                lemma_ground_kept(h, cfg, o, o2, j, r.0.ls[j], w2.ls[j], k);
            } else {
                assert(j == i);
                lemma_ground_sent(h, cfg, o2, j, w2.ls[i], q, new.hist, n, k);
            }
        }
    }
    assert forall|k: int| n <= k < w2.ls[i].acts.len() implies ((#[trigger] w2.ls[i].acts[k]) matches Act::Sent { ps, .. } ==> ground(
        h, cfg.chains, w2.ls[i].tp, w2.ls[i].acts.take(k), ps, q)) by {
        lemma_ground_sent(h, cfg, o2, i, w2.ls[i], q, new.hist, n, k);
    }
}

/// Of the life that a transmit served.
#[verifier::spinoff_prover]
proof fn lemma_early_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
    ensures
        ({
            let (r, r2, c) = (led_of(run, units, i), led_of(run, units, i + 1), units[i]->Transmit_slot);
            early_since(h, cfg, r2.0.ls[r.0.who[c]], run[i + 1].slots[c].q, r.0.ls[r.0.who[c]].acts.len() as int)
        }),
{
    hide(server_ok_run);
    let (r, r2, c) = (led_of(run, units, i), led_of(run, units, i + 1), units[i]->Transmit_slot);
    let (l, m) = (r.0.ls[r.0.who[c]], r2.0.ls[r.0.who[c]]);
    assert forall|k: int| l.acts.len() <= k < m.acts.len() implies early_so(h, cfg, m, #[trigger] m.acts.take(k), run[i + 1].slots[c].q) by {
        reveal(early_so);
        if refused_in(run[i + 1].slots[c].q.log, KEY_UPDATE_ERROR) {
            crate::key_early::lemma_early_sends(h, cfg, run, units, i, k);
        }
    }
}

/// So too.
proof fn lemma_aead_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        0 <= i < units.len(),
        units[i] is Transmit,
    ensures
        ({
            let (r, r2, c) = (led_of(run, units, i), led_of(run, units, i + 1), units[i]->Transmit_slot);
            aead_since(h, r2.0.owner, r.0.who[c], r2.0.ls[r.0.who[c]], run[i + 1].slots[c].q, r.0.ls[r.0.who[c]].acts.len() as int)
        }),
{
    hide(server_ok_run);
    let (r, r2, c) = (led_of(run, units, i), led_of(run, units, i + 1), units[i]->Transmit_slot);
    let (l, m) = (r.0.ls[r.0.who[c]], r2.0.ls[r.0.who[c]]);
    assert forall|k: int| l.acts.len() <= k < m.acts.len() implies ((#[trigger] m.acts[k]) matches Act::Sent { ps, .. } ==> aead_so(
        h, r2.0.owner, r.0.who[c], m.acts.take(k), ps, run[i + 1].slots[c].q)) by {
        crate::key_early::lemma_aead_sends(h, cfg, run, units, i, k);
    }
}

/// Any other unit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_ground(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        !(u is Transmit),
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_grounded(h, cfg, r.0.owner, r.0.ls),
        r.0.owner.submap_of(led_next(old, u, new, p, r).0.owner),
    ensures
        lives_grounded(h, cfg, led_next(old, u, new, p, r).0.owner, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
    let (o, o2) = (r.0.owner, led_next(old, u, new, p, r).0.owner);
    lemma_unit_silent(old, u, new, r.0);
    let w1 = acts_next(old, u, new, r.0);
    assert(ls2.len() == w1.ls.len() && forall|j: int| 0 <= j < ls2.len() ==> (#[trigger] ls2[j]).acts == w1.ls[j].acts) by {
        reveal(led_next);
    }
    assert forall|j: int| 0 <= j < ls2.len() implies life_grounded(h, cfg, o2, j, #[trigger] ls2[j]) by {
        assert(sents(w1.ls[j].acts) == sents(ls2[j].acts));
        let l = if j < ls.len() { ls[j] } else { Life { acts: Seq::empty(), ..ls2[j] } };
        if j < ls.len() {
            assert(life_grows(ls[j], ls2[j]));
            assert(life_grounded(h, cfg, o, j, ls[j]));
        } else {
            assert(life_grounded(h, cfg, o, j, l));
        }
        assert forall|k: int| 0 <= k < ls2[j].acts.len() implies #[trigger] grounded(h, cfg, o2, j, ls2[j], k) by {
            if k < l.acts.len() {
                lemma_ground_kept(h, cfg, o, o2, j, l, ls2[j], k);
            } else {
                lemma_none_sent(l.acts, ls2[j].acts, k);
                reveal(grounded);
            }
        }
    }
}

/// The connection that a transmit unit of a run leaves is behind each datagram it sent.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_grounds(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
    ensures
        ({
            let (w, w2, c) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, units[i]->Transmit_slot);
            sends_grounded(h, cfg, w2.ls[w.who[c]], run[i + 1].slots[c].q, w.ls[w.who[c]].acts.len() as int)
        }),
{
    hide(server_ok_run);
    let k = i + 1;
    lemma_grounds_upto(h, cfg, run, units, i);
    lemma_step_of(h, cfg, run, units, i);
    let (p, r) = (place_of(run, units, i), led_of(run, units, i));
    crate::home_room::lemma_owner_up(h, cfg, run, units, i);
    lemma_led_known(h, cfg, run, units, i);
    lemma_run_led(h, cfg, run, units, i);
    lemma_led_known(h, cfg, run, units, k);
    lemma_shut_upto(h, cfg, run, units, k);
    lemma_apps_upto(h, cfg, run, units, k);
    lemma_lives_out(h, cfg, run, units, k);
    lemma_opens_quiet(h, cfg, run, units, i);
    lemma_opens_heed(h, cfg, run, units, i);
    lemma_early_step(h, cfg, run, units, i);
    lemma_aead_step(h, cfg, run, units, i);
    lemma_transmit_ground(h, cfg, run[i], units[i], run[k], p, r);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_grounds_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_grounded(h, cfg, led_of(run, units, k).0.owner, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_grounds_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        let (p, r) = (place_of(run, units, i), led_of(run, units, i));
        crate::home_room::lemma_owner_up(h, cfg, run, units, i);
        if units[i] is Transmit {
            lemma_led_known(h, cfg, run, units, i);
            lemma_run_led(h, cfg, run, units, i);
            lemma_led_known(h, cfg, run, units, k);
            lemma_shut_upto(h, cfg, run, units, k);
            lemma_apps_upto(h, cfg, run, units, k);
            lemma_lives_out(h, cfg, run, units, k);
            lemma_opens_quiet(h, cfg, run, units, i);
            lemma_opens_heed(h, cfg, run, units, i);
            lemma_early_step(h, cfg, run, units, i);
            lemma_aead_step(h, cfg, run, units, i);
            lemma_transmit_ground(h, cfg, run[i], units[i], run[k], p, r);
        } else {
            lemma_quiet_ground(h, cfg, run[i], units[i], run[k], p, r);
        }
    }
}

} // verus!
