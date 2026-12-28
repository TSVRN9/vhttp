//! What RFC 9000 §8 and RFC 9002 say over a connection's whole life, as facts of any connection `ConnApi` can be in: the
//! theorems over a recovery history (`ld_thm`, `ld_fold`, `ld_heard`) and over a path's (`path_run`) ask for a history that
//! was allowed; `conn_inv` and the path table's `wf` give it.
use super::conn_step::conn_step_on_datagram;
use super::conn_view::SpecConn;
use super::ld_fold::*;
use super::ld_heard::*;
use super::ld_run::{ld_ok, LdAct, LdRun};
use super::ld_thm::*;
use super::path_run::*;
use crate::amp::{recv_sum, sent_sum, validated_in, AmpEv};
use crate::api::conn::conn_inv;
use crate::api::ld_timer::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, SpecPlain};
use crate::lifecycle::{spec_sat3, spec_sat_add};
use crate::path::SpecPath;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// Loss recovery over a life `r`: at any two steps `i < j`, any packets `p`, `q` of a space `k` and any places `x`, `y` in flight or
/// in the backlog, and after any `m` steps, on any path `id`.
pub open spec fn recovery_life(
    r: LdRun, i: int, j: int, m: int, k: PacketKind, p: SpecRecord, q: SpecRecord, x: int, y: int, id: PathId,
) -> bool {
    // RFC 9000 §12.3: a space's packet numbers rise; a packet's fate is detected once.
    &&& sent_at(r, i, k, p) && sent_at(r, j, k, q) ==> p.pn < q.pn
    &&& detected_at(r, i, k, x) && detected_at(r, j, k, y) ==> r.at(i).fl[sp(k)][x].pn != r.at(j).fl[sp(k)][y].pn
    // RFC 9002 §6.1: lost only by the packet or the time threshold, below a packet an ACK named.
    &&& detected_at(r, i, k, x) && r.steps[i].act is Lost ==> {
        let l = r.at(i).fl[sp(k)][x];
        let (t, a) = (r.steps[i].act->Lost_now, r.steps[i].act->Lost_q);
        &&& sent_before(r, i, k, l)
        &&& exists|g: u64| #[trigger] named_before(r, i, k, g) && l.pn < g
            && (l.pn + 3 <= g || l.time + loss_delay_spec(r.at(i).v.rtt[a]) <= t)
    }
    // §7: within the window, but for a probe; and by no window that a loss has ended (§7.3.2).
    &&& sent_at(r, i, k, p) && !r.steps[i].act->probe && p.size > 0 ==> {
        &&& flight_bytes(r.at(i), p.path) + p.size <= r.at(i).v.cc[p.path].cwnd
        &&& 0 <= x < waiting(r.at(i).v.backlog).len() && waiting(r.at(i).v.backlog)[x].lost
            ==> waiting(r.at(i).v.backlog)[x].gen != r.at(i).v.space_gen[waiting(r.at(i).v.backlog)[x].space as int]
    }
    // §6.2.4, §6.2.1: no more probes than the timeouts owe, and the backoff counts the timeouts since the last reset.
    &&& probes_sent(r, m, k) + r.at(m).v.probes_owed[sp(k)] <= ptos(r, m)
    &&& r.at(m).v.pto_count == if ptos_since(r, m) < MAX_PTO_SHIFT { ptos_since(r, m) } else { MAX_PTO_SHIFT as nat }
    // §5, §7: the window and the RTT estimate are the RFC's folds of the events, each fate counted once and in order.
    &&& r.at(m).v.cc.contains_key(id) ==> window(r.at(m).v.cc[id]) == window_run(events(r, m), id) && r.at(m).v.rtt[id] == rtt_run(events(r, m), id)
    &&& detected(r, m) == taken(r, m) + waiting(r.at(m).v.backlog)
}

/// A path over its life, at any event `n` of it.
pub open spec fn path_life(p: SpecPath, n: int) -> bool {
    let t = p.amp_trace;
    // RFC 9000 §8.2.3: validated by the handshake or by the echo of the challenge last sent there.
    &&& p.state is Validated ==> exists|v: int| 0 <= v < t.len() && #[trigger] validated_by(t, v)
    &&& 0 <= n < t.len() ==> {
        // §8.2.1: a challenge sent has the data drawn for it, and is sent once.
        &&& t[n] is Asked ==> exists|s: int| 0 <= s < n && (#[trigger] t[s] matches AmpEv::Started { data, .. } && data == t[n]->Asked_data)
            && forall|u: int| s < u < n ==> !(#[trigger] t[u] is Asked)
        // §8.2.4: given up no sooner than three PTOs after it went.
        &&& t[n] is Expired ==> exists|s: int, c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(n), s, c)
            && t[n]->Expired_now >= spec_sat_add(c.1, spec_sat3(t[n]->Expired_pto_us))
        // §14.2: found too small no sooner than that.
        &&& t[n] is Small ==> exists|s: int, c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(n), s, c)
            && t[n]->Small_now >= spec_sat_add(c.1, spec_sat3(t[n]->Small_pto_us))
        // §8.1: until the address is validated, at most three times the bytes received.
        &&& t[n] is Sent && !validated_in(t.take(n)) ==> sent_sum(t.take(n)) + t[n]->Sent_0 <= 3 * recv_sum(t.take(n))
    }
}

proof fn lemma_recovery_life(r: LdRun, i: int, j: int, m: int, k: PacketKind, p: SpecRecord, q: SpecRecord, x: int, y: int, id: PathId)
    requires
        ld_ok(r),
        i < j,
        0 <= m <= r.steps.len(),
    ensures
        recovery_life(r, i, j, m, k, p, q, x, y, id),
{
    if sent_at(r, i, k, p) && sent_at(r, j, k, q) {
        theorem_sent_once(r, i, j, k, p, q);
    }
    if detected_at(r, i, k, x) {
        if detected_at(r, j, k, y) {
            theorem_detected_once(r, i, j, k, x, y);
        }
        if r.steps[i].act is Lost {
            theorem_lost_rfc9002_6_1(r, i, k, x);
        }
    }
    if sent_at(r, i, k, p) && !r.steps[i].act->probe && p.size > 0 {
        theorem_window_rfc9002_7(r, i, k, p);
        if 0 <= x < waiting(r.at(i).v.backlog).len() {
            theorem_none_on_stale_window_rfc9002_7_3_2(r, i, k, p, x);
        }
    }
    theorem_probes_rfc9002_6_2_4(r, m, k);
    if r.at(m).v.cc.contains_key(id) {
        theorem_window_run_rfc9002_7(r, m, id);
    }
    theorem_backoff_rfc9002_6_2_1(r, m);
    theorem_declared_in_order(r, m);
}

proof fn lemma_path_life(p: SpecPath, n: int)
    requires
        path_ran(p),
        crate::amp::amp_ok(p.amp_trace),
    ensures
        path_life(p, n),
{
    let t = p.amp_trace;
    if p.state is Validated {
        let v = theorem_validated_rfc9000_8_2_3(p);
        assert(validated_by(t, v));
    }
    reveal(path_ran);
    if 0 <= n < t.len() {
        if t[n] is Asked {
            let s = theorem_asked_rfc9000_8_2_1(t, n);
            assert(t[s] is Started);
        }
        if t[n] is Expired {
            let s = theorem_expired_rfc9000_8_2_4(t, n);
            let c = choose|c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(n), s, c)
                && t[n]->Expired_now >= spec_sat_add(c.1, spec_sat3(t[n]->Expired_pto_us));
            assert(asked_at(t.take(n), s, c));
        }
        if t[n] is Small {
            let s = theorem_small_rfc9000_14_2(t, n);
            let c = choose|c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(n), s, c)
                && t[n]->Small_now >= spec_sat_add(c.1, spec_sat3(t[n]->Small_pto_us));
            assert(asked_at(t.take(n), s, c));
        }
        if t[n] is Sent && !validated_in(t.take(n)) {
            theorem_amp_rfc9000_8_1(t, n);
        }
    }
}

/// Every connection's loss recovery and paths kept to the RFCs since it was accepted, and what a datagram that took it from
/// `v` to `w` did to its recovery was what the ACK frames in it said (RFC 9002 §2).
pub proof fn theorem_conn_life(
    v: SpecConn, w: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>,
    i: int, j: int, m: int, k: PacketKind, p: SpecRecord, q: SpecRecord, x: int, y: int, id: PathId, n: int,
)
    requires
        conn_inv(v),
        v.paths.paths.wf(),
        i < j,
        0 <= m <= v.ld.steps.len(),
    ensures
        recovery_life(v.ld, i, j, m, k, p, q, x, y, id),
        v.paths.paths.ever(id) ==> path_life(v.paths.paths.path(id), n),
        conn_inv(w) && conn_step_on_datagram(v, w, path, len, packets, error, now, rand) ==> all_heard(v.ld, w.ld, packets),
{
    reveal(crate::conn::conn_ld_ok);
    lemma_recovery_life(v.ld, i, j, m, k, p, q, x, y, id);
    v.paths.paths.lemma_wf();
    if v.paths.paths.ever(id) {
        lemma_path_life(v.paths.paths.path(id), n);
    }
    if conn_inv(w) && conn_step_on_datagram(v, w, path, len, packets, error, now, rand) {
        theorem_heard_rfc9002_2(v.rs->0, w.rs->0, v.ld, w.ld, path, packets, w.v_now_spec(), v.v_peer_ack_tp_spec(), w.v_rx_rec_req(v, path),
            w.v_rx_paths(v, len as nat, rand));
    }
}

} // verus!
