//! The peak of a turn: what each turn asks of the allocator, from its units' caps (`mem_ask`) to
//! `master::peak_ok` of every turn so far, and from there to the bytes held at any moment (`theorem_peak_shipped`).
//!
//! `peak_ok` is a conjunct of `master`, and `Server` ensures it with no premise. The caps rest on `mem_ask::sized()`, the sizes of
//! the types allocated: `host::serve_keyed` asks for them (`sizes_ok`, by `size_of`, whose answer vstd specifies) before it boots,
//! and `Units::lemma_capped` has every unit's cap from them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::*;
#[cfg(verus_keep_ghost)]
use crate::cost::lemma_mem_values;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::*;
#[cfg(verus_keep_ghost)]
use crate::mem_ask::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::conn::MAX_POLL_DGRAMS;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::{lemma_m_values, m_transmit};

verus! {

/// The datagrams sent from history `h0` to `h1`.
pub open spec fn turn_sends(h0: Seq<Ev>, h1: Seq<Ev>) -> nat {
    dgrams_out(h1.subrange(h0.len() as int, h1.len() as int))
}

/// What a turn, or a step of a stopping server, asked for: its cap at what it took in and sent, and every turn's.
#[verifier::opaque]
pub open spec fn turn_asked(h0: Seq<Ev>, h1: Seq<Ev>, asked: nat) -> bool {
    &&& asked <= m_turn(turn_in(h0, h1), turn_sends(h0, h1))
    &&& asked <= TURN_MEM()
}

proof fn lemma_out_split(h: Seq<Ev>, a: int, b: int, c: int)
    requires
        0 <= a <= b <= c <= h.len(),
    ensures
        dgrams_out(h.subrange(a, c)) == dgrams_out(h.subrange(a, b)) + dgrams_out(h.subrange(b, c)),
    decreases c - b,
{
    if c == b {
        assert(h.subrange(b, c) =~= Seq::<Ev>::empty());
        assert(h.subrange(a, c) =~= h.subrange(a, b));
    } else {
        lemma_out_split(h, a, b, c - 1);
        assert(h.subrange(a, c).drop_last() =~= h.subrange(a, c - 1));
        assert(h.subrange(b, c).drop_last() =~= h.subrange(b, c - 1));
    }
}

proof fn lemma_out_all(h: Seq<Ev>, a: int, b: int)
    requires
        0 <= a <= b <= h.len(),
        all_sent(h, a, b),
    ensures
        dgrams_out(h.subrange(a, b)) == b - a,
    decreases b - a,
{
    if b > a {
        lemma_out_all(h, a, b - 1);
        assert(h.subrange(a, b).drop_last() =~= h.subrange(a, b - 1));
        assert(h[b - 1] is Sent);
    } else {
        assert(h.subrange(a, b) =~= Seq::<Ev>::empty());
    }
}

/// A transmit's datagrams (`h3` to `h4`) are among those sent since `h0`.
pub proof fn lemma_sends_among(h0: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>)
    requires
        h0.len() <= h3.len() <= h4.len(),
        all_sent(h4, h3.len() as int, h4.len() as int),
    ensures
        grown(h3, h4) <= turn_sends(h0, h4),
{
    lemma_out_split(h4, h0.len() as int, h3.len() as int, h4.len() as int);
    lemma_out_all(h4, h3.len() as int, h4.len() as int);
}

/// What a unit's transmit may ask for rises with its datagrams.
pub proof fn lemma_transmit_rises(j: nat, k: nat)
    requires
        j <= k,
    ensures
        m_transmit() <= m_unit_transmit(j) <= m_unit_transmit(k),
{
    let t = m_transmit();
    assert(t <= (j + 2) * t && (j + 2) * t <= (k + 2) * t) by (nonlinear_arith)
        requires
            j <= k,
            t >= 0,
    ;
}

/// Every unit between the turn's timers keeps `m_middle`: a turn takes one of them, or none.
pub proof fn lemma_unit_asks(din: nat)
    ensures
        m_datagram(din) <= m_middle(din),
        m_unit_pump() <= m_middle(din),
        m_unit_part() <= m_unit_pump(),
{
    lemma_m_values();
}

/// A turn's halves, a timer's unit with `j` datagrams and the work with `k`, within the turn's cap.
pub proof fn lemma_two_asked(din: nat, j: nat, k: nat, out: nat)
    requires
        j + k <= out,
    ensures
        m_timer() + m_drain() + m_unit_transmit(j) + (m_middle(din) + m_timer() + m_drain() + m_unit_transmit(k)) <= m_turn(din, out),
{
    let t = m_transmit();
    assert((j + 2) * t + (k + 2) * t == (j + k + 4) * t) by (nonlinear_arith);
    assert((j + k + 4) * t <= (out + 4) * t) by (nonlinear_arith)
        requires
            j + k <= out,
            t >= 0,
    ;
}

/// `m_turn` rises in both arguments: at the longest datagram and the most datagrams of two transmits it is `TURN_MEM`.
pub proof fn lemma_asked_max(din: nat, j: nat, k: nat)
    requires
        din <= MAX_RECV,
        j <= MAX_POLL_DGRAMS,
        k <= MAX_POLL_DGRAMS,
    ensures
        m_turn(din, j + k) <= TURN_MEM(),
{
    lemma_turn_mem(din, j + k);
}

/// What a whole turn asked for, from its halves (`h0` with the clock and the draw is `h2`): a timer's half with `j`
/// datagrams (to `ht`), the work's with `k` (to `h4`).
pub proof fn lemma_turn_asked(h0: Seq<Ev>, h2: Seq<Ev>, ht: Seq<Ev>, h4: Seq<Ev>, din: nat, j: nat, k: nat, asked: nat)
    requires
        h0.len() <= h2.len(),
        half_hist(h2, ht, 0),
        half_hist(ht, h4, din),
        din == turn_in(h0, h4),
        din <= MAX_RECV,
        j == grown(h2, ht),
        j <= MAX_POLL_DGRAMS,
        k <= MAX_POLL_DGRAMS,
        k <= turn_sends(ht, h4),
        all_sent(ht, h2.len() as int, ht.len() as int),
        asked <= m_timer() + m_drain() + m_unit_transmit(j) + m_middle(din) + m_timer() + m_drain() + m_unit_transmit(k),
    ensures
        turn_asked(h0, h4, asked),
{
    reveal(turn_asked);
    let (n, m, t, z) = (h0.len() as int, h2.len() as int, ht.len() as int, h4.len() as int);
    lemma_out_split(h4, n, m, z);
    lemma_out_split(h4, m, t, z);
    assert(h4.subrange(m, t) =~= ht.subrange(m, t)) by {
        assert forall|i: int| m <= i < t implies h4[i] == ht[i] by {
            assert(h4.take(t)[i] == h4[i]);
        }
    }
    lemma_out_all(ht, m, t);
    lemma_two_asked(din, j, k, turn_sends(h0, h4));
    lemma_two_asked(din, j, k, j + k);
    lemma_asked_max(din, j, k);
}

/// A step of a stopping server asks for no more than a turn: a timer's unit ahead, its unit, and one transmit (`h3` to `h4`).
pub proof fn lemma_part_asked(h0: Seq<Ev>, h3: Seq<Ev>, h4: Seq<Ev>, asked: nat)
    requires
        h0.len() <= h3.len() <= h4.len(),
        all_sent(h4, h3.len() as int, h4.len() as int),
        grown(h3, h4) <= MAX_POLL_DGRAMS,
        turn_in(h0, h4) <= MAX_RECV,
        asked <= m_timer() + m_unit_part() + m_drain() + m_unit_transmit(grown(h3, h4)),
    ensures
        turn_asked(h0, h4, asked),
{
    reveal(turn_asked);
    let k = grown(h3, h4);
    let din = turn_in(h0, h4);
    lemma_sends_among(h0, h3, h4);
    lemma_unit_asks(din);
    lemma_two_asked(din, 0, k, turn_sends(h0, h4));
    lemma_two_asked(din, 0, k, k);
    lemma_asked_max(din, 0, k);
}

// =====================================================================================================================
// Every turn so far
// =====================================================================================================================

/// `peak_ok` for a history a turn extended.
pub proof fn lemma_peak_turn(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, asked: Seq<nat>, a: nat)
    requires
        peak_ok(h0, asked),
        turn_events_ok(h0, h1, last_now),
        turn_asked(h0, h1, a),
    ensures
        peak_ok(h1, asked.push(a)),
{
    reveal(peak_ok);
    reveal(turn_asked);
    let n = h0.len() as int;
    let c0 = clocks(h0);
    let c1 = clocks(h1);
    let r = asked.push(a);
    lemma_turn_clocks(h0, h1, last_now);
    lemma_clocks_in(h0);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] <= m_turn(
        recv_bytes(turn_of(h1, i)),
        dgrams_out(turn_of(h1, i)),
    ) && r[i] <= TURN_MEM() by {
        if i < c0.len() {
            assert(r[i] == asked[i]);
            assert(0 <= c0[i] < n);
            assert(c1[i] == c0[i]);
            if i + 1 < c0.len() {
                assert(0 <= c0[i + 1] < n);
                assert(c1[i + 1] == c0[i + 1]);
                assert(c0[i] < c0[i + 1]);
                assert(h1.take(n).subrange(c0[i], c0[i + 1]) =~= h1.subrange(c0[i], c0[i + 1]));
            } else {
                assert(h1.take(n).subrange(c0[i], n) =~= h1.subrange(c0[i], n));
            }
            assert(turn_of(h1, i) == turn_of(h0, i));
        } else {
            assert(turn_of(h1, i) == h1.subrange(n, h1.len() as int));
        }
    }
}

/// The operator's stop begins no turn and adds nothing to one.
pub proof fn lemma_peak_quiet(h: Seq<Ev>, asked: Seq<nat>)
    requires
        peak_ok(h, asked),
    ensures
        peak_ok(h.push(Ev::Stop), asked),
{
    reveal(peak_ok);
    let h1 = h.push(Ev::Stop);
    let n = h.len() as int;
    assert(h1.drop_last() =~= h);
    lemma_clocks_in(h);
    assert forall|i: int| 0 <= i < asked.len() implies #[trigger] asked[i] <= m_turn(
        recv_bytes(turn_of(h1, i)),
        dgrams_out(turn_of(h1, i)),
    ) && asked[i] <= TURN_MEM() by {
        let c = clocks(h);
        assert(0 <= c[i] < n);
        if i + 1 < c.len() {
            assert(0 <= c[i + 1] < n && c[i] < c[i + 1]);
            assert(turn_of(h1, i) =~= turn_of(h, i));
        } else {
            assert(turn_of(h1, i).drop_last() =~= turn_of(h, i));
        }
    }
}

/// A history with no clock read has had no turn.
pub proof fn lemma_peak_boot(h: Seq<Ev>)
    requires
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Clock),
    ensures
        peak_ok(h, Seq::empty()),
{
    reveal(peak_ok);
    lemma_cost_boot(h, Res { conns: Seq::empty(), mem: 0, steps: Seq::empty(), asked: Seq::empty(), boot: 0 });
}

/// The bytes held at any moment of any turn are at most 2,367,489,349 (2.20 GiB). `held` is what the server held when turn `i`
/// began: `mem_bounded` of the measurements then (`before`), which `Server` ensures after boot and after every turn. `since` is what the
/// turn had asked of the allocator by that moment: `Budget::asked` only rises, so it is at most the turn's whole. What the
/// turn gives back is not taken off, so the bytes held are at most the sum. Before the first turn the bytes held are at most `BOOT_MEM`, less than
/// this (`lemma_boot_below`). What `Io`'s implementation allocates is outside.
/// `asked` is what the code reports: that every buffer is reported, at its size, is not proved (carryover mem-ask-sites).
pub proof fn theorem_peak_shipped(h: Seq<Ev>, r: Res, before: Res, i: int, since: nat)
    requires
        peak_ok(h, r.asked),
        mem_bounded(before),
        0 <= i < r.asked.len(),
        since <= r.asked[i],
    ensures
        before.mem + since <= MEM_TOTAL() + TURN_MEM(),
        MEM_TOTAL() + TURN_MEM() == 2_367_489_349,
        r.boot <= BOOT_MEM() ==> r.boot <= MEM_TOTAL() + TURN_MEM(),
{
    reveal(peak_ok);
    if r.boot <= BOOT_MEM() {
        lemma_boot_below(r);
    }
    lemma_turn_mem(0, 0);
    lemma_mem_values();
    quictls::api::lemma_qs_cost_values();
}

/// No moment of a start holds more than a turn may: `MEM_TOTAL + TURN_MEM` bounds the server from its first file read on.
pub proof fn lemma_boot_below(r: Res)
    requires
        r.boot <= BOOT_MEM(),
    ensures
        r.boot <= MEM_TOTAL() + TURN_MEM(),
{
    lemma_turn_mem(0, 0);
    lemma_mem_values();
    quictls::api::lemma_qs_cost_values();
    crate::mem_ask::lemma_boot_mem(0, 0);
}

} // verus!
