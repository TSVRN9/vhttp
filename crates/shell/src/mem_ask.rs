//! What one unit and one turn may ask of the allocator, in bytes (row mem-turn-peak; docs/areas/cl-mem0.md). At any moment of
//! a turn the bytes held are at most those held at its start and those asked for since, so `MEM_TOTAL + TURN_MEM` bounds the
//! peak once each unit ensures its cap here. Nothing proves that yet: these are the caps, with the clauses of
//! `h3::api_spec::mem_ask`. Boot has mints of its own and is not covered.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;

verus! {

/// One operation of the route table.
pub open spec fn m_route_op() -> nat {
    0x4000
}

/// What follows the connection's call in a unit: one `poll_cid_updates` with at most `POLL_OUT_CAP` = 34 route operations, one
/// response of at most `RESP_MAX` = 1024 bytes, the retires, and a removal.
pub open spec fn m_tail() -> nat {
    m_cids() + 36 * m_route_op() + m_respond(0x400) + 0x1_0000 + 3 * m_small()
}

/// A unit on a datagram of `d` bytes: the header's copies or a reply of the shell's own, and `receive`, the dearest
/// call (`lemma_m_receive_most`).
pub open spec fn m_datagram(d: nat) -> nat {
    0x1_0000 + 4 * d + m_receive(d) + m_tail()
}

/// A timer's unit.
pub open spec fn m_timer() -> nat {
    m_timeout() + m_tail()
}

/// A backlog unit.
pub open spec fn m_unit_pump() -> nat {
    m_pump() + m_tail()
}

/// `part` or `stop` on one connection.
pub open spec fn m_unit_part() -> nat {
    m_goaway() + m_small() + m_tail()
}

/// A transmit that sends `k` datagrams, and its empty poll.
pub open spec fn m_unit_transmit(k: nat) -> nat {
    (k + 1) * m_transmit()
}

/// The unit between a turn's two timers: a datagram's or a pump.
pub open spec fn m_middle(d: nat) -> nat {
    if m_datagram(d) >= m_unit_pump() {
        m_datagram(d)
    } else {
        m_unit_pump()
    }
}

/// A turn that takes in `d` bytes and sends `k` datagrams in its two transmits.
pub open spec fn m_turn(d: nat, k: nat) -> nat {
    2 * m_timer() + m_middle(d) + (k + 2) * m_transmit()
}

/// `m_turn` at the longest datagram and at `2 * MAX_POLL_DGRAMS` = 1346 datagrams.
#[allow(non_snake_case)]
pub open spec fn TURN_MEM() -> nat {
    m_turn(65_535, 1346)
}

/// `m_turn` rises in both arguments, so `TURN_MEM` bounds every turn: 919 MiB, within the 1 GiB the plan allows.
pub proof fn lemma_turn_mem(d: nat, k: nat)
    requires
        d <= 65_535,
        k <= 1346,
    ensures
        m_turn(d, k) <= TURN_MEM(),
        TURN_MEM() == 964_294_779,
{
    lemma_m_values();
    lemma_m_receive_line(d);
    lemma_m_receive_line(65_535);
}

} // verus!
