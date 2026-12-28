# A small path datagram was refused though the server's limit was spent (cl-actok, 2026-12-27)

- **Defect**: `master::sent_allowed` asked 1200 bytes of a datagram with a PATH_CHALLENGE or PATH_RESPONSE unless the anti-amplification limit does not let them go (RFC 9000 §8.2.1), and took for that limit the most that a server may count (`bytes_from`: every
  datagram that names the connection). A server that counts a path's bytes from the datagram whose packet added the path, as ours does, had less, sent the frame in a small datagram, and broke the clause.
- **Escape**: the limit is an upper bound where it forbids sending (§8.1), and the clause for the size read the same sum as a lower bound. A server may count less. No lemma derived the clause for a life; the row mm-path-room said so.
- **Class**: C12: a clause that refuses a lawful server. A bound on what a server may do is not what it must be able to do: a duty that is excused by a limit needs the least that the server must count, not the most.
- **Fix**: `full_fits` (MM-203), by a ruling: for this duty alone the clause counts the bytes from the address in datagrams of which a packet opened (`bytes_opened`). The upper bound on what is sent stays as it was (`bytes_from`).
- **Catch**: a proof: `room_told::lemma_lift_sized` derives it for every datagram of every life of a run, from quic's `conn_counted::lemma_path_sized` (a small path datagram goes only where the path's budget is short) and an induction over the run: a path's history counts
  no less than those bytes (`room_told::path_room`).
- **Evidence**: `critic::fixed::lemma_small_challenge_rejects` still refuses a small challenge where a full one may go. An address the acts call validated and quic does not: docs/rca/2026-12-28-late-path-response.md.
