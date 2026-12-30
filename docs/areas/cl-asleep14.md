# cl-asleep14: the arms of `shell::shut_silent::unshown`

Branch `phase-cl-asleep14`, from `origin/phase-cl-asleep13`.

## Arms
| Arm | State |
| --- | --- |
| `free_still`, client stayed, MUST or MAY reason, close held back, slot still `Closing` at the read | **Gone** (`gone_free`): `ending` or `lapsed`. |
| the same, slot left `Closing` before the read, nothing of the client's since | **Gone** (`gone_left`): `ending` or `lapsed`. |
| the same, but datagrams came after the close was held | Open, see below. |
| `free_still`, SHOULD-only reason | No history found; by reading there is none for a held close (not proved). |
| `free_still`, client moved; `idle_still`, client moved; packet count of a client that moved | Path branches. |
| `asked_path` | Open: the statement's `given_up` is narrower than the server's timer, see below. |
| `told_retire_again` with two paths | Open, see below. |

The premise `lives_asleep_rest` now also excludes `gone_free::free_held` and `gone_left::left_held` from both its conjuncts. Nothing else of it
changed; no `ensures` was weakened and no premise was added.

## What is proved
- `gone_free::lemma_free_held_done`: at a clock read a slot that is `Closing`, has sent no close and is held back (`uses_held::close_held`), for a
  reason of `must_close` or `may_close`, has to end or has lapsed: `uses_held::lemma_held_unanswered` gives `!may_answer`, and nothing live comes
  after (`slept::lemma_open_then`).
- `gone_left::lemma_left_done`: the same for a slot that is `Closed` at the read. It was held back at an earlier view (`gone_held::lemma_why_closed`),
  where the path was short of 292 bytes (`uses_held::lemma_view_short`); if nothing came from the client after the datagram with a packet of the acts
  (`left_at`), it is still short of 1200 at the read. Or its timer ran out, and it lapsed (`gone_waited::lemma_timer_read`).

## The corner left of a slot that left `Closing`
If the client sends more after the close was held back and the slot then goes `Closed` (a backlog keeps the slot), the statement's count of bytes
received grows, `may_answer` can turn true and `lapsed`'s third arm fails, though the server's connection is `Closed` and takes nothing in. Whether a
history gets there was not established.

## SHOULD-only reasons (by reading, nothing run)
`close_known` without `must_close` and `may_close` is `broken` with `may_pass`; of those only the ACK of a packet never sent (RFC 9000 §13.1) can be in
an Initial packet. A held close has a client that never sent a Handshake packet, so only Initial packets were taken. An Initial packet opens only in a
datagram of 1200 bytes or more, the server had sent at most three times what came before it, and sends nothing but a close after: there are 3600 bytes
of room, so the close is not held back. A proof needs "no packet goes out between that datagram and the close", a fact of the run that is not stated.
No clause of the statement needs a ruling.

## `asked_path`, client stayed: what is missing, and a question for a ruling
For a client that stayed, the one address is validated by the handshake and the only challenge is the MTU probe (`challenge_path` on
`needs_mtu_probe`). Unanswered, it fails the path (RFC 9000 §14.2), `fall_back` finds no other and closes silently. The proof wanted is
`master::no_path`, that is `given_up(x)` at the read. `given_up` asks `!came_from(h, a, i, x, t)` for every later act: no non-probing 1-RTT packet
from `x` at time `t = waits_until(..)` or later.

History (by reading; the order of timer and datagram within a turn was not checked):
1. Handshake completes with `x`; the server sends `x` a PATH_CHALLENGE in a 1200-byte datagram at time `u`.
2. The client never answers it.
3. At a time `>= t` and before the server's timer turn, the client's 1-RTT STREAM packet arrives from `x`.
4. The timer abandons the validation and marks the path as unable to carry 1200 bytes; there is no other path, so the connection is closed.

Then `asked_path` holds, `came_from` holds, so `given_up(x)` and `path_failed(x)` are false and so is `no_path`, though the server may not send there:

RFC 9000 §14.2: "If a QUIC endpoint determines that the PMTU between any pair of local and remote IP addresses cannot support the smallest allowed
maximum datagram size of 1200 bytes, it MUST immediately cease sending QUIC packets, except for those in PMTU probes or those containing
CONNECTION_CLOSE frames, on the affected path."

RFC 9000 §10: "An endpoint MAY discard connection state if it does not have a validated path on which it can send packets."

The clause: in `master::no_path`, accept a path that failed its 1200-byte check (the last disjunct of `path_failed`) without
`!came_from`. Nothing in `master` was changed. Besides the ruling, the proof needs `waits_until` to be at most quic's deadline (`3 * chal_pto`), over a
run (the recpaths branches' subject).

The same history bears on the premise itself: while the arm stands, the second conjunct assumes nothing of what that client sent is owed an answer.

## `told_retire_again` with two paths: what is missing
`gone::retire_end` is `conn_stranded`: every ID of the client's table is retired and no other path has one it may use. The statement's word is
`no_path`: for every validated address, given up, or no `cid_for`. Missing is a run invariant that ties quic's `peer_cids` table and each path's
`dcid` to the acts' `NEW_CONNECTION_ID` frames, `we_retired` and `id_goes`. Two paths means the client moved, so it also waits for the path branches.
