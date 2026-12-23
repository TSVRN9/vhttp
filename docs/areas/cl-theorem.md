# cl-theorem: one landable branch of the master theorem

The master statement (`crates/shell/src/master.rs`, docs/master-theorem.md) lay on several branches that held most of each other. This
branch is all of them: phase-cl-incr's split proofs, phase-cl-mastercheck (c218407c), phase-cl-live (c64f8006), phase-cl-httpgaph3
(06cc125a), phase-srv-int (42a451568) and phase-cl-tlsland (c0e392360, the TLS work of phase-cl-halfrtt). Left out: phase-cl-ptoloss2, phase-cl-duvetquic. No new part of the theorem is proved here.

## Done

| Piece | Where |
|---|---|
| The critic's findings MM-60 to MM-93 against the merged statement: fixed ones are `*_rejects` lemmas, the others open rows | `critic/`, docs/areas/cl-mastercheck.md, docs/carryovers.tsv (`mm-*`) |
| MM-88, 90 and 92 are clauses (`missing`, `owes_left`, `key_drawn`); `key_drawn` is proved, `owes_left` is open | `master/recovery.rs`, `master/progress.rs`, `master.rs` |
| `:scheme` and `:authority` are checked against RFC 3986 §3.1 and §3.2 (rfcgap-authority-chars) | `h3::uri` |
| Every row of docs/master-theorem.md says what is proved | |
| `tools/incr/selftest.sh` failed now and then with no change: a new cache is made by one process now | docs/rca/2026-12-23-new-cache-race.md |

## Decisions

- **One draw a turn, two pools, each unit a part of its own.** The integration has a due timer served and then one more unit in one turn; live has
  every unit draw on its turn's one `Rand` event. Joined: the event holds both pools, the timer takes the first, the work (backlog step, datagram,
  a stopping server's step) the second, and the timer, if it is served again, what its first run left. A part is (event, 0, 1 or 2), and the parts of a
  run rise strictly (`draws::taken`), so `draws_once` still holds. Two `Rand` events a turn would have changed what every reader of the history counts on.
- **The second pool may be used only while no datagram was taken since the draw** (`work_free`), so MC-9's rule stands: no datagram is taken
  without a pool drawn for it.
- **`unlucky` covers either pool, or the same connection ID in both** (`pools_clash`): the statement excuses exactly the draws the server cannot use.
- **The authority grammar is all of RFC 3986 §3.2**, IPv6 and IPvFuture literals too, not a list of characters: one automaton, shared by the twins and the
  section fold, proved equal to the grammars read at their delimiters (`theorem_uri`), tested against the standard library's IPv6 parser. The full
  grammar trusts nothing behind it to parse again. What quiche, nghttp3 and hyperium's h3 accept here was not looked up.
- **`host` alone is checked for http and https only.** The ruling is about the two pseudo-header fields; a request of another scheme is answered 421.
- **phase-cl-tlsland joined:** the statement and its proofs (`master.rs`, `fair.rs`, `server.rs`, `compose.rs`) are this branch's, with tlsland's clause over the
  keys (`phases::keys_ok`) as a conjunct of `server_ok_run`. `unit_turn` (each unit a part of the draw) stays in place of its `unit_in_turn`: it says as much, and
  `draws_once` needs it. `part_quiet` (a stopping server's step reads the clock and draws at most once, then only sends) stays on `Server::part`; `aside_events`,
  the schedule's, also allows the stop. HANDSHAKE_DONE's step is stated once (`v_done_step(c, o)`). What the TLS clauses now give rows
  C1, C2, C4, B1, B2, B4 and B5, and what is missing for each, is in the rows: the lives have no act for what TLS did, so lifting them is new work.
- **Our key update comes after the poll and before the seal, and is proved from the state before the poll.** tlsland updates only with a datagram to send; the
  log of what was sent (B1's record) holds that datagram from the poll on, before a packet of it is sealed. So `initiate_kp` asks its invariant of the
  state before the poll, and `settle_sealed` has it back once the packets are sealed.
- **MC-16 and MC-17 fell with the join**, but for the Handshake keys, which the glue's invariant has and the statement does not (docs/areas/cl-mastercheck.md).
- **A datagram that closes a connection must have earned the code** (tlsland's `v_closed_for`), so MC-20 is open for draining only.
- **The automaton's struct has a private field in its public wrapper** (`Uri`): open, its 25 nested fields cost every query of the section decoder.

## Open

`accounts` as a whole: the lives have no acts for what was received. See the table in docs/master-theorem.md, and docs/carryovers.tsv for the
`mm-*` rows. `crates/shell/src/dry.rs` is an empty module (`flushed.rs` has its claim) and can go.

## State

Offered whole: the last commit's body lists every requires added, every ensures changed and what stands for each fn gone. Left to the merge: docs/roadmap.md's phase for
phase-cl-tlsland, and the rfc-quantity digests, which the reviewer renews.
