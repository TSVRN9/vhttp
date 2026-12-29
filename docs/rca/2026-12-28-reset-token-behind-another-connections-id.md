# A Stateless Reset behind another connection's ID is not compared (row cl-reset-corners (4), 2026-12-28)

Known from reading `rfc_route` (docs/areas/cl-recv.md); now reproduced by a test. **Not fixed.**

- **Defect**: `quic::route::rfc_route` takes the Destination Connection ID before the reset token. A datagram whose first bytes name connection b and whose last 16 are a token of connection j, from an
  address of j's, goes to b, which compares its own tokens alone. j goes on. RFC 9000 §10.3.1 compares with "all stateless reset tokens associated with the remote address", and lets the check be
  skipped only where a packet of the datagram was processed. An honest client gets here only if 8 bytes it drew are a live ID of ours.
- **Class**: C1 (a lookup that stops at the first key, where the RFC asks a second of the datagram the first key could not use).
- **Escape**: `rfc_route` is what `dispatch_ok` says of the server, so the unit proofs hold of it. `master::received_ok` does ask `reset_seen` of j; `assembly::resets_answered` is assumed for the
  datagrams of `resets_left::reset_corner`, and this is one.
- **Evidence**: `crates/shell/tests/respond_g.rs` `a_reset_behind_another_connections_id_is_heard` (`#[ignore]`) fails with "the reset did not end its connection".
- **What the fix needs** (R2c allows it): the route may give j the datagram only where `master::ends_in_ended_token` then holds, for b's packets are not read. That asks `is_reset_to` at
  `ev_peer(h[at])`: the ID of the token was sent to the very address the datagram came from. The server now routes a token by exactly that (`theorem::takes_token`, row reset-token-addr);
  what is missing is the proof from it to the acts. In order:
  1. of a connection that takes the token at `from`: `is_reset_to(h, acts, d, ev_peer(h[at]))` (`rfc_resets::reset_told_on` of the path, then `path_link::paths_told`);
  2. `shell_route`: `Existing(b)` with `reset_of` another j that is open and `takes_token` becomes `Reset(j)`; a datagram with no such token goes as before;
  3. the proofs that get `Existing(b)` from the Destination Connection ID (some 40 modules of the shell match it), and the statements over lives that say b opened the datagram
     (`heard_out`, `taken`), take `ends_in_ended_token` as the way out.
- **Blocks step 2** (read of `master`, 2026-12-29; no code changed): `master::limits::bytes_from` counts every datagram from an address that *names* the connection, read or not, and it is what
  says the amplification limit leaves room. If the route gives b's datagram to j, the server does not count it for b, so these ask for what the server may not send: `sent_allowed`
  (`d.len() >= MIN_INITIAL_DATAGRAM || !roomy(..)` of a PATH_CHALLENGE or PATH_RESPONSE), `due_at` (`ack_room`, `may_answer`) and `able` (`may_go`, `may_fly`, `may_reach`, `may_answer`) for `asleep_ok` and
  `moves`, and `close_fits` in `shut_unsaid` (`gone_ok`). It needs b not validated at that address: two connections of one address and port, or b migrating there later.
  R2c excuses only the opening and the errors of the packets. Ways out: the server counts the datagram's bytes for b without reading it (RFC 9000 §8.1; a unit that changes two slots,
  and an address b has no path at yet has nowhere to count them), or a ruling on `bytes_from`. No proved conjunct was seen to rest on it (the duties before validation that
  `rests` asks are bounded by `heard_room`, of bytes taken); that is from reading the definitions, not from a proof.
- **Without diverting** (read of `master`, 2026-12-29; no code changed): b gets the datagram as now, and j is told of the reset too. Telling j *always* makes `owned_once` false (in `accounts_woven`,
  proved of the server): `takes` counts `Opened`, `Refused` and `Reset`, so b's packet and j's `Reset` cannot both be at one datagram. It holds if j is told only where b took no packet and was not
  reset itself; where b opened one, `reset_seen(..) || opened_by_one` already excuses j (§10.3.1 lets the check be skipped). One case stays: b only *refuses* a packet of it (`Refused`, not
  `Opened`), and j's `Reset` is asked but cannot be given. One j at most (`owned_once`; `given_to_another` excuses the rest).
- **What that variant needs**: quic saying whether a datagram was taken (the receive log is ghost); and a unit that changes j after b's. `exact::taken_up` puts a `Reset` at the history
  position a unit *adds*, so a second unit that adds none gets no act, and the ledger takes each position to be unowned when its unit comes. That is a new `Unit` kind or a two-slot `Datagram`
  unit, through the unit relations and the lemmas over them (about 90 modules of the shell name `Unit::`).
