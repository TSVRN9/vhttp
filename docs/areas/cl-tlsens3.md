# cl-tlsens3: which keys, when, and why a close

Goes on from cl-tlsens2 (docs/areas/cl-tlsens2.md: its decisions stand). Order: B5, B4, D1, D2, E6.

| Clause | State | Where |
|---|---|---|
| **H2** no Handshake keys once TLS is complete, whatever the phase | fixed, proved | quictls `qsg_done_ok`; docs/rca/2026-12-24-complete-but-not-told.md |
| **B5** no packet under discarded keys | proved over the lives, but for one kind of close (below) | quictls `in_use`, `sealed_in_use` in `tx_sealed`; shell `keys_in_use` in `master::dgrams_sealed` |
| **B4** we update our keys only when `gen_ok` allows it | proved over the lives, but for the acknowledgement, closes and ill-shaped datagrams (below) | quictls `updates.rs`; shell `gens.rs`, `gens_led` in `master::sealed_ok` |
| **D1** a transport close has a code the RFC gives | proved over the lives, but for what `close_known` names (rows mm-close-aead, -early, -ids, -milder; for HTTP/3's, docs/areas/cl-closes.md) | quictls `why_known.rs`; shell `judged.rs`, `tls_judged.rs`, `closing_frame.rs`, `why_run.rs`, `grounds.rs`, `reasons.rs`; `closes_known` in `master::accounts_proved` |
| **D2** after a violation only the close | proved over the lives for everything but HTTP/3's errors on request streams and resets (rows mm-end-request, mm-end-reset) | quictls `clean`, `unbroken` (`unbroken.rs`); shell `open_sent.rs`, `grounds.rs`, `frame_ends.rs`, `ends_on.rs`; `errors_end` in `master::accounts_proved` |
| **E6** `moves` | open, not begun (row moves-lift; below) | |

The heads at which each clause was first proved: B5 `1deb30efc`, B4 `9dde59a23`, D1 `12c4e1c65`, D2 `f5f28f942`. Each passed the full check under seed 0 only, and `why_run::lemma_led_known`
(10.1M on seed 4) was split after all of them: land the head named in the last commit, not one of these.

## Decisions

- **B5's one exception is named, not excused.** A close may go out under Initial keys after the Handshake packet that discards them, if no datagram was taken up since: that packet ended the connection, and
  quic keeps the Initial space (need 3 below, row mm-initial-close). `keys_in_use` allows only that: all its frames are closes (`only_close`), and `hs_last` says that no later datagram was taken up. In
  `life_ok` there is no exception. When quic meets need 3, `hs_last` goes from `taken_same`, `in_use` and `keys_in_use`.
- **`hs_last` is said of the log, whatever the phase**, and carried to the acts through `norm`: positions differ between the two, but the count of kept entries does not (`heard_fold::lemma_hs_same`).
- **`qs_complete_ok` holds of a closed connection too** (`Complete` has 1-RTT live), so the Handshake half of B5 needs no exception.

- **B4 is `gen_ok` without its acknowledgement** (`gens_led`), beside it and not in its place: `life_ok` still asks `gen_ok`, and `critic/sealed.rs` proves that `gen_ok` gives `gens_led`. The generation held
  is the last one the acts used, or the next: the next only between the client's update and our first packet in it, since a datagram that turns our own keys has a 1-RTT packet (`tx_turned`).
- **An update is read off the key phase's sum** (`kp_sum`: generation, whether a packet went out in it, whether the client's update is unanswered), not off its keys: three fields carry the induction.
- **The time bound of `authentic`** comes from the clock alone (`gens::lemma_came_by`): a life not over has ticked at every clock read since it began, so no invariant carries it.

- **D1 goes through the connection's record, not the step that closed.** A connection keeps its reason in what it logged (`why_known`), so the clause needs no history of steps: at each close sent there is a
  connection (`grounds::ground`) whose log is the acts' so far and whose record gives the reason; only then is it translated to the acts.
- **`why_known` speaks of Closing; `reasoned` of every ended phase.** A connection can be over (no packet number left, or the client's own close) by the view after its close went out. `reasoned` begins with the
  datagram that carries the close (`lemma_close_reasoned`) and every call keeps it.
- **D2 is what an open connection's record cannot show** (`unbroken`), not what each step does. It is read off the glue's invariant at every view (TLS not failed, its readers empty, nothing arrived past them, the
  parameters parsed and naming the client's ID), so a call keeps it for free. In the shell a datagram with any other frame than a close went from a connection open when its unit began (`clean_since`).
- **MM-133: what ends a connection is less than what it may end with.** `broken` gives the codes; `must_end` leaves out the SHOULDs and what the datagrams do not show (`may_pass`). Our server does go on after a
  changed final size on a stream it has forgotten, and after a STOP_SENDING for stream 3 before its first byte, so `life_ok` refused it.
- **MM-130 to MM-132** made `may_close` take three lawful closes that it refused: a NEW_CONNECTION_ID against the client's handshake ID, RETIRE_CONNECTION_ID of our number 0, and CRYPTO past the buffer whose
  gap a later frame of the packet fills.

## E6: what `moves` needs

`no_wait_over` bounds how long a connection waits for its turn; `moves` asks that the turn does what was owed. So each duty needs its half of E1 to E3 over the lives first, and those are open:

| `Duty` | Needs |
|---|---|
| `Tls`, `Read`, `Fin` | that an open connection off the backlog ring gave TLS and HTTP/3 all that came in order (quictls `v_tls_fed`, `v_has_backlog_spec`), as an ensures of its steps like `unbroken`; and that a pump reads 4096 bytes or all |
| `Reply` | `owed_reply` of the acts as `none_owed` counts it (docs/areas/cl-fed.md, Left) |
| `Wake`, `Probe`, `Settle`, `Persist` | the acts of recovery (row owes-lift), `end_at` and `idle_at` (E5) |
| `Stream`, `Crypto`, `Done`, `Challenge`, `Reset`, `Stop`, `Echo`, `Data`, `StreamData`, `Streams`, `Control` | `owes_none` over the lives (row owes-lift) |
| `Retire`, `NewId` | row dq-ctrl-out, and that IDs are issued without a datagram (row owes-lift) |
| `Close` | row dq-close-sent |

For all of them: `live` of the acts as the Open phase, and the price of a bad draw (row moves-lift, 1 and 2). The count itself is no trouble: clock reads are the turns and the asides, at most `2 * 204 + 1` where `stall_turns()` is 1024.
And `no_wait_over` is ensured by `run_host` alone (`turns_of`), `accounts_proved` by every turn: `moves` goes beside the first.

## Needed of quic (crates/quic is another session's)

1 and 2: as in docs/areas/cl-tlsens2.md (session owes).

3. The Initial keys go with the first Handshake packet processed, also when that packet's own frames close the connection (RFC 9001 §4.9.1; session quicens2). Today such a close goes out in an Initial packet
   too. And quic says nothing of `live_i` on a datagram that closes the connection: `packets_from` and `packet_stops` should say that no space comes back to life, and that Initial is not live after a
   Handshake packet.

4. That a `Named` recovery event comes from an ACK frame of a packet processed (one in `rx_log`), as recov2's `paths_by` says of path validations; and `conn_rec_same` in `h3s_ensures_pump` (session quicens2;
   row mm-update-acked). `conn_ld_ok` ties the largest acknowledged to the history, so `gen_acked` follows from these.
5. A datagram polled holds a packet, and a 1-RTT packet only as its last (session owes; row mm-dgram-shape).
6. Of a datagram that closes the connection, which packets were processed before it closed (session quicens2; row mm-close-gen).
