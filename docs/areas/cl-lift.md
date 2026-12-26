# cl-lift: the master theorem's clauses, of the server's own lives

What is proved over the run (`server_ok_run`) is said here of the lives, by the names `master.rs` has. All of it is ghost, in `crates/shell`.

`master::accounts` is now `accounts_proved` and three clauses more. `story::accounted_by` has
`accounts_proved`, so `boot`, `turn`, `part` and `stop` ensure it of the server's own lives.

| Conjunct of `accounts` | Clause | State | Lemma |
|---|---|---|---|
| `begins_with` | | proved | `lifted::lemma_begins` |
| `life_timed` of each life: every clock read of its life, once, in order (was inside `life_ok`) | B1, E1 | proved | `lifted::lemma_lift_timed` |
| `numbers_rise` of each life: no packet number twice (was only inside `packet_allowed`) | B3 | proved | `numbers.rs` |
| `dgrams_sealed` of each life: a datagram is its packets, under the keys and generations its act names (was only inside `sent_allowed`) | B2 | proved | `sealed.rs` |
| `room_kept` of each life: no key seals more than its limit (a 1-RTT key: by the datagrams as long as their packets), and no more 1-RTT packets go than there are packet numbers (was only inside `sent_allowed`) | D4, in part | proved | `numbers.rs`, `worn.rs` |
| `credit_kept` of each life: no STREAM frame past the client's limits (named out of `frame_ok`) | B9 | proved | `credit.rs` |
| `causes_kept` of each life: what an ACK or RETIRE_CONNECTION_ID names came (named out of `frame_ok`) | B10, in part | proved | `causes.rs` |
| `ids_numbered` of each life: the IDs it issued are numbered in order (named out of `frame_ok`) | B10, in part | proved | `id_nums.rs` |
| `decided_once` of each whole life (`woven::whole`): a packet is acknowledged or lost once, after it was sent, counted once at most, after that, and acknowledged only if an ACK frame received before names it (`recovery_proved`; was only inside `act_ok`) | B7, B8, in part | proved | `decided.rs`, `judged_run.rs`, `acked_run.rs` |
| `owned_once`: each datagram is one connection's | | proved | `outs.rs` |
| `one_clock` | T1 | proved | `master_proof.rs` |
| `draws_apart`: `rand_apart` of every two lives, the draws given to TLS too | T2 | proved | `lifted.rs`, `fed_once.rs` |
| `resets_apart`: no Stateless Reset shows bytes of a draw given to TLS | T2, B11 | proved | `lifted::lemma_lift_reset_draw` |
| `amp_kept` of each life: at most three times what came for the connection from an address not validated (was only inside `sent_allowed`) | B6 | proved | `amps.rs`, `attributed.rs` |
| `sents_for`: every datagram sent has its cause | B11 | proved | `lifted::lemma_lift_sent`, `named.rs` |
| `reads_heard`, `replies_owed` of each life: what HTTP/3 read, and the response owed to it (were only in `act_ok`) | A1, A3 | proved | `h3_run.rs`, `owed.rs` |
| `crypto_given`, `crypto_said` of each life: TLS's calls and the CRYPTO frames sent (were only in `act_ok`) | C1, C3 | proved | `fed.rs`, `spoken.rs` |
| `params_told` of each life: the transport parameters | C4 | proved | `sourced.rs` |
| `ids_drawn_for`, `tokens_ok` of each life: each ID and token is a draw of the call that made it, and no ID is given twice | T2, B11 | proved | `given.rs` (cl-parts.md) |
| `goaways_ok` of each life: past every request answered, or read before the stop | A3 | proved | `parted.rs`, `early.rs` (cl-parts.md) |
| `acts_rested` of each life: `taken_rest` of each packet taken | B1 | proved | `rested.rs` (cl-parts.md) |
| `closes_known` of each life: a close has a code an RFC gives, but for the kinds it names (was only in `close_ok`) | D1, in part | proved | `reasons.rs` (cl-tlsens3.md) |
| `errors_end` of each life: after a violation of QUIC's or TLS's only closes (was only in `sent_allowed`) | D2, in part | proved | `ends_on.rs`, `frame_ends.rs` (cl-tlsens3.md) |
| `life_ok` of each life | A to E | **open** | below |
| `ids_apart` of every two lives | T2 | proved | `firsts::lemma_lift_apart` (cl-quicens2.md) |
| `moves` | E6 | **open** | below |
| `received_ok` | E4 | **open** | below |
| `retry_first` | B11 | proved | `lifted::lemma_lift_first`, `firsts.rs` (cl-quicens2.md), `once.rs` (cl-witness.md) |
| `close_last` of each life: after a close only that close (was only inside `sent_allowed`) | D3 | proved | `lifted::lemma_lift_close`, `shut.rs` (cl-quicens2.md) |
| `theirs_last` of each life: after the client's close only ours, a second time only for an error (was only inside `sent_allowed`, and too strict there: docs/rca/2026-12-26-close-behind-an-error.md) | D3 | proved | `theirs.rs` (cl-received) |
| `resets_last` of each life: nothing goes out after a Stateless Reset (was only inside `sent_allowed`) | D5 | proved | `drained.rs` (cl-received) |

Twenty-eight are proved. Three are left: `life_ok`, `moves`, `received_ok`. `life_ok` is the large one: its `act_ok` holds B1, B2, B4 to B10, C, D and E5.

## What each open one needs

- **D3**, what is left of it in `sent_allowed`: a close is sent again only when something came since (`heard_since`). `close_last`, `theirs_last` and `resets_last` have the rest. It needs three things.
  (1) quic: a close is owed again only by a datagram that came. `Lifecycle::on_recv_closing` alone sets `owed` after the first close, and `on_close_sent` clears it; `conn_fed` (from `a` to `b`, by `path`) does not say so. The conjunct:
  `b.v_closes() == a.v_closes()`, and `b.lc.lc.owed_spec() && b.v_closes() > 0 ==> a.lc.lc.owed_spec() || path is Some`; and `conn_polled` that a close sent clears it.
  (2) shell: by induction as in `amps.rs`, a slot that owes a close again has a datagram of its life's since the last sent. The stash is no exception: it is fed only while the connection is open.
  (3) shell: a datagram routed to a slot names its life (`names`). `reaches.rs` has the other direction only. quic takes the client's first ID out of the table when the Initial keys go (`rx.rs`, `CidUpdate::Remove`), as `names_first` has it.
  But the table also leads an ID to its connection that was drawn and whose NEW_CONNECTION_ID never went out, because the connection closed first (`cid_route::routed_ours` speaks of all issued). A client that guesses one gets the close again, and
  `names_given` says that the datagram named nothing. That is chance, no fault of the server (RFC 9000 §10.2.1 lets it answer what it attributes to the connection), but it cannot be proved: `heard_since` must first allow an ID of the life's own `ids`.
- **D1, D2** (`close_ok`, `ending`): `closes_known` and `errors_end` have all but the causes that the acts do not show (rows mm-close-aead, -early, -ids, -milder, -refused, -hsdone, -goaway) and some errors of HTTP/3's (rows mm-end-request, mm-end-reset).

- **D3**, what is left of it in `sent_allowed`: after the client's close, no close of ours that was not out before (`closed_by_them ==> closed_by_us is None`). `close_last` has the rest.
- **D1, D2** (`close_ok`, `ending`): `closes_known` and `errors_end` have every cause (docs/areas/cl-causes.md).
- **B2** (`wire`): proved of every datagram (`dgrams_sealed`, cl-tlsens2 and cl-owes2).
- **E5** (`gone_ok`): the ground of every drop and the idle deadline are done (`gone_known`, `gone_waited`; docs/areas/cl-r7.md). Left: how long a closed connection is kept (row e5-deadlines).
- **E2** (`Duty::Reply`, `Duty::Tls`): what it needs is in docs/areas/cl-fed.md.
- **E6** (`moves`): row moves-lift; docs/areas/cl-tlsens3.md, E6, says what each duty needs.
- **E4** (`received_ok`): `all_came` gives that each act was in time. The reason of every drop is proved over the run (cl-quicens3.md); what the lives still need is there.

## Decisions

- **A conjunct is moved, not copied.** `accounts` is as strong as it was, but for the two mistakes below: `critic/caused.rs::lemma_retry_whole` puts `retry_ok` back together, and
  `critic/numbers.rs::lemma_life_numbers` shows that `numbers_rise` follows from `life_ok`.
- **The end of a connection has a place in the history** (`Act::Gone { at }`). A slot freed by a turn's timer is gone for the datagram of the same turn; with only clock reads to go by, `master.rs`
  called it alive and refused the lawful Stateless Reset (docs/rca/2026-12-24-state-gone-in-turn.md).
- **`unissued` (theorem.rs) says more**: no connection there drew the ID, not only that none issued it. The run then gives what the acts need: what a life gave is among its connection's draws.
- **D and E stop here.** They need HTTP/3's and TLS's state read off the acts, an induction over the log of its own, like `heard_fold.rs`. quic and quictls are another session's.
