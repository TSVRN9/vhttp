# cl-lift: the master theorem's clauses, of the server's own lives

What is proved over the run (`server_ok_run`) is said here of the lives, by the names `master.rs` has. All of it is ghost, in `crates/shell`.

`master::accounts` is now `accounts_proved` and five clauses more. `story::accounted_by` has
`accounts_proved`, so `boot`, `turn`, `part` and `stop` ensure it of the server's own lives.

| Conjunct of `accounts` | Clause | State | Lemma |
|---|---|---|---|
| `begins_with` | | proved | `lifted::lemma_begins` |
| `life_timed` of each life: every clock read of its life, once, in order (was inside `life_ok`) | B1, E1 | proved | `lifted::lemma_lift_timed` |
| `numbers_rise` of each life: no packet number twice (was only inside `packet_allowed`) | B3 | proved | `numbers.rs` |
| `dgrams_sealed` of each life: a datagram as long as its packets is those, under the keys and generations its act names (was only inside `sent_allowed`) | B2 | proved | `sealed.rs` |
| `room_kept` of each life: no key seals more than its limit (a 1-RTT key: by the datagrams as long as their packets), and no more 1-RTT packets go than there are packet numbers (was only inside `sent_allowed`) | D4, in part | proved | `numbers.rs`, `worn.rs` |
| `credit_kept` of each life: no STREAM frame past the client's limits (named out of `frame_ok`) | B9 | proved | `credit.rs` |
| `causes_kept` of each life: what an ACK or RETIRE_CONNECTION_ID names came (named out of `frame_ok`) | B10, in part | proved | `causes.rs` |
| `ids_numbered` of each life: the IDs it issued are numbered in order (named out of `frame_ok`) | B10, in part | proved | `id_nums.rs` |
| `decided_once` of each whole life (`woven::whole`): a packet is acknowledged or lost once, after it was sent, counted once at most, after that, and acknowledged only if an ACK frame received before names it (`recovery_proved`; was only inside `act_ok`) | B7, B8, in part | proved | `judged.rs`, `judged_run.rs`, `acked_run.rs` |
| `owned_once`: each datagram is one connection's | | proved | `outs.rs` |
| `one_clock` | T1 | proved | `master_proof.rs` |
| `draws_apart`: `rand_apart` of every two lives, the draws given to TLS too | T2 | proved | `lifted.rs`, `fed_once.rs` |
| `resets_apart`: no Stateless Reset shows bytes of a draw given to TLS | T2, B11 | proved | `lifted::lemma_lift_reset_draw` |
| `sents_for`: every datagram sent has its cause | B11 | proved | `lifted::lemma_lift_sent`, `named.rs` |
| `life_ok` of each life | A to E | **open** | below |
| `ids_apart` of every two lives | T2 | **open** | below |
| `moves` | E6 | **open** | below |
| `received_ok` | E4 | **open** | below |
| `retry_first` | B11 | **open** | below |

Fourteen are proved. Five are left: `life_ok`, `ids_apart`, `moves`, `received_ok`, `retry_first`. `life_ok` is the large one: its `act_ok` holds B1, B2, B4 to B10, C, D and E5.

## What each open one needs

- **`retry_first`** (the last of `retry_ok`): a Retry answers an Initial to an ID that is no connection's first either. `sent_for` says it of the IDs we gave. Needs of
  quic: while a connection's Initial keys are live, the routes it asked for (`route_fold` of its CID updates) hold the client's first ID, so that an ID with no route is no live connection's first.
  quic's invariant has it (`routed_inv` over `routed_seq(live_i, odcid, ..)`, cid_route.rs); `lemma_issued_routed` ensures it of the IDs issued alone;
  and that those keys live until a Handshake packet is processed (`discarded` of the acts; quictls has it as `v_keys_dropped` one way only).
- **`ids_apart`**: the same ensures, for the first IDs. For those we gave, `drawn_for` (`named.rs`) puts them among the connection's draws, and the route table has one slot for each.
- **D3** (`sent_allowed`, after a close only the close): the run says it from the view on that the connection had ended (`sends_close`); the acts know of a close by its frame. Needs of quic, in
  `conn_step_poll_transmit`: a datagram polled from an Open connection has no CONNECTION_CLOSE frame. P3 (`only_close`) speaks of Closing alone. With it, `closed_by_us(acts) is Some` gives a connection that ended.
- **D1, D2** (`close_ok`, `ending`): `closes_said` and `frame_must` are over the connection's log. Needs that log's packets as the acts' (`acts_heard` has it), and
  for the reasons that are not frames (HTTP/3, TLS) the folds `h3_seen` and `tls` of the acts as the connection's state: `tls` is (`ran::tls_at`, cl-tlsens), `h3_seen` not yet.
- **B2** (`wire`): proved of every datagram that is as long as its packets (`dgrams_sealed`, cl-tlsens2). Needs of quic: that it logs no packet there are no keys for (docs/areas/cl-tlsens2.md).
- **E5** (`gone_ok`): `ends_ok` gives a passed deadline; the clause asks for the time in the acts (`end_at`, `idle_at`). Needs of quic: the idle and closing deadlines (`v_idle_term`, closed) as functions of the two logs.
- **E2** (`Duty::Reply`), **E6** (`moves`): need `h3_seen` of the acts as HTTP/3's state, as D2 does; `moves` counts turns by the acts' ticks (`life_timed`), and `no_wait_over` by the units.
- **E4** (`received_ok`): `all_came` gives that each act was in time. Needs of quic: a packet dropped as a duplicate is one that its space's record holds.
- **`tokens_ok`**, second half (one token, one ID): not provable of a MAC as a spec fn; it is an assumption about HMAC or it goes.

## Decisions

- **A conjunct is moved, not copied.** `accounts` is as strong as it was, but for the two mistakes below: `critic/caused.rs::lemma_retry_whole` puts `retry_ok` back together, and
  `critic/numbers.rs::lemma_life_numbers` shows that `numbers_rise` follows from `life_ok`.
- **The end of a connection has a place in the history** (`Act::Gone { at }`). A slot freed by a turn's timer is gone for the datagram of the same turn; with only clock reads to go by, `master.rs`
  called it alive and refused the lawful Stateless Reset (docs/rca/2026-12-24-state-gone-in-turn.md).
- **`unissued` (theorem.rs) says more**: no connection there drew the ID, not only that none issued it. The run then gives what the acts need: what a life gave is among its connection's draws.
- **D and E stop here.** D3 needs a clause of quic first; the others need HTTP/3's and TLS's state read off the acts, an induction over the log of its own, like `heard_fold.rs`. quic and quictls are another session's.
