# cl-received: the received half of the master theorem

Rows B1, C1, C2 and C4 of docs/master-theorem.md, and of A1 that the packets are the acts'. All of it is ghost.

## Done

| Piece | Where |
|---|---|
| 1. `accept`, `receive_step` and `pump_step` say which datagram and draw each new log entry is of (`born_by`, `log_by`), and that the log stays one `acts_ok` allows; a pump keeps no datagram but the one kept before | `quictls/api_spec/qs_heard.rs`, `qs_step.rs` |
| An `Installed` entry names secrets that TLS's run over the log gave (`gave`, in `may_follow`), so a key of the log is a key of the acts | `quictls/api_spec/qs_acts.rs` |
| 2. A life has an act for every packet its connection took or refused and for every call of TLS, at the index of the datagram and of the draw in the history (`told_by`), kept by every unit (`heard_ok`) | `shell/heard.rs`, `heard_step.rs` |
| Each is checked against the history's own bytes: `opened_heard`, `refused_heard` (`acts_heard`), in `lives_told`, so in `accounted`, which boot and every turn ensure | `shell/heard_fold.rs`, `outs.rs` |
| No packet or call that a connection logged is left out: every connection of every view of the run has the life its first datagram began, told of all its log (`conns_told`, in `accounted`). Added in the landing: `acts_heard` is of the acts that are there, so an account that dropped every received act but the first, with any `tp` but the empty one, met it (`critic::master_rejects::lemma_hidden_packet_rejects`) | `shell/outs.rs` |
| Each packet came in the turn that took it, or was held back; each draw is a turn's; the first act is an Initial that names `l.odcid`, as its datagram does (`all_came`) | `shell/came.rs`, `quictls/api_spec/qs_late.rs` |
| Added in the landing: a life's ticks are the history's clock reads, each once and in order (`ticks_ok`, in `lives_told`), and before the first of them a life has its first datagram alone. `all_came` reads the turn off the last tick before an act, so an account that repeated an old tick could pass a late packet off as of that turn (`critic::received::lemma_ticks_back_rejects`, `lemma_untimed_packet_rejects`) | `shell/outs.rs`, `came.rs` |
| 3. Each call of TLS got bytes, at a level TLS had not left (`!level_over`), and at Initial and Handshake the next of that level's CRYPTO bytes that the packets before it carried (`tls_ok`): `tls_heard`, in `acts_heard` | `shell/fed.rs`, `quictls/api_spec/qs_fed.rs` |
| 3. C4: the parameters TLS sends name the ID of the datagram that began the life, and after a Retry the ID its token carries and the ID the Retry gave (`ids_told`, in `all_came`; the server's own parameters name none: `params_plain`, ensured by boot and each turn) | `shell/tp_ids.rs`, `quictls/api_spec/qs_tp.rs` |
| 4. MC-8: the server keeps its run and its lives (`Server::story`); boot, `turn`, `part` and `stop` ensure that this account explains the history (`accounted_by`) and goes on with the last one (`goes_on`: the run and units extended, the lives `grows`), and that its run ends at the server's own state (added in the landing). `accounted_by` has `conns_told`, so a kept account leaves nothing out either | `shell/story.rs`, `server.rs`, `wrote.rs` (`lemma_wrote_from`) |
| Each clause refuses a history that breaks it in one place: a logged entry left out, an act of the last turn forgotten, a packet of another turn, CRYPTO bytes skipped, another ID named | `shell/critic/received.rs` |

`lemma_wf` ensures `acts_ok` as part of `qs_inv` (`link_ok`); it did before this area, and the table said it did not.

## Decisions

- **The log and the acts are compared by what both keep** (`norm`): packets, refusals, TLS calls. Each fold of the statement over acts (`tls`,
  `largest_opened`, `was_opened`, `discarded`, `keys_of`) is then the log's fold, and `acts_ok` is used as it is. The alternative, to prove each clause again
  for the acts in every unit, would have a proof per clause and unit.
- **The Tls acts came with the Opened ones**: a Handshake or 1-RTT packet's keys are those of TLS's run over the acts, so `opened_ok` cannot be said without them.
- **A key update that came too early is no `Refused` act** (KEY_UPDATE_ERROR, RFC 9001 §6.2): `rfc_unprotect` gives no error for that packet, so
  `refused_ok` would be false of it, and `master/errors.rs` justifies its close from the packet's bytes.
- **The statement is not weakened.** `acts_heard` is `opened_ok` and `refused_ok` less `taken_rest`, a named predicate, and `lemma_heard_rest` proves that
  the two together are exactly the master's clauses.
- **The lives are a ghost field of `Server`, and a function of its run** (`led_of`, since cl-exact; docs/areas/cl-exact.md). They could not be one while `parts_of` chose where
  each unit drew for a whole run at once; `place_of` takes the first part still free, which a longer run does not change.
- What quiche, quinn and ngtcp2 do was not looked up: nothing here changes what the server does.

## Every packet that opens is an act, or the lives say why not (`received_ok`)

All of it is in `story::accounted_by`, of the history and its lives alone.

| Datagram | Statement | Reasons it takes |
|---|---|---|
| One that names a life (`names`) | `heard_out::all_heard_out`: each packet of it that opens under keys of the life, of a generation a server has to try (`must_try`) | `excused`, `was_over`, no room for its address (`takes_from`), an unlucky turn |
| One a life begins with | `first_out::all_first_heard`: each Initial of it that opens under the first Initial keys | `first_reason` (another ID, behind one in error, number opened or no room for it), `was_over` |
| One that completes a life's handshake | `second_out::all_second_heard`: from some act of it on, with the handshake complete and no 1-RTT packet opened yet, each 1-RTT packet of it that opens and has to be tried | `excused`, `was_over`, no room for its address, an unlucky turn, or another connection ID than the datagram's first packet (RFC 9000 §12.2, `to_another`) |

- `was_over` has why the connection ended (`end_known`, `over_why.rs`). Without a reason it is true of any life at the end of the history, and a server that goes deaf passed.
- A PATH_CHALLENGE of ours is a reason for an end only while no packet opened since had its answer (`master::asked_path`, `asked_from.rs`; row e4-end-wide has what is left).
- That the client had us retire connection IDs is a reason only if its datagrams had come from two addresses by then (`told_retire` and `moved_by`; `critic::met::lemma_retired_at_home_rejects`). A client at one address always
  leaves an ID: the frame that asks brings one it does not retire (RFC 9000 §19.15), and quic takes it for its one path (`conn_stranded` asks for two).
- The connection's half for the first datagram is `quictls::api_spec::qs_first`: it follows from `accepted_ok` alone, no exec fn ensures more. `conn_step_accept` gained
  one clause: the packet number records of a new connection are what its empty logs say (`conn_accept_recs`).

What these do not say:

- Packets of a datagram that came before the handshake was complete, and is kept until then (the stash): RFC 9001 §5.7 lets a server store them or not, so there is no duty; those ours opens are acts (`held_back`). That any 1-RTT packet is read late breaks no order `in_order_at` asks for: it is the last of its datagram (`second_pass.rs`; row mm-second-pass, closed).
- `excused_run::came_to` says that what was opened when a packet's turn came lies in front of it, not that what came later lies behind; the offset logged in `Opened` is a witness.
- `master::passed_over` reads for a handshake packet the address in use, the server the address of its first datagram (`homes`): one address until the handshake is complete (`early_home::all_early`).
- `must_try` asks for a generation of the client's keys from what came: the next one, the one in use while no newer packet came, and, once a 1-RTT packet was opened, the one in use or the one before it for a packet numbered below those that showed the generation after it, for a time after each of them (`still_due`). That time is three times the timer's granularity and the client's max_ack_delay together, not yet three times the whole probe timeout (row e4-gen-tried).
- Open rows: e4-end-wide, e4-gen-tried, gate-walk-errors.

## Left

| Gap | What closes it |
|---|---|
| ~~Lives of which only the first packet is told (`unheard`)~~ | Done (cl-processed): a new connection's log begins with the packet it was accepted for (`first_entry`), so there are none |
| ~~`taken_rest`: the packet went to an ID of ours~~ | Done (cl-parts): `rested.rs`, `acts_rested` |
| ~~`taken_rest`: an Initial's datagram has 1200 bytes, and its Source Connection ID is the first's~~ | Done (cl-parts): `rested.rs`, `acts_rested` |
| ~~`taken_rest`: generations rise with the packet numbers (RFC 9001 §6.4)~~ | Done (cl-parts): `rested.rs`, `acts_rested` |
| `act_ok` beside them: not `ending` | The quic half is done (cl-closejoin): `conn_step_on_datagram` ensures `conn_ends_last` (rfc_conn.rs): a connection that is not Open logs no packet and keeps its close, and a packet with a CONNECTION_CLOSE is the last one logged. A reset is `on_reset_candidate`, after which the connection is not Open. Left: the lift to the acts of the lives |
| ~~The first act's packet names `l.odcid` itself~~ | Done (cl-processed): `begins` (shell/came.rs) |
| ~~3. `tls_ok` at 1-RTT~~ | Done (cl-fed): `arrived_ok` has the 1-RTT stream, and `next_ok` no exception |
| ~~3. C4: the rest of `tp_ok`~~ | Done (cl-fed): `conn_accept_tp`, `params_told` |
| ~~That the account has no more than the log~~ | Done (cl-exact): `lives_are`, `critic::exact::lemma_act_invented_rejects`, `lemma_no_connection_rejects` |
| That TLS is given the CRYPTO bytes that came, not only that what it is given is the next of them | `v_tls_going`, `v_tls_fed` (quictls, `lemma_wf`) have it of the connection while it is open; lift them to the lives |
| 4. MC-8: `life_ok` of the account, and `lives_apart` | `accounted_by` has `lives_told`, the clauses proved so far. The finished theorem asks `accounts` of the same `Server::story` |

## State when cl-e4ends3 stopped (2026-12-28, usage limit)

Done: `must_try` asks for the old 1-RTT keys for a window after a newer packet came (`still_due`, `old_keys`); `tries_gen` is restated to what RFC 9001 §6 lets a server do
(MM-196); a Retire Prior To ends a connection only once its client had two addresses (e4-end-wide part 2).

Checked at the merge of the three pieces: the changed modules of quic, quictls and shell by `scripts/dev.sh` on seed 0, and the cheap gates. Not run at this head: any
whole crate, the unchanged users of changed statements, seeds 1-4, `cargo test`, ct-check. The last head checked on whole crates is 455eb0573 (`Ready`).

Left: rows e4-gen-tried and e4-end-wide, each saying what. Next step: `scripts/quick.sh` on quic, quictls and shell at this head; then the connection's PTO by the acts
for `still_due` (rows mm-rec-acts, mm-rec-paths).
