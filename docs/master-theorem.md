# The master theorem

`crates/shell/src/master.rs` states, in one open spec fn, what the shipped server does:

    master(h, cfg, ls, r) = params_ok(cfg) && df_asked(h) && key_drawn(h, cfg) && accounts(h, cfg, ls) && mem_bounded(r) && held_for(ls, r) && cost_ok(h, r)
         && peak_ok(h, r.asked) && r.boot <= BOOT_MEM()

`h` is the history (every datagram in and out, every clock read, every random draw), `cfg` the configuration, `r` the
server's own measurements (bytes held, steps and bytes asked for per turn). `ls` is a list of connections, each with the acts of its life in
order. `Server` keeps it as a ghost and a turn only adds to it (`goes_on`, MC-8). The list is a witness. It claims nothing:
`accounts` checks every act against the history's bytes with the RFCs' spec fns, and checks that every datagram in the
history is accounted for.

**Not proved yet, but put together.** `Server::boot` ensures `master` as it stands. `turn`, `part` and `stop` ensure `unproved(..) ==> master(..)`
(`mastered`, crates/shell/src/assembly.rs), of the server's own history, account and measurements. `shell::run` ensures it when the server ends, and
`host::served` has it of the whole process. `assembly::unproved` is the one place that names what is missing: see "What is left" below. Until it is
empty the statement stands as written, and what is not proved is listed here, never weakened there.

## What is left

`assembly::unproved` is a conjunction of three premises. Each is a named spec fn; when one is proved, its conjunct is deleted there and its lemma is called in
`assembly::lemma_accounts`. Where a premise is false of a run, the server ensures nothing of `accounts` as a whole for that run, only the parts listed under "Ensured today".

Two of them ask no more than the statement does: `resets_answered` is a part of a conjunct of `accounts`, word for word, and `acts_left` is `act_ok` of every act or less. `lives_asleep_rest` asks more: it is
what `moves::theorem_moves` needs of the server's own schedule: at every clock read, slept or not, what a connection sends is not owed (but for `uses_rest::settled_duty`, `uses_hs::hs_settled` and `queued_duty` and `again_owed` of an open one, and `rested_duty` of an open one not queued, proved), and what
waits for time is owed only if its timer is due; and a connection no longer open, which shows no end (`shut_owes::end_shown`) and is over for a reason of `shut_silent::unshown`, owes no `Tls`, `Read`, `Fin` or
`Reply` duty (row moves-lift). That an open connection owes none of those four but while the backlog has it queued is proved (`uses_rest::lemma_lives_asleep`); so is, of an open connection
not queued whose client had not moved, every duty that `master::lifted` names, at every clock read and not only at a wait (`rested_duty`).

| Premise | Conjunct of `accounts` it is for | Clauses | Rows |
|---|---|---|---|
| `acts_left` | `life_ok`: `act_ok` of every act, but for what is proved of it (`act_ok::lemma_lives_ok`): of each act, `act_ok` or what its arm names as open (`act_ok::act_left`); of a client with several addresses, where `paths_join::paths_held`, only what `act_ok::act_left_held` names of a datagram sent, and of a window's growth nothing (docs/areas/cl-recpaths.md, "The join") | B, C, D, E5 | mm-rec-paths, mm-path-act, mm-path-window, mm-persist-all, mm-reset-through, mm-quits-settled, e5-deadlines |
| `lives_asleep_rest` | `life_ok`: `asleep_ok` at every wait; and `moves` | E1, E2, E3, E6, E7 | owes-lift, moves-lift, cl-fed-duties, echo-held-records |
| `resets_answered` | `received_ok`: `reset_seen` of the datagrams of `resets_left::reset_corner` (the first bytes name another connection there) of which the token is another connection's that could not be told behind the named one (`own_reset::told_left`: the named connection drained by the token with no packet, or refused with KEY_UPDATE_ERROR; row reset-told-left) | E4 | cl-recv, cl-reset-corners, reset-told-left |

What is no premise, because it follows: `lives_asleep`, from `lives_asleep_rest` (`uses_rest::lemma_lives_asleep`); `asleep_ok` at a wait, from `lives_asleep` at the clock read that ended it (`assembly::lemma_slept`: nothing was queued and no timer was due,
and the wait ended no later than the connection's own timer); `born_turns`, for the server takes one datagram a turn (`once::lemma_born_apart`); `moves`, from `lives_asleep` (`moves::theorem_moves`; that an owed response goes out is proved, docs/areas/cl-replies.md); the rest of `received_ok`, from `answered_ok` and `begun_ok`; `all_opened`, every packet of a datagram that opens (`assembly::lemma_packets_all`), and `errors_seen`, every one in error (`assembly::lemma_errors_all`).

**None is known to be false of a run of our server.** `lives_asleep_rest` was, of the wait of a connection that kept a PATH_RESPONSE or a lost HANDSHAKE_DONE back
while all 1024 places of its table of packets sent were in use: the server closes there now (echo-held-records, closed).
A wait with four short pieces unacknowledged, with a full table of packets sent (`N_DATA`, 992, for what is no probe), it allows since MM-101 and
MM-102. One past three PTOs without their backoff it refused rightly: there the server was at fault, and is mended (row mm-idle-endless).
The lawful waits of a full send queue or ten busy streams, of a stream error found after the response was written and after a draw that repeated an ID, and the silence of a
connection that has lapsed, it accepts since cl-debt (`held_up`, `replied_first`, `id_draw_repeated`, `lapsed`). All but the first are faults of the statement (`master::debt`, `able`, `due_at`), to be corrected there with their RFC sentences.

Mended in the statement too: three lawful ends that the acts do not show (`shuts`, `stays_to_close`, `shut_unsaid`; docs/rca/2026-12-26-ends-the-acts-do-not-show.md).

Mended in the statement: the room for a held-back close is read at the first clock read at or past the end of the closing period, not at the last read before the state goes; what comes after the period obliges nothing (RFC 9000 §10.2; `shut_unsaid`, docs/rca/2026-12-31-room-read-after-the-period.md).

Mended in the statement: a close that the server may make for a frame it refuses is counted from the PTO as some first frames of that packet left it, since it processes nothing behind the frame (`ended_for`, `brought_close`; docs/rca/2026-12-31-period-from-an-ack-never-taken.md).
Mended in the statement: an ID of the client's that went only further along a chain of addresses no longer counts as left for an address; RFC 9000 §9.5 lets it be kept only for one whose packets have the same Destination Connection ID (`set_aside`, `counts_for`, docs/rca/2026-12-31-an-id-asked-for-over-a-chain.md). Nor does one that went on to another address since: what counts is where it went last (docs/rca/2026-12-31-an-id-that-moved-on.md). What may be sent is unchanged. The same word went into `no_path` (E5): a connection may be dropped when no ID that may go to a validated address counts for it (`critic::clauses::lemma_gone_unjoined_rejects`, `lemma_gone_behind_id_rejects`). It loosens the statement.

Mended in the statement: where the connection is once a challenge had no answer. `current_path` leaves an address, and `last_valid` passes over one, only if it is `path_failed` (docs/rca/2026-12-26-come-back-and-given-up.md). The last address validated is the one where the client was last heard, once validated, or last answered a challenge (docs/rca/2026-12-28-reverts-to-the-path-left.md).

No longer among them: the idle timeout of a client that vanishes with a packet of ours unacknowledged, which never came. The server was at fault, and for a day the statement was too, when `idle_at` had the PTO's backoff. Now three PTOs are three of RFC 9002 §6.2.1's periods without the backoff of the probes, in the server and in both bounds of the statement (row mm-idle-endless, docs/rca/2026-12-26-idle-timeout-that-never-comes.md).

Two faults of the server that kept `acts_left` from being provable of a client with several addresses are mended: it took the answer to its newest challenge alone (row mm-earlier-answer), and to a silent client its validation of a path never failed (row mm-validation-endless).

`asides_few`, the other condition in `mastered`, is not left to prove: it is that `stop` and `part` were called as `shell::run` calls them, and `run` proves it of a server fresh from `boot`.
That `unproved` can be met as a whole is proved of a server just booted alone (`assembly::lemma_unproved_boot`). Its three premises on the history and the lives hold also of a served GET, and of every history
that `accounts` takes (`critic::premises`); of `lives_asleep_rest` nothing is known past boot (row audit-schedule-met).

## Ensured today

By `boot` and by every turn, with no premise: all of `master` but `accounts`: `params_ok`, `df_asked`, `key_drawn`, `mem_bounded`, `cost_ok`, `peak_ok`; `accounts_proved` and `recovery_proved` (`story::accounted_by`; docs/areas/cl-lift.md); and
`accounted` (shell/outs.rs), which is what is proved of `accounts` so far: `one_clock`, and lives that every clock read ticks until they
are over and that own every datagram sent but the Version Negotiation packets, the Retries and the Stateless Resets, each datagram one life's. Their
`Sent` acts are, packet by packet, what a connection of a run of the server (`server_ok_run`) logged in the step that sent the
datagram (`acts_logged`); `out` is what HTTP/3 gave each connection's
streams, of which every STREAM frame sent is a piece (shell/wrote.rs: `said_all`, `out_formed`); and their connection IDs and
path challenges were drawn (T2), their reset tokens made of those IDs by the static key. Each life has a history of loss recovery that RFC
9002 allows, whose sends are the life's packets in flight, in order (`acts_rec`), and an open connection's own history is such a one of its
life's (`conn_told`). Every connection of every view of the run has the life
that its first datagram began, which has, in order, one act for each packet the connection's log has as taken or refused and each call of TLS
(`conns_told`), at the index of its datagram, or of its draw, in the history. Each packet is checked against the history's bytes (`acts_heard`,
shell/heard.rs): B1's row says which clauses of `opened_ok` that leaves out. Of a call of TLS it is checked only that its draw is in the history.

The lives are the run's by equality: `lives_are` (shell/exact.rs) says that they are the value of one spec fn of the run's views and units, so an account with an act, a
life or an entry of `out`, `ids` or `chals` left out, doubled, moved or invented is refused (`critic/exact.rs`). `accounted` says so of some run that explains the history, `accounted_by` of the server's own, which ends at its state.

What this does not say:

- A packet that opens and that the connection dropped, so did not log, is in no act, and `accounted` does not say that it was dropped, or why; `accounted_by` does (`all_heard_out`, `all_first_heard`, `all_second_heard`), with
  excuses that are wider than `received_ok`'s (E4). quic says
  which are taken: those its gate passes, up to one that ends the connection (`conn_took_logged`, docs/areas/cl-processed.md); and of a packet number that the gate refuses, why
  (`RecvPns::grew_by`: received, below the minimum, or the record full with its lowest run not acknowledged). That record is not yet tied to the acts.
- That the reset tokens of two connection IDs differ (RFC 9000 §10.3.2, "The same stateless reset token MUST NOT be used for multiple connection IDs"). Each is the token
  the static key gives its ID, and no connection gives an ID twice (`tokens_ok`). The section's own scheme is a pseudorandom function truncated to 16 bytes: that it gives no
  two IDs one token is no fact of the function, and to assume it of HMAC would add a premise to the theorem.
- A key update that came too early closes the connection and has no act.
- The acknowledgments and losses in a life's recovery history are not matched with the packets the life received. The history is the connection's
  own as of its last open state, or its last datagram that was no close (`recovered`, shell/recovered.rs), so none is made up beside the run; but that each acknowledgment in it is of a packet with an `Opened` act needs
  quic to say that a packet it dropped acknowledges nothing (`mm-rec-acts`; its `Ack` events do not name the marks of `conn_took_logged` yet). Two paths of a connection may have one address.
- `Act::Path` is in a run's lives where the connection does not follow its client, and the path table's reason is proved (`roads::roads_told`); that the reason is the RFC's by the acts (`path_ok`) is not (`mm-path-act`).
- The lives name some things by a choice among equals: which of two equal places of a draw, and the states inside the transmit unit that ended with the connection not open (`cl-exact`).

## Reading it

`master.rs` holds the witness, the account and the statement. Each clause is a file of `crates/shell/src/master/`:

| File | Clause |
|---|---|
| `http.rs` | A |
| `opened.rs`, `sent.rs`, `recovery.rs`, `limits.rs` | B: packets received, datagrams sent, RFC 9002, amplification and flow control |
| `handshake.rs` | C |
| `errors.rs` | D |
| `progress.rs` | E |
| `acts.rs` | the folds over the acts that all of them use |

| Fn | Says |
|---|---|
| `Life`, `Act` | the witness: packets opened, bytes given to TLS and HTTP/3, packets acknowledged or lost, datagrams sent |
| `frames_in`, `frames_out`, `pkts` | the frames received, the frames sent, the packets sent: folds over the acts |
| `tls`, `keys_of` | RFC 8446's server run over the CRYPTO bytes; the keys that follow from its secrets |
| `flight_bytes`, `cc`, `rtt` | RFC 9002's state, folded from the acts |
| `act_ok` | what one act may be, given those before it |
| `life_ok`, `accounts` | every act is allowed; nothing in the history is left out or counted twice |
| `recovery_proved` | the conjuncts of `accounts` on loss recovery's acts that the server ensures of its whole lives |
| `mem_bounded`, `held_for` | the bytes held, and whose they are: no more connections than lives not over |
| `accounts_proved` | the conjuncts of `accounts` that the server ensures of its own lives (`story::accounted_by`); which are left: docs/areas/cl-lift.md |

## Clauses

Status: **proved** (ensured by `turn`), **partial** (the parts are proved below the shell; the sentence over the history is
not), **missing**.

| Clause | Spec fn | Rests on (RFC fns) | Needs, from which layer | Area | Status |
|---|---|---|---|---|---|
| A1 the requests are those the received bytes encode | `owed_reply`, `read_ok` | `rfc_request_stream`, `rfc_scheme`, `rfc_authority` | proved over the run: `reads_ok` (shell/reads.rs): of each stream of an open connection HTTP/3 has read the first bytes, in order, that the STREAM frames of the packets it processed carry, an end only a FIN's, and never fewer later; `slots_answered` ties what it heard to its request (`h3s_ans.rs`). Of the lives: a `Read` act for every step of HTTP/3's reading, each as `read_ok` allows (`reads_heard`, in `accounts_proved`), and `h3_seen` of the acts is HTTP/3's state (shell/h3_run.rs, `lemma_seen_run`). All that came is read when the server waits (E2). Left: what was read in the very step that closed has no act: docs/areas/cl-fed.md | cl-live, cl-fed | proved (`accounted_by`), but for the closing step |
| A2 the response is the one RFC 9110 and the configuration give | `reply_to` | `response_wire` | the statement uses the run's own `reply_to`, so nothing is left but A3 | httpgapsh | proved over the run (`answers_ok`) |
| A3 a stream's bytes are a piece of that response, and nothing else is sent | `answered`, `frame_ok` (Stream) | `response_wire`, `ctrl_preamble` | `answers_ok`: `v_emitted` is the whole response. `wire_ok` (shell/said.rs), over the run: each STREAM frame of each datagram sent is a piece of `v_emitted` at its offset, with bytes or a request stream's end, and on no stream but the requests' and 3. `goaways_ok` (shell/goaway.rs), over the run: stream 3 holds SETTINGS alone until the server is asked to stop, and each GOAWAY names a request past those answered and those read before that. `said_all` and `out_formed` (shell/wrote.rs) say the first two of the lives: `l.out` is `v_emitted`, the datagrams are the acts', and stream 3 is SETTINGS, then GOAWAYs. `replies_owed` (shell/owed.rs, in `accounts_proved`): each `Reply` act is of a request with nothing written before, whose `l.out[id]` is the response owed to the bytes the acts read, and each STREAM frame of each act sent is a piece of a response said before it or of stream 3, a FIN at its end and only where something was said. Left: a response written in the very step that closed has no `Reply` act | cl-live, cl-fed | proved (`accounted_by`), but for the closing step |
| B1 received packets are the client's, once each | `opened_ok` | `rfc_unprotect` | quictls, in the glue's invariant (`link_ok`): each connection keeps a log of the packets taken and of TLS's calls, and `acts_ok` (quictls/api_spec/qs_acts.rs) says of each packet taken what `opened_ok` asks: it is what `unprotected_at` gives at its offset of a datagram, under this connection's key of its kind and generation, before those keys were discarded, once, and a 1-RTT one only after the handshake. Over the run the log only grows (`keys_ok`, shell/phases.rs). Proved over the run, of each life (`acts_heard`, shell/heard.rs, in `accounted`): an Opened act for every packet taken and a Refused one for every packet that closed the connection, at the index of its datagram in the history, each as `opened_ok` or `refused_ok` asks of the history's bytes, less `taken_rest`, and in the turn that received it or `held_back` (`all_came`, shell/came.rs), by the clock reads of the history in their order; and that none the connection logged is left out (`conns_told`, shell/outs.rs), but a key update that came too early. Left: that the life has no packet its connection did not log (such an act must still be a packet of the client's that opens); `taken_rest` (that the packet went to an ID of this connection, an Initial's datagram size and Source Connection ID, and the order of the generations, RFC 9001 §6.4) and `ending` (before a `Refused` act, part of it is proved: `refused_live`, shell/refused_live.rs); that a packet that opens is taken, or dropped for a reason, of the acts (E4). Of the packets of a datagram that open, up to one that ends the connection, it takes exactly those its gate passes (`conn_took_logged`, quic rfc_conn.rs), and the first act of a life is the packet its connection was accepted for, an Initial that names `l.odcid` (`begins`, shell/came.rs): docs/areas/cl-processed.md, cl-received.md | halfrtt | partial |
| B2 sent packets are well-formed and protected with the handshake's keys | `sent_allowed`, `wire`, `packet_allowed` | `protect_ok`, `rfc_protect_g` | quictls: `qs_tx_kp`: a datagram is `rfc_protect_datagram_kp` of the connection's last out-log entry, under the keys held; `lemma_wf` ensures that the Handshake and first 1-RTT keys held are those of the secrets of TLS's record (`v_keys_tls`) and those after an update are derived from them (`v_keys_ordered`). Left: that the Initial keys are `rfc_initial_keys` of the first ID is proved (`link_ok`) but not ensured. Over the lives (cl-tlsens2): every act names the generation of each packet, and every datagram is `wire` of its act, `keys_of` giving each key (`dgrams_sealed`, in `accounts_proved`; cl-owes2 for the closes that left a packet out). `!discarded` is B5's | halfrtt, cl-lift, cl-tlsens2 | partial |
| B3 no packet number twice | `packet_allowed`, `numbers_rise` | | quic: `pn_inv` after each transmit; shell: numbers.rs, of every life (`numbers_rise`, in `accounts_proved`), over or not. It is what `packet_allowed` asks of each packet's number (`critic/numbers.rs`) | cl-lift | proved (`accounted_by`) |
| B4 key generations | `gen_ok`, `gens_led`, `taken_ok` | `rfc_next_secret`, `kp_bit` | quictls, ensured by `lemma_wf` (`v_keys_ordered`): the keys of update `n` are those of the `n`th secret after TLS's (`pair_gen`), a higher packet number never goes with older keys, sent or received, and the packets sealed are the out-log's. Over the run the generation never falls and the 1-RTT keys are installed once (`keys_ok`). Over the lives (`gens_led`, in `dgrams_sealed`, shell/gens.rs): the generation of each 1-RTT packet sent is the last one used, sent or opened, or the next; and the next only when the client began it, in a packet of a datagram received, or when the handshake is complete and a packet sent in the last one is acknowledged, by an ACK frame of a packet received (`gen_acked`). Every datagram holds a packet, and a 1-RTT packet only as its last (`shape_ok`). It is asked of closes too. That is all of `gen_ok`. So of the lives with loss recovery's acts too (`lemma_blind_proved`) | halfrtt, cl-tlsens3, cl-ensures4, cl-stmt | proved |
| B5 keys discarded when RFC 9001 §4.9 says | `discarded` | | quictls, ensured by `lemma_wf` (`v_keys_dropped`) at every view: no Initial key once a Handshake packet was processed, no Initial or Handshake key once the handshake is complete; over the run (`keys_ok`) 1-RTT keys once dropped do not come back. That no packet was taken under a discarded key is `may_take` in `acts_ok` (B1). Of the acts it is in `acts_heard` (B1): no packet was opened under a key that `discarded` says was gone when its datagram was taken up. The same of the packets sent, over the lives, in every datagram (`!discarded`, in `dgrams_sealed`): no Handshake packet once the handshake is complete, open or closed; no Initial packet once a Handshake packet was opened, a close neither. So of the lives with loss recovery's acts too (`lemma_blind_proved`) | halfrtt, cl-tlsens3, cl-stmt | proved |
| B6 amplification | `sent_allowed`, `bytes_from`, `bytes_to`, `validated` | | quic: over any connection's whole life each path sent at most three times what it received until its address was validated (`path_life` in `theorem_conn_life`, from `conn_inv` and the path table's `wf`), and each poll and datagram adds to a path's history what it did there (path_heard.rs). Left: the same events read off the shell's lives | ptoloss | partial |
| B7 congestion window | `sent_allowed`, `cc`, `flight_bytes`, `probes`, `decided_once` | `cc_on_acked`, `cc_on_lost` | quic: over any connection's whole life the window is RFC 9002's fold of the recovery's events, and nothing but a probe that a PTO owes went out beyond it (`recovery_life` in `theorem_conn_life`); shell: every life has one such history, and its sends are the life's packets in flight, in order (`acts_rec`, recs.rs, in `lives_told`); an open connection's own is its life's (`conn_told`). The server's whole lives (`woven::whole`, in `accounted_by`) have an `Acked`, `Lost`, `Counted`, `Persist` or `Pto` act for each of those steps while the connection is open, and of these it is proved that each packet was sent before it is acknowledged or lost, becomes one of them once, counts for the window once at most, after that, and is acknowledged only if an ACK frame received before names it (`decided_once`, in `recovery_proved`; `critic/decided.rs`). Left: the rest of `act_ok` of these acts, which needs `flight_bytes`, `cc` and `rtt` of the acts to be the recovery's state (docs/areas/cl-recov2.md) | ptoloss, cl-recov2 | partial |
| B8 loss, RTT, PTO, persistent congestion | `lost_ok`, `rtt`, `pto_at`, `persistent_loss`, `decided_once` | `rtt_update`, `rtt_base`, `loss_delay_spec` | as B7: the RTT estimate and the PTO backoff are the RFC's folds, a packet is lost only by one of the two thresholds, or given up unproved lost when a PTO owes a probe and the record table has no room for it (`LdAct::Evicted`, `dq-evict-as-lost`), each fate is detected once and counted once, in order, and what a datagram did is what its ACK frames say (`all_heard`). Left: as B7 | ptoloss, cl-recov2 | partial |
| B9 the client's limits | `may_send`, `may_send_all` | `rfc_transport_params` | quic: over any connection's whole life every datagram was within the credit of the frames received before it, by stream, by connection and by stream count (`credit_ok`, api_spec/credit.rs). shell: the same of every life, by the acts' own frames and ClientHello (`credit_kept`, credit.rs, in `accounts_proved`). The frames that name a limit (DATA_BLOCKED and the like) are B10's | cl-recov | proved |
| B10 the other frames: ACK, IDs, paths, credit | `frame_ok` | | quic: one invariant over `out_log` per frame kind. Proved over the run: each RESET_STREAM and STOP_SENDING had a reason (`resets_reasoned`, shell/reads.rs), in a wider form than the clause: any request stream on which HTTP/3 can send no more counts as a reason, and nothing says a stream rejected held no response (row h3holes-rejected-unwritten); a reset has no H3_NO_ERROR, and H3_REQUEST_REJECTED only when turned away or the client's limit is tight. quic, over any connection's whole life: a PATH_CHALLENGE has the data drawn for it and goes once, and a path is validated only by the handshake or the echo of the challenge last sent there (`path_life`); each poll's ACK names only packets processed, with the time since the largest came, and its RETIRE_CONNECTION_ID an ID the client gave or told us to retire (`conn_acks_told`, api_spec/acks.rs). Of every life, in `accounts_proved`: an ACK names only packets opened before, with no ECN counts and no delay below 1-RTT, and a RETIRE_CONNECTION_ID an ID given or told to retire (`causes_kept`, causes.rs); NEW_CONNECTION_ID frames repeat an ID under its number or take the next number (`ids_numbered`, id_nums.rs). Left of the lives: a 1-RTT ACK's delay, that one connection ID has one number and is not number 0's, the client's `active_connection_id_limit`, and the other frames | cl-recov | partial |
| B11 a datagram without a connection is a Version Negotiation, a Retry or a Stateless Reset | `sent_for`, `retry_ok`, `token_in`, `stateless_reset` | `rfc_version_negotiation`, `rfc_retry_packet`, `retry_token`, `rfc_reset_answer` | shell: `datagrams_ok`, `sent_on` in taken.rs; the step owes the reset too, when a datagram names no connection (`unmatched_ok`) ; shell lifted.rs: `sent_for`, of every datagram sent, over the server's own lives (in `accounts_proved`). Left, one part of `retry_ok` (`retry_first`): that the Initial's ID is no live connection's first. Needs of quic: while the Initial keys are live the first ID is routed (`route_fold`), and they are live until a Handshake packet is processed | cl-lift | proved (`accounted_by`), but for `retry_first` |
| C1 TLS gets exactly the CRYPTO bytes, in order | `tls_ok` | `rfc_received` | quictls, ensured by `lemma_wf` (`v_tls_fed`): what TLS was given at each level is what arrived of that level's CRYPTO stream, from its first byte on; `v_tls_going`: while open, nothing arrived past the end of a level TLS has left. That each call was given the next bytes as the packets taken carried them is `next_ok` in `acts_ok` (B1). The lives have a Tls act for each call, with its bytes and the index of the draw it used (`conns_told`, B1). Each is `tls_ok` and not `level_over`, at 1-RTT too, whose bytes TLS refuses (`crypto_given`, shell/spoken.rs and fed.rs, in `accounts_proved`). That the bytes that came are given when the server waits is E2's (`Duty::Tls`), proved there for an open connection | halfrtt, cl-fed | proved (`accounted_by`); its duty is E2's |
| C2 the handshake is RFC 8446's | `tls` | `spec_on_crypto` | tls and quictls, ensured by `lemma_wf`: `rfc8446_server(cfg, tp, wire)` holds of all that TLS received, sent and derived; TLS moves only by reading CRYPTO bytes (`tls_fed_by`, in `accepted_ok`, `receive_step`, `pump_step`); `tls_step` stops only for a feed's refusal, with its code, or for late Initial data, no longer for an internal error at any time. `tls` over a life's Tls acts is `tls_fold` over its connection's log (`lemma_tls_raw`, shell/heard_fold.rs), and the keys its packets were opened with are that run's. `accepted_ok`, `receive_step` and `pump_step` ensure that the connection's TLS is that fold of its log (`ran_ok`), so at every view its state, its answers and whether it failed are `tls` of its life's acts so far (`ran::tls_at`, in `conns_told`): docs/areas/cl-tlsens.md. Left: nothing of the run; `life_ok`'s clauses that read `tls` are rows B2, C3, D1, D2 | halfrtt | partial |
| C3 CRYPTO frames are TLS's messages, at their level | `frame_ok` (Crypto), `tls_messages` | | quictls, ensured by `lemma_wf` (`v_tls_sent`): every CRYPTO frame of every datagram the connection sent carries the bytes of TLS's record at its own level and offset. That record is what TLS answered with (`record_ok`, in `ran_ok`), so every CRYPTO frame of every act sent is a piece of `tls_messages` of the calls before it, at its level (`crypto_said`, shell/spoken.rs, in `accounts_proved`). That all of them are written to those streams is proved at every wait (`queued_told`, E2); that they are sent is `Duty::Crypto` (row `owes-lift`) | ptoloss, cl-fed | proved (`accounted_by`) |
| C4 our transport parameters | `tp_ok` | `rfc_transport_params` | quictls, ensured by `lemma_wf` (`tp_told`): the parameters TLS sends read back (`rfc_transport_params`) as the connection's own, and the client's, those the connection goes by, are those of its ClientHello. `l.tp` of every life is those bytes (`conns_told`, B1). They name the ID of the history's datagram that began the life, and after a Retry its token's (`ids_told`, shell/tp_ids.rs, in `accounted`). The other parameters are the configuration's and the source ID the first one we gave (`conn_accept_tp`; `params_told`, shell/sourced.rs, in `accounts_proved`), for a configuration that sets no ID or token of its own (`params_plain`), as the server's own does | halfrtt, cl-fed | proved (`accounted_by`) |
| D1 closed only for a reason an RFC gives, with its code | `close_ok`, `closes_known`, `broken`, `may_close` | `rfc_h3_close`, `spec_on_crypto` | quic, quictls: ensured over the run by `closes_ok` (shell closes.rs, in `server_ok`): each unit that left a connection Closing recorded a code for a reason of a closed list (`closes_said`). Over the lives (`closes_known`, in `accounts_proved`, shell/reasons.rs): each CONNECTION_CLOSE of the QUIC layer carries a code that `broken` or `may_close` gives for the packets opened and the datagrams sent before it, and names no frame type; an HTTP/3 close goes only in 1-RTT packets; every close after the first is that close (`close_last`). An HTTP/3 close, also behind an APPLICATION_ERROR below 1-RTT, has the code of an error in what the `Read` acts say it had read, or the server was asked to stop and had written its GOAWAY (`app_known`, shell/closed_h3.rs): nothing of it is open. `closes_known` leaves nothing of `close_ok` open: `close_ok` holds of every CONNECTION_CLOSE sent (`close_said.rs`), and one goes again only for a datagram that came since the last (`closes_kept`). A violation is not passed over for a milder code (`closes_timely`, shell/timely.rs): the close has the code of a violation, or came with the datagram that brought it | closes, cl-tlsens3 | partial |
| D2 a violation that must close does | `ending`, `sent_allowed` | the same | in `closes_ok`, over the run: a packet that is refused (S1), a frame that breaks a rule over the connection's logs (`frame_must`, S2), an HTTP/3 or QPACK error (S3) and what TLS refuses (S4) close with the RFC's code, unless an earlier step ended the connection first. A connection that is not Open takes no packet, and none is taken after a CONNECTION_CLOSE (`conn_ends_last`). `frame_must` leaves out a frame for a stream of ours not opened yet. The coalesced packets of a datagram are each taken by the gate the ones before left (`gate_follows`); a packet its space's record counts as a duplicate is dropped, for a reason the logs give (`refused_for`, E4). Over the lives (`errors_end`, in `accounts_proved`, shell/ends_on.rs, frame_ends.rs): once the acts have a packet refused, a frame that breaks a rule and must end it (`act_ends`), an error of TLS's (`tls`), CRYPTO bytes left at a level that is over (`left_behind`), transport parameters in error or an error in the bytes read of a unidirectional stream of HTTP/3's or QPACK's (`uni_ends`, shell/quiet_h3.rs), or a critical stream cut short or refused by a frame (`critical_ends`, shell/uncut.rs) (`must_end`), every later datagram has CONNECTION_CLOSE frames alone. From quictls: while a connection is open its record shows no such thing, nor a frame that breaks a MUST (`unbroken`, in `receive_step`, `pump_step` and `accepted_ok`). an error on a request stream while the server needed the request (`req_ends`, shell/heeds.rs) counts too. Left of `ending` over the history: that the close goes out is `Duty::Close` (row owes-lift) | closes, cl-tlsens3 | partial |
| D4 a connection whose keys or packet numbers are used up sends nothing more | `spent`, `sealed`, `sent_allowed` | `conf_limit` | proved of the server's own lives: `room_kept` (each key within its limit, a 1-RTT key by the datagrams that are as long as their packets; 1-RTT packets within the packet numbers). quic: `pns_left`; quictls: `kp`'s count (`qsg/worn.rs`). Not proved: that `spent` and the end of the life say the same | ptoloss | partial |
| D5 a stateless reset ends it, and only one the client's token makes | `reset_ok`, `is_reset_to`, `reset_seen` | | quic: `reset_told` over both logs; quictls: `resets.rs`; shell: `acts_reset` and, that nothing goes out after it, `resets_last` (shell/drained.rs), in `accounts_proved` (docs/areas/cl-recov2.md). Left: `reset_seen` (row `cl-recv`), row `cl-reset-corners` | cl-live | partial |
| D3 after a close only the close | `sent_allowed`, `close_last`, `theirs_last` | | Over the lives, in `accounts_proved`: once a datagram with a CONNECTION_CLOSE went out, every later one is that close again (`close_last`, shell/shut.rs); once a packet with the client's opened, only a close goes out, and that a second time only with the code of a frame that ended the connection, in the packet that brought the client's close and in front of it (`before_theirs`; `theirs_last`, shell/theirs.rs, first_ended.rs; row mm-theirs-inline). From quic: the client's close is in the last packet processed or in none (`conn_lawful`). Over the run: shell closes.rs (`only_close_sent`, `sends_close`), also of the close for the AEAD's limits. And a close is sent again only when a datagram of the connection came since the last (`closes_kept`, shell/heard_again.rs) | closes, cl-quicens2, cl-received | partial |
| E1 nothing sendable is kept while the server sleeps | `asleep_ok`, `may_go`, `Duty::Stream` to `Duty::Echo` | | shell: proved over the run, at every view between turns, so at every sleep: each connection is as a transmit poll at the server's clock left it that returned no datagram (`flushed`, shell/flushed.rs). quic's half, joined to it by `settled::settled` (`owes_none`, in `run_host`'s `turns_fair`): such a connection has no probe, stream frame, HANDSHAKE_DONE, connection ID, retirement, CRYPTO byte, challenge or answer waiting that fits. A close owed is sent as soon as the amplification limit lets it (`v_close_out`), and a connection ID frame leaves its queue only into a packet (`rets_tied`, `new_ids_owed`). Over the lives (`rests`, in `recovery_proved`; `lifted` is the list): no wait of a client that stayed at one address, with its connection open as its acts until then tell (they give no reason why it should be over) or what became of it (it went on, or it timed out later: `open_then`), owes stream bytes or ends sent and lost, new bytes, HANDSHAKE_DONE (but with a full table of packets sent), a retirement, a challenge, or past the handshake CRYPTO data. Left: row `owes-lift` | cl-live, ptoloss, cl-owes, cl-owes3 | partial: `ls`, for the duties in `lifted` |
| E2 every request that is here is answered | `Duty::Reply`, `Act::Reply` | `rfc_request_stream` | shell: `fair::sleep_ok` (`requests::at_rest`), of every turn since boot (`Server::sched`): it waits only when it began with nothing to do and no request owed an answer; that waiting output is really blocked is E1. Of the lives (`lives_rest`, shell/waited_lives.rs, in `accounted_by`): at every wait, a connection that is open owes no `Tls` or `Fin` duty, no `Read` duty but on a stream whose end was read, and each request it read is answered, or its stream was cut off (by the client, or by HTTP/3 for a reason of `reset_why`), or earlier output waits. In the clause's own words (`rests`, of a client that stayed at one address): no `Reply` is owed when a full datagram may go and no ten streams are busy. Left: docs/areas/cl-r8.md (row `cl-fed-duties`) | httpgapsh, cl-r8 | partial: proved of the lives, but for connections not open and for `Reply`'s exceptions in the clause's own words |
| E3 it wakes in time | `Duty::Wake`, `due_at`, `Ev::Clock`'s `slept` | | shell: `slept_ok`, `fair::sleep_ok`, `timers_armed`; quic: of the deadlines `next_timeout` answers for, loss recovery's is the RFC's one loss detection timer (`ld_timer`: a set loss time before any PTO). `settled::wakes`: every wait ends by every deadline of every connection, each by itself: idle, handshake, acknowledgement, loss detection, closing, path validation, previous keys. Over the lives: no such wait goes past a loss time, the time an acknowledgement of a 1-RTT packet is due, the 1-RTT probe timeout, or the idle timeout as late as the RFC lets it be taken (`timer_at`); nor past the probe timeout or the acknowledgement of a Handshake packet once the client's first came; and, of a client that stayed at one address, none that the open connection outlived goes past its idle timeout or its handshake's deadline, read off the acts (`woken_by`). Left: the Initial space (row `owes-lift`) | cl-live, ptoloss, cl-owes, cl-r7, cl-owes3 | partial: `ls`, for the times in `timer_at` and the idle and handshake deadlines, of lives with one address |
| E4 every datagram is taken up | `received_ok`, `all_opened` | `rfc_unprotect` | shell: `datagrams_ok`, `took` in taken.rs; quic: `allowed_accept_err`, and which opened packets are taken: `conn_took_logged`, the gate's (docs/areas/cl-processed.md). Every packet that opened and was dropped has its reason, by the connection's logs (`drops_known`, in `datagrams_ok`; `dropped_for` in quic). None that opens is left out, and each one in error closes or has its reason (`assembly::lemma_errors_all`). Over the lives: `answered_ok` (Version Negotiation, Stateless Reset) and `begun_ok` (a client's first Initial), but for a datagram that ends in the reset token of a connection that was over (`ends_in_given`; `was_over` has why it ended, two of the reasons wide: row `e4-end-wide`). Each packet of every datagram that opens is an act of the life it names or began, or the lives say why not (`all_heard_out`, `all_first_heard`, and for the 1-RTT packets of the datagram that completes the handshake `all_second_heard`; docs/areas/cl-received.md). While its handshake lasts a connection is where its client's first datagram came from (`all_early`, shell/early_home.rs). Left: `all_opened` and `errors_seen` in the master's own words (row `e4-gen-tried`), `reset_seen` over the lives (row `cl-recv`) | httpgapsh, cl-live (lift) | partial: `answered_ok` and `begun_ok` proved; the rest over the run, its lift to `ls` open (docs/areas/cl-recv.md) |
| E6 whatever a connection owes is met within a bounded number of turns | `moves`, `rounds`, `stall_turns` | | shell, proved over the run (`waits::no_wait_over`, in `run_host`'s `turns_fair`): in any 204 turns, and one more for each turn whose draw gave no fresh connection IDs or the same one in both pools, a connection waiting in the backlog is served there, no timer of its stays due, and the socket is asked, whatever the others do. It counts turns, not time, and not the steps of a stop (at most one between two turns: `few_asides`); the clock never reads its last value (2^64 - 1 µs: `clock_ok`); the kernel's own queue is outside. Over the lives: `moves::theorem_moves` gives `moves` of every life and duty, from what the server keeps and one premise, in `assembly::unproved`: `lives_asleep` (`asleep_ok` of each life at each clock read, but for what the backlog or a due timer has in hand; and that a connection no longer open owes nothing of what it received, unless it sent or took a CONNECTION_CLOSE or drains with no close of its own, of which that is proved, `shut_owes`, `drain_told`; rows `owes-lift`, `moves-lift`). That an owed response is held up neither by other output nor by a stream cut off is proved (`held_back::lemma_none_ahead`, `not_cut::lemma_not_cut`). That what a connection received is used after a few of its pumps is proved (`soon::lemma_done_soon`) | outsdrop, cl-live, cl-moves (lift), cl-soon, cl-replies | partial: the lift is proved from that premise; it is open |
| E5 a connection that has ended is dropped | `gone_ok`, `end_at`, `idle_at`, `no_path`, `given_up` | | over the run, why it ended: `shell::ended::ends_ok`, via `quictls::api::lemma_end_ground`. The ground is a passed deadline or a failed path (timer), a live space that can number no packet (RFC 9000 §12.3, §17.1) or, for Initial and Handshake, its key's AEAD limit reached (RFC 9001 §6.6), or nowhere to send. And that its slot goes: `dropped::ended_dropped`, ensured by `turn`: within `drop_turns` turns that did their work, if none of the turns between drew too few fresh connection IDs. That is a count of turns, not time. Over the lives (cl-acts-lives): `gone_ok` of one address whose drop has no ground but its time (`gone_idle::gone_timed`) | httpgapsh, outsdrop, cl-live (lift), cl-r7 | partial: over the lives, every drop has a ground the history shows (`gone_known` in `accounts_proved`), and with one address a drop for idleness waited three PTOs with their backoff at least (`gone_waited` in `recovery_proved`), and one that ended by itself, for a packet it refused, or for the last packet it took, that packet its datagram's first, was kept for three PTOs (`gone_kept`, `gone_took`, there too). Left: how long one is kept that ended for a later packet of a datagram or with TLS called, several addresses: row `e5-deadlines` |
| E7 the frames the RFCs oblige us to send go out: a probe, a reset, a stop, a retirement, a connection ID, a challenge, its answer, credit | `owes_probe`, `owes_reset`, `owes_stop`, `owes_retire`, `owes_id`, `owes_challenge`, `owes_left`, `owes_echo`, `owes_data`, `owes_stream_data`, `owes_streams` | `rfc_request_stream` | quic: as E1, per kind. The challenge to the path the client left (RFC 9000 §9.3.3) is met by the code and proved per step: every datagram that moves an open connection leaves it owed (`conn_moved_asked`), and a poll that returns no datagram leaves none that may go (`paths_out`). Every kind of this row is in `settled::owes_none` (table in docs/areas/cl-owes.md), over the run. Over the lives (as E1): no wait owes a 1-RTT probe, a RESET_STREAM (sent and lost, asked by the client, or with a `cut_ground`), a STOP_SENDING, a retirement, a challenge, or credit for the connection, a stream or more request streams (the last when no ten streams are busy), or the answer to a challenge (over a full table of packets sent the server closes instead). Left: `NewId` (row `owes-lift`), the waits after a client first moved, but for Tls, Read, Fin, Control and `past_handshake` (`rests_anywhere`, `mm-left-path`) | cl-live, ptoloss (probe, challenge), cl-owes, cl-owes3 | partial: `ls`, for the duties in `lifted` |
| T1 one clock | `one_clock` | | | cl-live | proved (`Server::boot` and `turn` ensure it) |
| T2 one use of each random draw | `key_drawn`, `was_drawn`, `fresh_ok`, `rand_apart`, `ids_apart` | | shell: `unit_turn` (every unit draws on its own turn's `Rand`) is proved over the run; `drawn.rs`: every connection ID in what the lives sent was drawn before it (`ids_fresh`, `accounted`; `packet_drawn`, `draws_spec` in quic). A turn's one draw has two pools, the due timer's and the work's, and no two units take the same part (`draws_once`). `challenged.rs`, `issued.rs`: every path challenge and every connection ID a NEW_CONNECTION_ID frame carries has a draw of its own, across all lives (`chals`, `ids`). Its reset token is no draw: it is the MAC of the ID under the static key (`tokens_ok`; over the views, `tokens_sent`). The first draw gives both keys, 32 bytes for the Retry tokens and 16 for the reset tokens, from parts that do not overlap (`key_drawn`), ensured by `boot` and `turn`; that no other use takes those bytes is not. Over the lives, the token of each connection ID issued is the key's (`lemma_keyed`, outs.rs). `rand_apart` holds of every two of the server's own lives, the draws given to TLS too (`draws_apart` in `accounts_proved`; fed_once.rs). Left: `ids_apart`, which needs of quic what B11 does | cl-live, cl-lift | partial |
| F memory | `mem_bounded` | | shell: `mem_len` as the sum over the slots | membound | proved (`Server::boot` and `turn` ensure it); membound lowers the numbers; how many slots clients that have proved nothing hold is `shell::share::share_ok`, in `server_ok_run`; what a turn allocates and frees is F peak |
| F peak | `peak_ok`, `r.boot <= BOOT_MEM()` | | shell: `peak.rs`, each turn's `Budget::asked`, kept for all turns in `Res.asked` | cl-m7, cl-peak | proved for every turn (`Server::boot`, `turn`, `part` and `stop` ensure it), with no hypothesis: the sizes of the types allocated (`sized()`) are read with `size_of` before boot (`sizes_ok`, `host::serve_keyed`), and rustc refuses a build where they are larger. Start-up: `Res.boot`, the most bytes held at any moment before the first turn, is at most `BOOT_MEM` (`Server::boot`, by a meter of the bytes held, `byteq::live`). It speaks of the bytes the code reports: which fns ask the allocator is decided on the MIR by proved code (`ctmir::asks`); that each has its report, of the right size, is not proved (rows mem-ask-sites, mem-crypto-sizes, mem-crypto-table) |
| G time | `cost_ok` | | shell: each turn's `last_used`, kept for all turns, at `n_max` | costcid, costtls | proved (`Server::boot` and `turn` ensure it); the constants are too large to say much (MC-7) |
| H witness, and one bad history per clause | | | master.rs | cl-live | missing |

## Choices

- **The witness is a list of acts, not the server's state.** A view of the implementation in the statement would have to be
  read and trusted. An act can be checked against the bytes. The simulation from `SpecServer` to `Life` is the proof's
  business.
- **RFC 9002's state is a fold over what was sent and acknowledged.** When a packet is declared lost and whether the window
  grew are choices the RFC leaves, so they are acts, and each is checked.
- **Progress is stated at the wait, and by a count of turns.** `Ev::Clock` records how long the turn was ready to sleep
  (`slept`). "The server never sleeps while it owes something it may send, nor past a time at which it must act" needs no
  assumption about the network. A server that spins and does nothing would pass that, so `moves` adds: a connection with
  something to do does something within `stall_turns()` turns, whatever the others do.
- **What a connection owes is a list of definite things** (`Duty`): byte `n` read, request `id` answered, byte `o` sent, time `t`
  met. `debt` says when a thing is still to do, `able` when only the server keeps it from being done, and `owes` is both. A
  server that waits owes none (`asleep_ok`); for a busy one, while a debt stands, the turns in which it was owed are at most
  `stall_turns() * rounds(cfg, d)` (`moves`). Turns in which the client's credit or the window held it back do not count, and do not
  start the count again either.
- **What comes back is a new duty.** The second probe, the next MAX_DATA, the answer to the same challenge data asked again: each has
  its number or its limit in the duty, so doing one ends it.
- **Which stream's bytes go first is ours to choose** (RFC 9000 §2.3). For STREAM and CRYPTO bytes `moves` counts only stretches in
  which the connection sends nothing.
- **A request may wait while bytes of another response wait to be sent** (`clogged`). No RFC sets a time for a response, and
  memory is bounded (F): a client that opens a hundred requests and reads nothing could else have the server hold a hundred
  responses. The price is that one stream the client does not read holds up the requests after it; the server holds one
  response at a time today, and holding as many as fit would shorten that wait.
- **A server that drops everything fails.** Every packet that opens must be opened (E4). The exceptions are written out: no
  room for a connection; a datagram to another address of the server's than the connection began at, which RFC 9000 §9.6 has no way to take, and a
  seventeenth address while sixteen are kept (`takes_from`, `at_home`, `MAX_PATHS`), and a handshake packet from elsewhere
  than the handshake's address (`passed_over`); a packet with more challenges than there is room to answer (`MAX_RESPONSES`),
  which is as if lost and never acknowledged; a packet whose number lies below 32 runs of opened ones (`forgotten`), or that comes while
  32 runs are held and the lowest has an ack-eliciting packet no ACK has told yet (`ack_awaited`); a packet that no client which keeps to the RFC
  sends so (`misplaced`); and a random pool with no fresh connection IDs.

## Where the implementation may not meet the statement

Each is a question for its area: change the code, or show that the RFC allows it and say so in the statement.

- Recovery's slot of a forgotten path keeps the bytes in flight of its packets until they are detected, so a new path in it may
  be held back by them when `may_go` says it has room (E2, B7).
- A packet that arrived before its keys may be dropped. The statement asks only for packets whose keys are held on arrival
  (E4).
- For IDs to be retired that pile up a server MAY close (`may_close`, RFC 9000 §5.1.2). Ours does not, and `closes_known` says so: it sends sixteen RETIRE_CONNECTION_IDs at a time and the rest wait.

- The active path loses its connection ID while another validated path has one: `rewrite_active` closes silently, and
  `no_path` allows that only when no validated path is left with an ID that counts for it (E5).
- A path's challenge timer runs from the server's own PTO at the time; `given_up` takes three times the larger of the
  current path's PTO and the new path's (RFC 9000 §8.2.4) (E5).
- `errors_seen` and `asleep_ok` oblige a CONNECTION_CLOSE for every violation; the refusal paths that drop a packet with an
  error code in it must close (D2).
- A path in a full table makes room for a new address only when it is neither validated nor in use, and its connection ID can be
  retired (`conn_next_path`). `takes_from` asks for the first sixteen addresses only, so this meets it. The RFC knows no such number: a client that
  moves more often is lost (row sc-cf-path-evict, docs/rca/2026-12-27-rebound-client-shut-out.md).

## The critic's findings (docs/areas/cl-mastercheck.md, against `server_ok`)

| Finding | In the statement |
|---|---|
| MC-1 a server that never answers | `received_ok` excuses a drop only by the turn's own `Rand` (`unlucky`: either of its two pools held too few fresh connection IDs, or both the same); `asleep_ok` and `moves` oblige it to act |
| MC-2 a free first view | no view appears; Version Negotiation is owed (`received_ok`) |
| MC-3, MC-6 clocks | `clock_ok`: one clock, monotone, and every time in the history is its turn's |
| MC-4 every Initial refused | `opens_conn`: one that opens is accepted unless `MAX_CONNS` or `RETRY_THRESHOLD` is reached |
| MC-5 invented peer addresses | `sent_allowed`: only an address this connection received from; only probes elsewhere than the newest path |
| MC-7 the size of the cost bound | `x_turn`'s fixed term is 9.8e14 (cl-costs, docs/areas/cl-costs.md): a transmit's polls are charged a poll's share |
| MC-8 a new run each turn | the run and the lives are the server's own ghost (`Server::story`), ending at its own state, and each call's are the last one's and more (`goes_on`, with `grows`; shell/story.rs). Of the lives it has what `accounted` has; the finished theorem asks `accounts` of them |
| MC-9 constant randomness | `fresh_ok`, `tls_rand`, `rand_apart` |
| MC-10 any response | `reply` |
| MC-11 memory and cost beside the statement | `mem_bounded` and `cost_ok` are conjuncts of `master` |

Against the statement itself (the same file, MM rows):

| Finding | In the statement |
|---|---|
| MM-1 hanging up on everyone | `may_close` no longer has H3_NO_ERROR; each reason left names the RFC sentence and the fact |
| MM-2 a deaf life | `life_ok`: a life that is over may leave out only the clock reads after its end |
| MM-3 acts that do nothing | `read_ok`: a read takes new bytes or the end; `Persist` counts once per loss |
| MM-4 no probe owed | `owes_probe` |
| MM-5 no SETTINGS | `asleep_ok`: once the handshake is complete stream 3 is in the witness, so its preamble is owed |
| MM-6 a violation met by silence | `errors_seen`; `asleep_ok`: a CONNECTION_CLOSE is owed when the amplification limit lets it go, until the closing or draining period is over (`close_wanted`; then the state may be discarded, RFC 9000 §10.2: critic/close_over.rs has a witness on each side) |
| MM-7 secrets on the wire, draws used twice | `was_drawn` takes the use (`Use`, `spot`): no spot is TLS's; `rand_apart` and `ids_apart` keep them apart |
| MM-8 free fields | a close carries no reason and frame type 0; the ACK delay is `ack_delay_field`; the window grows only if it was used |
| MM-9 frames never owed | `owes_reset`, `owes_retire`, `owes_challenge`, `owes_data`, `owes_stream_data`, `owes_streams` |
| MM-10 anyone's measurements | `Server::turn` ensures F and G of its own `mem_len` and `last_used`, so `r` is not free there |
| MM-11 the handshake deadline | `gone_ok` allows it (RFC 9000 §21.6), at `hs_deadline` and not before |
| MM-12 our reset token | `tokens_ok`: the one the static key gives its connection ID (RFC 9000 §10.3.2), and no ID given twice |

Found while taking these in: a server that ran out of packet numbers or AEAD budget had no lawful end (`spent`); neither had
one with no path left (`no_path`), nor one the client reset (`Act::Reset`); a server that reverted to the last validated
address (RFC 9000 §9.3.2 MUST) broke `sent_allowed` (`current_path`); no key had a limit on what it seals.

A server asked to stop (`Ev::Stop`, `stopped`): `received_ok` lets it refuse new connections, and `may_close` lets it end the
others with H3_NO_ERROR. Each step of the stop (`Server::part`) is a turn: it reads the clock first, so `cost_ok` bounds it.

A second review read the statement against the RFCs, for lawful servers it refused and unlawful ones it let pass:

| Finding | In the statement |
|---|---|
| R1 stream 3 only had to exist | `asleep_ok`: its whole content is owed (`answered(.., 3)`) |
| R2 one PATH_CHALLENGE's data for two addresses | `l.chals`: each draw of challenge data is for one address (`fresh_ok`, `rand_apart`) |
| R3 credit owed while bytes are missing | `owes_data` and `owes_stream_data` count bytes received, not the highest offset |
| R4 the client's RESET_STREAM was not looked at | `asleep_ok`, `frame_ok` (ResetStream), `owes_reset` |
| R5 old read keys owed for ever | `tries_gen`: the previous generation for three PTOs only (RFC 9001 §6.5) |
| R6 KEY_UPDATE_ERROR | `may_close` (§6.2); `opened_ok` refuses a packet that goes back a generation (§6.4) |
| R7 connection IDs over a client's rebinding | `cid_for`: the same ID while the client keeps its own (RFC 9000 §9.5), and empty IDs |
| R8 a path given up for ever | `given_up` ends when the client uses the path again; `owes_challenge` asks for a new challenge |
| R9 critical streams reset or refused | `broken`: H3_CLOSED_CRITICAL_STREAM |
| R10 NEW_CONNECTION_ID to a client with empty IDs | `frame_broken`: PROTOCOL_VIOLATION (RFC 9000 §19.15) |
| R11 PATH_RESPONSE on any path, of any size | `times_at` counts per address; `sent_allowed` asks for 1200 bytes (§8.2.1, §8.2.2) |
| R12 retired client IDs still used | `packet_ok` takes `cid_for`, but for a packet that only closes |
| R13 STREAM after RESET_STREAM | `frame_ok` (RFC 9000 §3.3) |
| R14 Retire Prior To of an earlier frame | `their_seqs` takes every frame's |
| R15 our IDs kept apart after they are retired | `ids_apart`, `opens_conn` and `names_none` look at IDs in use (`in_use`, `names`) |

## Third review: cl-mastercheck and cl-ptoloss (2026-12-22, against 3b41c653)

Each MM row is a lemma on phase-cl-mastercheck unless marked "read". In the first group the statement refused what the server
lawfully does, in the second it let pass what an RFC forbids.

| Too strict | RFC | In the statement |
|---|---|---|
| MM-23 a life begun by `Refused` could send no close | 9000 7.2 | `Refused` carries its packet, so `first_scid` and `odcid` are known |
| MM-24 a PTO before the handshake is complete | 9002 6.2.1 | `pto_at` is None for 1-RTT until then |
| MM-25 a PTO beside a loss time | 9002 6.2.1 | `pto_at` is None while `lost_at` has a time |
| MM-26 `pto_count` outlived discarded keys | 9002 6.2.2 | zero after the act that discards Initial or Handshake keys |
| MM-27 a PTO by the old path's round trip | 9002 A.8 | `pto_at` takes the current path's estimate |
| MM-31, MM-32 a later Initial in a small datagram, or with another source ID, had to be opened | 9000 14.1, 7.2 | `taken_ok` refuses both, so `all_opened` does not ask for them |
| MM-33 no ground for two closes the RFC allows | 9000 5.1.2, 19.16 | `may_close` has both |
| MM-35 a validated path kept the old window and round trip | 9000 9.4 | `confirms`: `cc` and `rtt` start again; `too_old` packets no longer count |
| MM-36 the loss of a path probe halved the window | 9000 9.4 | `Pkt::probe` |
| MM-39 every packet number was remembered | 9000 12.3 | `forgotten`: one below 32 opened ranges |
| MM-40 `three_ptos` was read as an exact moment | 9000 10.1, 10.2 | `kept_for`: not before the current path's, not after the longest |
| ptoloss: persistent congestion asked that all between be lost | 9002 7.6.2 | `persistent_loss`: that none between is acknowledged |
| ptoloss: every such pair had to be found | 9002 7.6.2 | `persistent_seen`: one space, declared lost at one event |
| closes: no ground when 4 bytes cannot encode the next number | 9000 17.1 | `spent` |
| closes: a NEW_CONNECTION_ID that clashes had to end the connection | 9000 19.15 | a MAY: moved to `may_close` |
| cl-live: a 1-RTT packet had to be opened in its own turn | 9001 5.7 | `held_back`: kept until the handshake completes, opened in that turn |
| MM-43 an acknowledgement of a packet declared lost had to be sampled | 9002 5.1, A.7 | `newly`: no record of it is kept |
| MM-44 only a packet's first ACK frame was sampled | 9002 5.1 | `rtt_acked`: every ACK frame, each after those before it |
| MM-45 old read keys owed for three PTOs after a packet with the new ones came | 9001 6.5 ("no more than") | `tries_gen`: once one came, from the first packet of the new ones either way (MM-190) |
| MM-46 a window that only the burst limit kept from filling could not grow | 9002 7.8 | `window_met` |
| MM-48 a connection begun by a refused packet had a closing period of 0 | 9000 10.2 | `longest_ptos` counts its address |
| MM-50 a burst was over only when a packet came | 9002 7.7 | `burst`: a loss detection timer ends it too |
| MM-60 a client at a new address that left us no ID to send there with: nothing could be sent, awaited or dropped | 9000 9.3 | `mute`: nothing is owed or due but the end |
| MM-61 an ID we retired ourselves still counted against the client's limit | 9000 5.1.1 | `their_seqs` takes the frames sent too |

| Too weak | RFC | In the statement |
|---|---|---|
| MM-3 `Refused` again and again | 9000 11.1 | one a life, and only of a datagram taken up while nothing had ended the connection (`still_up`) |
| MM-14 a packet opened before or after its turn | 9002 5.1 | `this_turns` |
| MM-20 any sequence number for a new ID | 9000 5.1.1 | the next one, or one already issued |
| MM-28 bursts not limited | 9002 7.7 | `sent_allowed`: `BURST` |
| MM-29, MM-30 any GOAWAY, one that serves nobody too | 9114 5.2, 7.2.6 | only once asked to stop; past every request answered and every one read before that, so 0 only when there was none (`goaways_ok`) |
| MM-34 the integrity limit counted the whole server's history | 9001 6.6 | this connection's packets that did not open |
| MM-37 ACKs nobody asked for | 9000 13.2.1 | a datagram that elicits nothing needs an unacknowledged packet, or closes |
| MM-38 PADDING past the window | 9002 2 | the window counts every packet in flight |
| MM-17 one draw for two challenges to one address | 9000 13.3 | each PATH_CHALLENGE's data is drawn for it alone (`asks_anew`) |
| MM-47 the packets behind the first one of a connection's first datagram could be passed over | 9000 12.2 | `received_ok` asks for them too |
| MM-51 one datagram could begin a connection and count for another too | 9000 8.1 | its first packet's ID is the new connection's (`act_ok`) |
| MM-52 a packet after a 1-RTT packet of the same datagram | 9000 12.2 | `packet_allowed`: 1-RTT comes last |
| MM-53 a packet number in too few bytes | 9000 17.1 | `packet_allowed`: `pn_len_ok` |
| MM-54 an ACK frame's ECN counts were anything | 9000 13.4.1 | none: the history has no marks |
| MM-55 MAX_STREAM_DATA for a stream the client has not opened | 9000 19.10 | it, or a later one of its type, was named |
| MM-56 a second RESET_STREAM with another code | 9000 13.3 | the same code |
| MM-57 STREAM_DATA_BLOCKED on a control stream the client does not allow yet | 9000 4.6 | the STREAM frame's condition |
| MM-58 RETIRE_CONNECTION_ID of the ID its own packet goes to | 9000 19.16 | `is_seq` |
| MM-59 datagrams that elicit nothing went past the window on a PTO | 9002 6.2.4 | the probes' exemption is for those that elicit an ACK |
| MM-64 a server that is never idle owes no answer | 9114 4.1 | `moves`: whatever is owed at a clock read (`Duty`) is met within a stated number of turns |
| MM-65 the close of a refused first packet has no address | `current_path`: a connection a refused packet begins is on the path that packet came from |
| MM-66 IDs issued later excuse a turn from its datagram | `unlucky` counts a draw as known only by what was before the turn (`id_known`) |
| MM-67 the KEY_UPDATE_ERROR closes of RFC 9001 §6.4 and §6.2 refused | `may_close`: a packet that came under old keys (`keys_crossed`), and an ACK in one for a packet under newer keys. Allowed, not demanded: ours picks the keys by the packet number and so never removes such a protection |
| MM-60 an answer to a challenge from an address with no ID left for it | `able`: `cid_for` |
| MM-63, MM-75 a packet with more challenges than room | `passed_over`; every challenge in an opened packet is answered, each by its own act (`owes_echo`) |
| MM-68 closes repeated for nothing | `sent_allowed`: another close only after a datagram attributed to the connection (`heard_since`) |
| MM-70 H3_NO_ERROR before the GOAWAY was written | `may_close` |
| MM-71 credit on the client's one-way streams was not owed | `owes_stream_data` |
| MM-72 a configuration without room for three one-way streams | `params_ok` (RFC 9114 §6.2) |
| MM-73 a response past the client's SETTINGS_MAX_FIELD_SECTION_SIZE | `over_their_limit`: not owed; the request is cancelled (`owes_reset`) |
| MM-74, MM-75 the count of turns began again whenever a limit held the thing back for a moment, or by a second probe | `debt`, `able`, `chances` |
| MM-76 PROTOCOL_VIOLATION for CRYPTO data of a level TLS left | `broken`: `left_behind` (RFC 9001 §4.1.3) |
| MM-77 a new ID equal to the one of our long headers | `frame_ok` (NewConnectionId) |
| MM-78 an ACK-only datagram for a packet acknowledged before | `acks_news` |
| MM-79 a server that gives one connection ID and no more | `owes_id`, up to four at a time and sixteen in all |
| MM-80 every datagram from a new address could be passed over | `takes_from` |
| MM-81 a close in one space only | `Duty::Close` per kind of packet (RFC 9000 §10.2.3) |
| MM-82 a request after our GOAWAY was still owed its response | `turned_away`: its stream is reset instead |
| MM-85 STREAM or RESET_STREAM after the client has it all | `told_first`, `all_through` (RFC 9000 §3.3) |
| MM-87 a RESET_STREAM or STOP_SENDING that was lost | `owes_reset`, `owes_stop` (RFC 9000 §13.3) |
| MM-88 the frames of a packet declared lost and acknowledged since were owed again | `missing`: not once it is acknowledged (RFC 9000 §13.3) |
| MM-90 the path the client left was owed no challenge | `owes_left` in `Duty::Challenge` (RFC 9000 §9.3.3): one since the move, none while an earlier one is out, none if a validation of the path was underway at the move (`underway`), or once the client is back. Our server sends it; the duty over the lives of a client that moved is not proved, see E7 |
| MM-104 the amplification limit left out datagrams to an ID retired, given in the same turn or not yet told, and to the first ID after the Handshake packet that ended the connection: a lawful server was refused | `bytes_for`, `attributed` in `amp_ok` (RFC 9000 §8.1), proved |
| MM-103 a full record's drop was refused: the lowest run waits for its one ACK, or the packets before it in the datagram filled the record | `passed_over` with `full_record` (RFC 9000 §12.3, §13.2.1) |
| MM-92 the key of the Retry tokens could be known | `key_drawn` in `master` (RFC 9000 §8.1.4), proved |
| MM-94 any datagram counted as progress on a debt | `sent_owed` in `moves`: only a byte or end that is owed when it is sent (RFC 9000 §2.2) |
| MM-95 a packet's datagram could be taken up in a turn that was over, before its keys were discarded | `seen` in `taken_ok`: no `Tick` since (RFC 9001 §4.9.2), proved |
| MM-96 a Stateless Reset could show bytes of a draw given to TLS | `resets_apart` in `accounts_proved` (RFC 9000 §10.3, RFC 8446 §4.1.3), proved |
| MM-97 the packets of a second datagram before a life's first clock read, when the first was refused | `this_turns` compares with the refused one too, proved |
| MM-98 a Retry could give an ID of an old draw, or one that names a connection | `retry_made`: of its own turn's draw (`drawn_now`), proved; `retry_apart` in `retry_first`: no connection's there (it follows from RFC 9000 §17.2.5.1 and §5.2; no sentence says it of a server), proved |
| MM-99 the ID number 0 issued again in the datagram that first carries it | `frame_ok`: nor the ID our transport parameters name (RFC 9000 §5.1) |
| MM-100 an acknowledgement was due though the amplification limit leaves no room for it | `due_at`: `ack_room` (RFC 9000 §8) |
| MM-110 a packet to an ID not its datagram's first, or retired, had to be opened | `addressed` in `received_ok` |
| MM-112 a reset token at the end of another connection's datagram ended the connection | `reset_seen`, `opened_by_one` |
| MM-113 stream credit was owed by a wrong count of streams over | `owes_streams` |
| MM-114 the same NEW_CONNECTION_ID sent for ever counted as progress on the ID owed | `Duty::NewId` |
| MM-115 forgotten addresses took a connection's places for ever | `addrs`, `takes_from` |
| MM-117 a connection ID was tied to its draw but not to its place in it | `id_made_at`, `spare_for`, proved |
| MM-118 a server asked to stop could begin a connection | `!stopped` in `act_ok`'s first act |
| MM-119 a late copy of a client's first Initial was owed a second connection | `remembered` |
| MM-120 a configuration whose parameters let no request in | `params_ok`, proved at `boot` |
| MM-121 a Retry's ID given twice in a turn, or that of the turn's new connection | `retry_once`, `retry_gives` in `retry_first`, proved (`once::lemma_lift_once`: a turn takes one datagram) |
| MM-130 a close for a NEW_CONNECTION_ID that contradicts the client's handshake ID was refused | `may_close`: number 0, which had no token, or that ID under another number (RFC 9000 §19.15) |
| MM-131 a close for retiring our ID number 0 in a packet to it was refused before our first long header | `may_close`: `names_id`, the ID our transport parameters name (RFC 9000 §7.3, §19.16) |
| MM-132 a close for CRYPTO data past the buffer was refused when a later frame of the packet fills the gap | `may_close`: judged as each frame came (`past_buffer`, RFC 9000 §7.5) |
| MM-133 a server that goes on after a changed final size, an ACK of a packet it did not send, or a STOP_SENDING for a stream it made and sent nothing on was refused | `must_close`: `act_ends`, which leaves out what the RFC says SHOULD end it and what is sent does not show (`may_pass`, RFC 9000 §4.5, §13.1, §19.5) |
| MM-134 a replay below the least packet number kept was owed an opening once two runs above it had joined | `forgotten`: after any prefix of the acts (RFC 9000 §12.3) |
| MM-135 a datagram that is a Stateless Reset of a connection there was owed an answer | `ends_in_token` in `received_ok` (RFC 9000 §10.3) |
| MM-136 an Initial to an ID drawn and not told yet was owed a connection | `opens_conn`: `issued_id` |
| MM-137 a packet that no client sends so was owed an opening, and what a later datagram did excused a drop | `misplaced` in `passed_over`; `opened_before` (RFC 9000 §5.1.2, §7.2, §12.2, RFC 9001 §4.9) |
| MM-138 a connection that its client's Finished ended at once did not count as a handshake in progress | `unfinished`: until its client was sent HANDSHAKE_DONE (RFC 9001 §4.1.2, §4.1.3) |
| MM-139 a run could begin asked to stop, with no `Stop` in the history, and refuse everyone | `!s.stop` in `first_view` |
| MM-140 a window that the burst limit held back, a probe's datagram counted, could not grow | the `Counted` arm of `act_ok`: `window_met` with `burst_most` (RFC 9002 §7.8), proved |
| MM-141 a probe timeout was refused while the amplification limit had room by a datagram to an ID not told yet | the `Pto` arm: `probe_let` with `bytes_for` (RFC 9000 §8.1), proved |
| MM-142 a second lot of losses of one datagram could not show persistent congestion | the `Persist` arm: `lasts_anew`, by the packets the controller took (RFC 9002 §7.6.2, B.8) |
| MM-143 an ACK frame that newly acknowledges nothing moved the loss timer, so a lawful probe timeout was refused | `loss_wait`: `waited`, frame by frame (RFC 9002 A.7), proved |
| MM-144 a client that moved and left us no connection ID, or to a path too small, had our timers go by the new path | `Act::Path` with `path_ok` (RFC 9000 §9.5, §14.2) |
| MM-145 bytes in error on a request stream that the server had answered had to end the connection | `app_ends`: `request_ends`, by the bytes read while the request was needed (RFC 9114 §4.1, RFC 9000 §3.5) |
| MM-146 a STOP_SENDING for our control stream could not be answered with its code while nothing of the stream was sent | `app_may`: `l.out.contains_key(3)` (RFC 9114 §6.2.1) |
| MM-147 a datagram that only validated a path counted as a probe, so a packet could not be given up in place of the one still owed | `unprobed` in `lost_ok`, `can_probe` in `probes` and `sent_allowed` (RFC 9002 §6.2.4, §7) |
| MM-148 a RESET_STREAM of a critical stream of which every byte had come had to end the connection | `app_ends`: `critical_ends` with `reset_early` (RFC 9000 §3.2); such a stream is still to be read to its end, `dropped` in `Duty::Read` and `Duty::Fin` |
| MM-152 the close for an early or crossed key update had no ground where the packet's payload did not parse, or the first update's packet was dropped | `may_close`: `update_early`, `keys_crossed` (RFC 9001 §6.2, §6.4), by the keys that packets came under (`came_under`) |
| MM-153 the close for the AEAD's limits had no ground where packets came to an ID retired but still held, or the last keys were acknowledged and never used by the client | `may_close`: `packets_for`, `gen_got(a) < gen_sent(a)` (RFC 9001 §6.6, §6.1) |
| MM-154 the close for IDs that pile up to be retired had no ground where the frames that issued them were late | `may_close`: `told_seqs` (RFC 9000 §5.1.1, §5.1.2) |
| MM-155 a close for one thing in a datagram was refused when something else in it broke a rule, which the server had not read | `not_milder`, `closed_promptly`: a violation counts against the code once something later was taken in (RFC 9000 §11) |
| MM-156 every retirement the client asked for was owed at once, however many: a server that keeps to a limit of RETIRE_CONNECTION_IDs not acknowledged, as it SHOULD, broke the clause | `owes_retire`: `retires_out`, at least twice our active_connection_id_limit are in packets neither acknowledged nor lost (RFC 9000 §5.1.2) |
| MM-157 the close after a stop had no ground where the client had used the last request stream there can be, so that no GOAWAY can name the next | `app_may`: `last_used` (RFC 9114 §5.2, RFC 9000 §2.1) |
| MM-101 a server that keeps new stream bytes back behind four short pieces, or behind 64 runs acknowledged out of order, was refused | `able` for `Duty::Stream`: `kept_back`, which needs a byte of the stream on its way |
| MM-102 a server with a full record of packets in flight, or on a path too small for 1200 bytes, was refused for sending nothing | `may_go`: `tracked` below `N_DATA` (992 of our 1024 places, the rest kept for probes; our own number: no RFC gives one), `too_small` (RFC 9000 §14.2); also `Duty::Probe` and `ack_room`. The table excuses no PATH_RESPONSE and no HANDSHAKE_DONE (`able`), which RFC 9000 §8.2.2 and RFC 9001 §4.1.2 have sent at once |
| MM-176 a challenge or its answer was owed by the window of the path the connection is on, not of the one it goes to | `may_reach`: `room_on` of that path (RFC 9002 §7) |
| MM-149 a full window excused sleeping past a probe timeout on a path not validated | `due_at`: `may_answer` (RFC 9002 §6.2.2.1) |
| MM-177 a burst that a probe's datagrams had spent did not let the server wait | `room_on`: `burst_most` (RFC 9002 §7.7), as `window_met` (MM-140) |
| MM-178 a probe, a stream's bytes or an answer were owed by a connection with no packet number left | `able`: `!spent` for each duty that sends (`puts_out`; RFC 9000 §12.3) |
| MM-179 past a clock of 2^62 microseconds a 1-RTT probe timeout passed before the handshake was complete | `pto_due`: `hs_complete` for 1-RTT at any clock (RFC 9002 §6.2.1) |
| MM-187 credit for the connection was owed to a client that sent bytes past the end of a stream, which use none | `owes_data`: no stream passed its final size (RFC 9000 §4.5) |
| MM-188 credit past 2^62-1, the largest a frame can say, was owed | `owes_data`, `owes_stream_data`: `n < VARINT_MAX` (RFC 9000 §16) |
| MM-189 a packet refused behind one of the same datagram that breaks a rule of HTTP/3's was refused itself | `still_up`: judged where the datagram was taken up (RFC 9000 §11), but nothing is refused behind the client's own close (§10.2.2) |
| MM-196 a close said again for a datagram to an ID the client had not been told was refused | `heard_since`: what the connection is attributed, `came_for` (RFC 9000 §10.2.1) |
| MM-197 a server that had spent its burst on Handshake packets could not send once the handshake was complete, if the end of the client's Finished had waited in a buffer | `burst`: the `Tls` act that completes the handshake starts it again (`completes`, once in a connection: the Handshake keys go, RFC 9002 §6.4, RFC 9001 §4.9.2), and no other act of TLS's |
| MM-198 packets under an ID that the client gave under two numbers were refused while the one was retired | `packet_allowed`: another number that gave the ID is retired by neither side (`held_id`); `cid_for`: `twice_given` (RFC 9000 §19.15, MAY) |
| MM-199 a client that moved twice, under another ID of ours each time, left the server no ID at the third address | `same_id`: a chain of addresses (RFC 9000 §9.5) |
| MM-200 nothing could go, a close neither, where the Handshake key had sealed all it may and TLS refused a message after the handshake was complete; and before an acknowledgment one packet fewer than `packet_allowed` lets go | `spent`: `space_done`, `untold` (RFC 9001 §4.9.2, RFC 9000 §17.1, A.2) |
| MM-201 losses were judged for persistent congestion by the round trip held when the controller took them, not when they were declared lost | `Act::Lost` carries the round trip, `lost_ok` checks it (`est_lost`), `persistent_loss` goes by it (`est_of`; RFC 9002 B.8) |
| MM-202 stream data whose acknowledgment was read, but not yet taken in by loss recovery, could not go again though the stream was not through; and data acknowledged of a stream not yet through could | `told_first` in `frame_ok`: how the frame begins is acknowledged and `Counted` (RFC 9000 §13.3, SHOULD); from a stream the client has acknowledged to its end nothing goes, taken in or not (`all_through`; §3.3, MUST NOT) |
| MM-203 a small datagram with a path frame was refused where the server's own count of the address had no room for a full one | `full_fits`: for this duty the bytes from the address count from datagrams that opened (`bytes_opened`; RFC 9000 §8.2.1) |
| MM-151 bytes past the end of a stream that HTTP/3 had read to its end were owed a reading for ever | `Duty::Read`: `!h3_read(a, id).1` (RFC 9000 §4.5) |
| MM-175 a request stream we reset was over while the reset was on its way, or while its response waited behind others | `stream_over`: the reset is acknowledged, and nothing of ours waits to be sent (RFC 9000 §3.1) |
| MM-160 a request that ended in a stream error behind its head was owed its response until our reset went out | `stream_error` in `Duty::Reply`; the reset is `Duty::Reset`'s (RFC 9114 §4.1.2) |
| MM-161 a request turned away by a GOAWAY that waits to be sent was owed its response | `turns_away` in `Duty::Reply` and `owes_reset`: the GOAWAYs written (RFC 9114 §5.2) |
| MM-162 the reset and the stop of such a request had no ground before the GOAWAY was sent, or in one datagram with it | `turns_away` in `frame_ok` (RFC 9114 §4.1.1), of a stream that HTTP/3 has read of (`read_ids`), which `rfc_h3_abort` there asks now too |
| MM-163 a request was owed its response while a GOAWAY waited for memory that ten responses not acknowledged held | none since: the GOAWAY holds no response back (docs/rca/2026-12-26-goaway-holds-replies.md), so it excuses none (`lemma_waiting_goaway_rejects`) |
| MM-175 a packet in error was owed a close though a good packet of its datagram had the same number, and the server opened that one | `errors_seen`: `was_opened` by the turn's end (RFC 9000 §12.3) |
| (dq) a connection could go on from another address of the server's, where a client's datagram came to | `stays_home`, asked by `sent_allowed` (RFC 9000 §9, §18.2, §9.6) |
| MM-192 an ID of the client's could go to a third address only if the client had used one of ours from there and from every earlier address, not from the last | `id_goes`: joined to one address the ID went to (RFC 9000 §9.5; quic's `cid_reuse_ok` has the same chain) |
| MM-164 a server that never sends a Retry was excused from taking a client by 64 Initials from forged addresses | `crowded`: all but 8 of those in the way are `shown`, by a token of ours or a Finished that TLS verified (RFC 9000 §21.6), proved |
| MM-165 a server without an idle timeout kept a silent client's place for good | `params_ok`: `0 < max_idle_timeout <= idle_most()`, ten minutes (RFC 9000 §10.1), proved at `boot` |
| MM-166 the bytes of connections that had ended were within the bound | `held_for` in `master`: the connections counted are no more than the lives not over; ensured by `Server::one_run` |
| MM-150, MM-170 a wait had to end by three PTOs without their backoff if the idle timeout is short | withdrawn: the refusal was right, and `pow2(pto_count)` in `idle_at` let a silent client be kept for ever. `kept_for` has no backoff, nor has the server's idle timeout (docs/rca/2026-12-26-idle-timeout-that-never-comes.md) |
| MM-171 a server that woke at the handshake's deadline, or the idle timeout, and went on with the client met the statement | `wakes_for` in `woken_by`: neither had passed when a wait began that the connection outlived; proved |
| MM-172 (MM-164 again) connections closed for a ClientHello from a forged address counted as clients met | `tls_over`: TLS answered `Complete`; proved, from `done_told` in quictls' `qs_inv` |
| MM-86, MM-91, MM-93 IDs replaced at once; the close with INVALID_TOKEN; an address that returned our Retry's token | `retire_prior_to` in `frame_ok`; `may_close`; `token_from` in `amp_ok` (RFC 9000 §5.1.1, §8.1.2) |
| (duvetquic) RETIRE_CONNECTION_ID of a number whose NEW_CONNECTION_ID was lost; an ACK's delay in the handshake | `told_to_retire`; 0 but for 1-RTT |
| (halfrtt) a packet to an ID drawn whose NEW_CONNECTION_ID has not gone out yet; keys turned by a packet that authenticates and is then refused | `issued_id`: the ID comes from the same draw as one of this connection's IDs (`ids`), so another connection's ID still does not count; `gen_ok`: `authentic` (RFC 9001 §6.2) |
| (ours) a response written later counted as written at every earlier wait | - | `Act::Reply` says when; `answered` needs it |
| (ours) a request had to be answered though bytes of other responses waited for the client's credit | - | `clogged`: it may wait then; see Choices |
| MM-190 the old read keys dropped three PTOs after our own key update, though no packet under the new ones had come | 9001 6.1 ("MUST retain old keys until it has successfully unprotected a packet") | `tries_gen`: `gen_got(a) < n`; the three PTOs count only once one came |
| MM-191 a CONNECTION_CLOSE to a second address with an ID of the client's that went to another | 9000 9.5 | `packet_allowed`: `id_goes` binds a close too; only the retirement of the ID is no matter to it |
| MM-193 a request read as malformed in an earlier turn answered like a good one, and with that answer's end the reset no longer owed | 9114 4.1.2 | `Act::Reply`: `may_reply` (`error_known`, and within a turn `unspoilt`) |
| MM-194 a new address validated by a short PATH_CHALLENGE alone: the second validation at 1200 bytes never came | 9000 8.2.1 | `Duty::Challenge`: `owes_wide`, once the client sent more from there |
| MM-195 an Initial packet processed behind a Handshake packet of its datagram | 9001 4.9.1 | `Act::Opened`, `Act::Refused`: `keys_gone`, of the acts before the packet and not before its datagram |

Stricter than an RFC, since ours never does it, so a server that does is refused though the RFC allows it. The first three are the critic's rows in
docs/areas/cl-mastercheck.md, the others rows of docs/carryovers.tsv:
- MM-69, MM-83, MM-84: STOP_SENDING on a one-way stream of unknown type; the same close sent again; a close for changed stream data.
- MM-89 (`mm-one-cc`): any congestion controller but this NewReno, to the byte (RFC 9002 §7).
- MM-164: a server at its limit that refuses a client while more than 8 of those in its way never showed their address. To send a Retry first is a MAY (RFC 9000 §8.1.2), and so is to refuse for want of room (§5.2.2).
- MM-165: no idle timeout, or one over ten minutes. RFC 9000 §10.1 leaves both to the endpoint.
- Every datagram of an unknown version, and every short one for an unknown connection ID, is owed its answer (`answered_ok`). RFC 9000 §6.1 lets a server limit how many Version Negotiation packets
  it sends, and §10.3 makes the Stateless Reset a MAY; ours sends each.

Open:
- `echo-held-records` (closed, cl-goneshut-done3): owed a PATH_RESPONSE or HANDSHAKE_DONE with all 1024 records in use, the server closes with INTERNAL_ERROR (docs/areas/cl-echofull.md). From 992 on it kept both back, for the sake of probes; that is mended (docs/rca/2026-12-27-response-behind-the-probe-reserve.md, docs/rca/2026-12-28-lost-handshake-done-behind-the-probe-reserve.md).
- MM-10: `Res` is the caller's in `master` alone; `Server::turn` ties it to its own measurements.
- MM-15 (read): a datagram taken while a timer was due is held and in no event until its turn comes.
- MM-90: the challenge to the path the client left: quic owes and sends it at every move; that no life sleeps on `owes_left` is proved only of a client that stayed at one address (E7).
- MM-91's other half: RFC 9000 §8.1.2 says a server SHOULD close with INVALID_TOKEN on a token it knows to be bad. Ours does (`refused_sent`), and the
  statement accepts that close (`close_made`), but it does not ask for it: a server that drops the Initial meets the statement.
- MM-62: what the literal `H3_ALPN` and the labels of quictls/keys.rs hold is read, not proved.
- An ID we give up (`evict_cid`) leaves the server's count at once, the statement's when its RETIRE_CONNECTION_ID is sent: a
  client that sends one ID too many in between is not closed. To be closed in quic, by counting it until then.

Interfaces settled: `ls` is built in crates/shell/src/lives.rs, a relation over `server_ok_run`'s states (cl-live). Received packets
come from one log in quic, `rx_log` (cl-closes, cl-duvetquic). `Res.asked` has the bytes each turn asked for,
bounded by `TURN_MEM` (cl-m7).

What phase-cl-tlsland supplies, on this branch: `QuicServerApi::lemma_wf` ensures `rfc8446_server`, `v_tls_fed`, `v_tls_sent`,
`tp_told`, `v_tls_failed`, `v_keys_dropped`, `v_keys_ordered`, `v_keys_tls` and, while open, `v_tls_going` of every connection at
every view (docs/rfc8446-server.md); `keys_ok` is in `server_ok_run`. The received acts of the lives are the connection's log
(`TlsCall`: `Got`, `Bad`, `Fed`), whose `acts_ok` gives `opened_ok` and `refused_ok` but for `taken_rest`, which `acts_rested` has (docs/areas/cl-parts.md).
