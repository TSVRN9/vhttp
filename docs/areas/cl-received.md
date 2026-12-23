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
| Each packet came in the turn that took it, or was held back; each draw is a turn's; the first act is an Initial, in a datagram that names `l.odcid` (`all_came`) | `shell/came.rs`, `quictls/api_spec/qs_late.rs` |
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
- **The lives are a ghost field of `Server`, not a function of its run.** `parts_of` chooses where each unit drew, for a whole run at once, so a longer run may
  choose anew. Kept lives need only that every earlier draw is before the turn's clock read, and every later one after it (`draws_from`).
- What quiche, quinn and ngtcp2 do was not looked up: nothing here changes what the server does.

## Left

| Gap | What closes it |
|---|---|
| Lives of which only the first packet is told, whatever the connection takes later (`unheard`, pinned to the run by `unheard_in`): those whose `accept` logged no packet of the datagram | An ensures of quic's `conn_step_on_datagram` for the first datagram of a connection: one of its packets is taken (`took` has a true entry), or it closed for one of them |
| `taken_rest`: the packet went to an ID of ours | `v_dgram_in` (quic) has it of the packets taken, against `v_odcid_spec` and the IDs issued; the log must carry it, and the shell tie issued IDs to `l.ids` |
| `taken_rest`: an Initial's datagram has 1200 bytes, and its Source Connection ID is the first's | An ensures of quic's receive step over the packets taken; then a clause of `may_take` |
| `taken_rest`: generations rise with the packet numbers (RFC 9001 §6.4) | `v_keys_ordered` (`lemma_wf`) has it of the connection; the log must carry it per entry |
| `act_ok` beside them: not `ending` | The quic half is done (cl-closejoin): `conn_step_on_datagram` ensures `conn_ends_last` (rfc_conn.rs): a connection that is not Open logs no packet and keeps its close, and a packet with a CONNECTION_CLOSE is the last one logged. A reset is `on_reset_candidate`, after which the connection is not Open. Left: the lift to the acts of the lives |
| The first act's packet names `l.odcid` itself (its datagram's first header does, and for an `unheard` life the packet does) | The same ensures as for the `unheard` lives: that `accept`'s `rx.packets[0]`, whose `p.dcid == dcid` `accept_mid` has, is the first one taken |
| 3. `tls_ok` at 1-RTT: that the bytes are the next of the stream, or the client's at all: nothing over the lives ties them to a packet. (TLS refuses any, so such a call is the last.) | `arrived_ok` (quictls, qs_tls.rs) for OneRtt: while open, `v_crypto_base_spec(OneRtt)` is what was fed at OneRtt; then `next_ok` without its exception |
| 3. C4: the rest of `tp_ok`: that the other parameters are the configuration's, and initial_source_connection_id the ID we send from | quic's `conn_accept_tp` drops them. It should ensure what `fill_local_tp` does: `c.hs.local_tp@` is `tp@` but for the four IDs and tokens, with `initial_source_connection_id == Some(rand.subrange(0, 8))`; then one clause of `ids_told`, and the source ID of what is sent (the sent half) |
| That the account has no more than the log: `conn_told` has the log's entries in the first `n` acts of the life, and says nothing of a packet or a call of TLS after them, or of a life that is no connection's. Each such act is still checked against the history's bytes (`acts_heard`, `all_came`) | `heard_ok` has it of the lives there are (`told_by` of the whole life); `carried` should say that a life no slot leads received nothing more, then a clause beside `conns_told`: each life is some connection's, told by its log at its last view |
| That TLS is given the CRYPTO bytes that came, not only that what it is given is the next of them | `v_tls_going`, `v_tls_fed` (quictls, `lemma_wf`) have it of the connection while it is open; lift them to the lives |
| 4. MC-8: `life_ok` of the account, and `lives_apart` | `accounted_by` has `lives_told`, the clauses proved so far. The finished theorem asks `accounts` of the same `Server::story` |
