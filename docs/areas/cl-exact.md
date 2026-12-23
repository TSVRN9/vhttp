# cl-exact: the server's account, by equality

`accounted` and `accounted_by` said what is proved of the lives as a list of facts about a witness, and four reviews in one day each found a wrong
witness that met the list. Now the lives are the value of one spec fn of the run. All of it is ghost.

| Piece | State | Where |
|---|---|---|
| 1. The lives are `led_of(run, units, n)`, a fold of one step fn over the run's views and units: the acts of every kind, `odcid`, `tp`, `out`, `ids`, `chals` (`lives_are`). A run has one list of lives (`lemma_one_account`), and a longer run goes on with it (`lemma_led_prefix`) | proved | `shell/exact.rs` |
| 1. The recovery histories are `recs_of(run, units, n)`: each life's is its own connection's `ld` (`recovered`) | proved | `shell/recovered.rs` |
| 2. Each act kind and each ghost with an entry dropped, doubled, moved, changed or invented is refused; so is a life that no step of the run began | proved, but for the rows below | `shell/critic/exact.rs` |
| 3. The ACKs and losses of a history are those of the packets the life received and sent (`mm-rec-acts`) | open | below |
| 4. What `cl-received.md` needs of quic: the `unheard` lives, `l.odcid` | open | below |

## Decisions

- **A function, not a relation.** The step lemmas already built the next lives; each now also ensures that what it built is the step fn's value.
- **A unit draws at the first part of its turn's draw that is still free and gives it its bytes** (`place_of`), not at one chosen for the whole run (`parts_of`). It depends
  on the run so far only, so a longer run keeps the lives. `lemma_place_of`: taking the first never runs out.
- **The old clauses stay** beside the equality (`lives_told`, `acts_logged`, `conns_told`): a reader sees what the value is good for, and none is weakened.
- **The step fn is read back** (second half of the critic). Equality with a list that is itself short would be worth nothing, so from the definition: a clock read,
  a datagram sent, a packet taken or refused (of the datagram that made the connection too), a call of TLS and the end each have their act at its place in the life.
- **The recovery history is not a field of `Life`**: `master` folds its own from the acts, and a field would be a claim beside it.

## What the critic could not refute (row `cl-exact`)

The step fn chooses, by `choose`, among several names of one thing. The value is one, but the statement does not say which:

| Choice | Among |
|---|---|
| `id_offs`, `chal_mid` | places in one part of a draw, when a draw repeats its bytes |
| `chain_of` | states that lead a transmit unit through the same datagrams to the same end; read only for a connection that is not open after it. They could differ in the recovery history that such a life keeps |
| `first_of` | packets of a first datagram that opens, for an `unheard` life; goes away with piece 4 |

The other choices have one value: `draw_ix`, `new_slot`, `leader`, and the slot of `pumped` if its connection logged anything (`units_frame`). `stash_ix` was a free choice among equal
datagrams, which may come from different addresses; it is now the last equal one the life received, and that is the one kept, since every datagram given to a connection replaces or
clears it (`stash_after`).

And: a history is its connection's as of its last open state, or its last datagram that was no close, so what the step that closed it did (an ACK in the datagram that closed it) is not in
it. The step fn's `out`, `ids` and `chals` are not read back in the critic, only the acts. An `unheard` life has its first packet alone, whatever its connection took later. A `Sent` act's `gens` is empty: the key generations of what was sent are not told yet
(master's B2). `accounted` holds of some run that explains the history; `accounted_by` is of the server's own.

## What pieces 3 and 4 need

Both need the same thing of quic: that a packet of a datagram is processed exactly when the gate passes it. Today `on_datagram` says what holds
of the packets it marks (`took`: `v_dgram_in`, `v_dgram_took`) and never that one is marked.

- **Piece 4**: on an accepted connection the first packet passes `gate_spec` (Initial, 1200 bytes, the first path, the client's own IDs, a fresh number), so it is `took`, or the
  connection closed for it or for the error handed over. Then `born_logged` begins with a packet, `begun` holds of every new connection, and `unheard`, `first_of` and `unheard_in` go.
- **Piece 3**: `rx_ev_recorded` lets an `Ack(i, j)` event come from any packet `i` of the datagram; it must be one that `took` marks. Then `all_heard` (quic `ld_heard.rs`) is of the log's
  `Got` entries, composes over a call as `recs_on` does (`quictls/qsg/recs.rs`), and with `recovered` and `conns_told` gives: every `Named`, `Acked` and `Sample` step of a life's
  history has an `Opened` act with that ACK frame, and every ACK frame of an `Opened` act its steps while the connection was open.
- **Why not here**: the gate's verdict is known only in `on_gated_one_b`, and must pass through `took_one`, `took_n` (which lack the datagram's length) and the contracts of about ten fns of
  `quic/conn/rx.rs`. The area's limit is a small module of its own in quic, and session closejoin is joining those very contracts. It should be done after that lands.
