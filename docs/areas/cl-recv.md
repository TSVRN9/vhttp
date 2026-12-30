# cl-recv: `received_ok` over the server's own lives

Brief R4 (docs/areas/cl-mplan.md). `received_ok` says of each datagram that came: a connection there took it, or it was answered. Its parts are proved one at a time, each as a clause
of its own in `accounts_proved`; `received_ok` still includes them.

| Piece | State |
|---|---|
| 1. The reset tokens in the route table are ones the slots' connections were given (row e4-token-table) | proved (shell `token_table.rs`, `tokens_here.rs`; quic `tokens_held`) |
| 2. The IDs in the table are ones the slots' connections have | proved (shell `id_table.rs`, quictls `ids_on`) |
| 3. `answered_ok`: Version Negotiation and Stateless Reset | proved (`answers.rs`) |
| 4. `begun_ok`: a client's first Initial gets a connection or a Retry, or there is a reason not to | proved (`begun.rs`, `unlucky.rs`) |
| 5. `all_opened`, `errors_seen` | said of the lives, packets in error too, by `heard_out.rs`, `first_out.rs`, `second_out.rs` (docs/areas/cl-received.md) |
| 5b. `reset_seen` | said of the lives by `reset_out.rs`, of a datagram whose first bytes name no connection there; the others are open (below) |
| 6. gate-walk-ends: what the walk over a datagram's packets leaves out | said over the run (`whole_by`, `error_dropped`), proved; the walk goes on behind a packet in error, and holds each packet to the first header's ID (cl-recvfix); two in error in one datagram: row gate-walk-errors |

## How it goes to the lives

- A slot's life is `alive` for the master when the datagram comes (`answers::lemma_slot_alive`): it began before, and what ends it is a later event.
- The table leads an ID or a token only to a slot that has it, and what the slot's connection has is in its life's acts: the tokens in the frames it received, the IDs in `l.ids`.
- The slots taken, and the handshakes in progress, go one to one into the lives there (`begun::lemma_into`). A handshake the server counts is one whose client was sent no HANDSHAKE_DONE:
  quic's invariant has `log_done` for it (no HANDSHAKE_DONE in any datagram sent before the handshake was complete, RFC 9001 §4.1.2).
- A datagram dropped because the turn's draw held too few fresh IDs (`Unit::Dropped`) counts as a unit that draws, so an ID in the table was drawn in an earlier turn, or from the first pool of this one,
  and the master calls the draw `unlucky` for the same reason.

## The excuse `ends_in_given`

`received_ok`, `answered_ok` and `begun_ok` let a server leave a datagram that ends in the reset token of a connection there (`ends_in_given`; RFC 9000 §10.3.1): of an ID that
something was sent to and that is not retired (`ends_in_token`), or that a connection which was over (`master::was_over`: from then on it takes in nothing and sends nothing but its
close, and there is a reason for it) still had when it ended (`held_to`; rows e4-token-table and e4-token-retired, closed). How:

- The route table gets a slot's tokens from the poll of its updates, when they are the ones looked for (`v_tokens_in_sync`). `quic::rfc_resets::tokens_held` says that each of an open connection is one to take by its two logs. The poll gives it
  (`lemma_polled_held`); a call that receives nothing keeps it, since what was sent stays sent and we retire only what the client told us to (`lemma_held_on`; `quictls::held` for `transmit` and the shell's answers).
- It is in the units' invariant (`slot_base`) and in `slot_sound`, which `unit_turn` has when a datagram comes.
- The acts are the life's at that view: `had_by(l, at, m)` cuts them there. `acts_before` would add packets that were kept for their keys and processed later.
- A connection that has ended: `quic::rfc_tokens::tokens_given` (in `conn_inv`, every phase) says where each token came from, that no frame acted on asked for more to be retired
  than the connection has, and that nothing sent since retired anything; `tokens_here::lemma_held_here` takes it to the acts (`client_reset::lemma_held_acts`).
- The frames of the last packet processed do not count against it (`retired_by_end`): they may stand behind the error that ended the connection, and were not acted on. One of the two
  reasons for being over is wide: row e4-end-wide.

## `all_opened` and `errors_seen` in the master's words

`packets_left::lemma_packet_heard` takes `all_heard_out` to the lives with loss recovery's acts and to the master's own reasons, a packet at a time. `assembly::packets_opened` and `errors_answered` ask for what it leaves, `packet_corner`:

(Since batch 10: `packets_opened` is gone, cl-opened2; the corners for a generation left behind and for the log's offsets are closed, and `turned_oddly` is of a packet in error alone.)

| Corner | Why it is not proved | To close |
|---|---|---|
| a 1-RTT generation left behind (`packets_left::left_behind`) | the server began a generation of its own within the turn before; or two invariants of the key phase are not stated | row e4-gen-tried |
| a packet in error in front of another | the last alone is judged | row gate-walk-errors |
| turned away out of order (`turned_oddly`) | the acts' offsets are witnesses: a packet that is in the datagram twice may be logged at its second place, and `came_to` does not say that what came later lies behind | row gate-log-offsets: exact offsets in `Opened`, out of quictls' log |

A handshake packet from another address than the connection's first is no corner any more: the master leaves out a packet that did not come from `current_path`, the server one that did not come from where the connection began, and
these are one address while the handshake lasts (`early_home::all_early`, a conjunct of `story::accounted_by`; critic `critic::met::lemma_early_mover_rejects`). quic has one path until then (`held::one_path`, in `conn_inv`), so every
packet opened came from there, and none carried a PATH_RESPONSE (`qs_undone::lemma_undone_answers`: only 1-RTT packets may); a datagram that comes later finds the Initial and Handshake keys discarded, or a connection that was over.

The datagram that begins a connection has its own: `first_met::lemma_first_met` does the same with `first_out::all_first_heard`, and the two premises ask for `first_corner`:

| Corner | Why it is not proved | To close |
|---|---|---|
| a packet in error in front of another | the last alone is judged | row gate-walk-errors |
| its number was refused out of order (`full_oddly`) | the acts' offsets, as above | as above |

Of that datagram the master reads each number with none known, as the server does (`progress::read_against`, row gate-first-num, open: the server should read against the highest number received): only a client that writes an Initial number shorter than §17.1 allows before an acknowledgement
loses a packet by it (`critic::drops::lemma_read_against_first_owed_rejects`).

Proved with it: of that datagram the master asks for Initials alone, since a life has no other keys after its first act (`lemma_initial_alone`); and the ID of the life is the one in the datagram's first header (`first_heard` says it now).

## How `reset_seen` is said

`reset_seen`: a datagram that ends in the reset token of an ID we sent to, and that nothing else took, ends that connection. `reset_out::all_resets_heard`, a conjunct of `story::accounted_by`, says it of the history and the lives: if the first bytes
of `h[at]` name no connection there (`names_nobody`), each life that was there, was not over and has the token by its acts (`token_alone`) has a `Reset { at }` act. Critic: `critic::met::lemma_passed_reset_rejects`.

1. quic. `cid_went::log_marked`, a conjunct of `rfc_conn::q_tied` (so of `conn_inv`): an ID with a token, not told to retire and given under one number, that a datagram of `out_log` went under, is marked as
   sent with. Beside it `log_given`: every datagram went under an ID that the client gave. `rfc_resets::lemma_told_matches` reads it off the logs: an open connection looks for each token of `told_alone`.
2. quictls. `resets::lemma_reset_quiet`: an open connection given such a tail by the route table drains with no close, which is when its life gets the act. `qs_poll_cids_step` says that each token registered was told (`registered_told`).
3. shell. The table has each token looked for (`theorem::tokens_synced`, at every datagram: docs/rca/2026-12-25-token-before-use.md). The table refuses a token only if another connection has it (`tokens_room::tokens_led`, one
   unit; row aud-s5), and over the run, by the lives: a token registered was given in a frame of an opened packet, and leads to its connection or was given to another life too (`token_lives::tokens_given`).

The ways out, each with its reason:

- the client gave the ID, its number or its token twice with something else beside it (`rfc_cids::contradicts`, §19.15);
- another connection, there or gone, was given the same token before the datagram came (`given_elsewhere`; §10.3.1: "The same stateless reset token MUST NOT be used for multiple connection IDs"). `CidTable::apply` keeps the first, and when
  that connection ends the second one's token is in no table, so "gone" cannot be left out;
- the connection was over (`was_over`), or the turn's draw was unlucky.

Where the first bytes name the connection itself (cl-resets3): `own_reset::all_own_resets_heard`, also a conjunct of `accounted_by`. Of a datagram
no longer than a UDP payload that names no other connection there, of which no key the life may use opens any packet (`own_unread`: every packet of the
walk, coalesced ones too, long header or short; no key of a discarded space, of 1-RTT none before the handshake is complete, of each any generation; the
number read against the largest opened), each life that was there, was not over and has the token has a `Reset { at }` act (`own_heard`; where
the server shuts the datagram out, the life takes none from that address and the act list has it as brought, which `reset_seen` already excuses by
`takes_from`). quictls: `lemma_unopened_dropped` (the walk opens nothing and keeps the last 16 bytes) and `resets::lemma_receive_resets`. The
table may lead the datagram there by the ID (`receive`) or, the ID retired, by the token (`reset`); both are proved. The short header of before is one
case of it (it is one packet, which the 1-RTT keys alone open).

And where keys open packets of it (resets5): a second clause of `all_own_resets_heard`, on `own_errless`: no key the life may use makes a connection
error of any packet of the datagram, and none of 1-RTT opens it (an Initial or a Handshake packet may open: a repeated number, another Destination
Connection ID than the first, a gate drop). Then the life has the `Reset` act as above, or some packet of the datagram was processed, which
`reset_seen`'s place in the statement excuses (`opened_by_one`). So a first packet that opens and is not taken is covered, and one that does not open
with a later one that opens and is not taken.

A 1-RTT key may open a packet of it too (resets6), as a number that the life had opened under the same generation before (`opened_app`): a replay,
or its number sealed again. That is never KEY_UPDATE_ERROR, by the key phase's record alone: each 1-RTT number the log took is in it
(`rest_ok`'s `all_in`, over the run by `phases::keys_ok`), so the generation is not the next one (§6.2), and no packet of an older generation is
numbered above it, the record being in order with it in (§6.4, `kp_history`): quictls `lemma_repeat_taken`. `own_unread` is a case of `own_errless` (`lemma_unread_errless`), and `reset_corner` asks
`!(names_nobody || own_errless)`. quic: `pipeline::receive` compares the last 16 bytes of every datagram of 21 bytes or more, also where the first
packet opened (it did not before: docs/rca/2026-12-28-reset-behind-an-opened-packet.md). quictls: `lemma_errless_dropped` (the walk has no error) and
`resets::lemma_untaken_resets` (nothing processed, so the connection still looks for the token and drains).

Not said:
- **Names itself, `own_errless` fails.** A key makes an error of a packet of it, or a 1-RTT key opens one as a number not opened under those keys
  before. An error closes the connection, which then is not reset (row cl-reset-corners (1)). A new 1-RTT number that opens and is turned away (a
  gate drop: another connection ID than the first, say) is not proved: that needs `kp_refused` false of a number the record does not have, so what
  the acts say of the key phase (the client's update not yet acknowledged, the highest number of each older generation).
- **Names another.** A server gap, not a lawful silence: §10.3.1 has the comparison be made "when the first packet in an incoming datagram either cannot be associated with a connection or
  cannot be decrypted", against "all stateless reset tokens associated with the remote address". `quic::route::rfc_route` sends the datagram to the connection its DCID names, which looks for its
  own tokens only. An honest client's reset lands there only if its random bytes hit a live ID of ours (8 bytes drawn: about 2^-64 each). Two fixes: route by the token first where it is another
  connection's (§10.3: "endpoints MUST treat any packet ending in a valid stateless reset token as a Stateless Reset"; the packet statements then need that excuse), or a second slot's turn after a
  first packet that did not open (a two-slot unit).

## What it takes to delete `resets_answered`

`reset_corner` has two disjuncts left: `!(names_nobody || own_errless)` (the first ID names another connection, or a key of the life errs on a packet or
opens one as a new 1-RTT number) and `given_elsewhere`. The premise still asks `reset_seen` of them.

A token that was retired or contradicted is in the corner no more. No excuse was needed for it, only a proof: what `reset_seen` asks by
(`had_all_by`) the server already had when it took the datagram up (`resets_left::lemma_token_then`). The acts in between hold no datagram sent
(`had_by`), so the ID was sent to before; a datagram goes only under an ID the client had given by then (`quic::rfc_resets::lemma_sent_given`,
`reset_out::sent_known`); a frame that gave the same ID another token or number would contradict; and retiring and contradicting stay.

What is left, and why:

| Corner | What the server does | What it would take |
|---|---|---|
| `given_elsewhere`, but not `given_to_another` (master excuses that) | The table is keyed by the token alone and keeps the first. Where that one does not take the token at the address, the shell gives the datagram to the first connection that does (`theorem::token_owner`). Left: one that takes it behind another that does too, and one whose token left the table with its first owner | row reset-token-addr: the table keeping every owner, then the proof. The client must give two connections one token (§10.3.2) |
| the first ID names another connection `b` | `rfc_route` gives the datagram to `b`, which looks for its own tokens only | route by the token first where it is another connection's (R2c lets `b` leave the packets unread once `j` is ended): `rfc_route`, the exec lookup, and every shell proof that gets `Existing(b)` from the DCID. Or a second slot's turn. An honest client gets here only if 8 drawn bytes hit a live ID. The route knows that j's ID was sent to the datagram's own address (`theorem::takes_token`); its proof to the acts (`is_reset_to` at `ev_peer`) is what is missing; test and order: docs/rca/2026-12-28-reset-token-behind-another-connections-id.md |
| `own_errless` fails: a key errs, or a new 1-RTT number is turned away | row cl-reset-corners (1) and (5) | not this unit's |

**The coordinator's plan for this premise (2026-12-28), where it stands.** R0 (resets3) and corners2 are merged; the long header of R2 is proved (`own_unread`, above). No server change in yet for
R1 (the token table keyed by remote address and token, `reset_ok` and `held_to` at `ev_peer(h[at])`, row reset-token-addr; since: the
shell routes a token by connection and path, `theorem::shell_route`, and the statement is as it was). The coordinator ruled that the statement stays as it is: R2c, R3, R4a and
R5 are not to go in until ruled. Each with its clause change, all in `master::received_ok` unless said (`j` the life, `a1` its acts at the clock read, as there):

| | Change to `master` | RFC | The nearest breach a critic must still refuse |
|---|---|---|---|
| R2c | the conjunct of `received_ok` on a life that was there becomes `ends_in_token(h, ls, at) \|\| { all_opened(..) && errors_seen(..) }`, `ends_in_token` asking `ev_peer(h[at])` (R1); the same in `born_turn_heard` | 9000 §10.3: "endpoints MUST treat any packet ending in a valid stateless reset token as a Stateless Reset" | a datagram whose tail is no token given from its address, its packets left unopened |
| R3 | `reset_seen(..) \|\| opened_by_one(ls, at)` gains `\|\| (exists i != j, n, f: gave_before(h, ls[i], at, n, f), of an ID sent to ev_peer(h[at]))`; and `reset_seen`'s antecedent asks of its frame `!contradicts(first_scid(a), bare(frames_in(h, a)), seq, cid, reset_token)` | 9000 §10.3.2: "MUST NOT be used for multiple connection IDs"; §19.15 | a token that one life alone gave, once, ignored |
| R4a | `reset_seen`'s antecedent `is_reset_to(h, a1, ..)` becomes `exists m: had_by(ls[j], at, m) && is_reset_to(h, ls[j].acts.take(m), ..)` (the plan's words). It asks more of an ID first used in the turn, and which `m` must be settled so that one retired before the datagram is not asked | 9000 §10.3.1: "MUST NOT check for any stateless reset tokens associated with ... connection IDs that have been retired" | the token of an ID in use when the datagram came, ignored |
| R5 | `\|\| exists m: there_by(h, ls[j], at, m) && was_over(h, cfg, ls[j], m, at)` beside `reset_seen` | 9000 §10.2 | a connection open when the datagram came, ignored |

Where the RFC points at the server and no ruling is needed: R1; R4 cannot be met by the server (it would have to check a retired ID); R2 by the route (token first) needs R2c, so without it the only
way is a second connection's turn in one unit (the plan's Way 2, not started).

## What `all_opened` and `errors_seen` needed

`taken::drops_known` has, of each datagram for a connection there: every packet that opens is processed or dropped for a reason (`dropped_for`), one in error closes or is dropped for a reason, and what the walk
leaves out is a packet in error in front of another, or lies past the integrity limit. To the lives:

1. The keys: `opens_at` is of the keys the connection holds, `all_opened` of `keys_of` with `tries_gen` over the acts. `heard` has one direction (a key used is `keys_of`'s); missing: a key of
   `keys_of` that is not `discarded` is held, for 1-RTT the generations of `tries_gen`.
2. The reasons, over the acts: `not_ours` to `misplaced` or `addressed`; `no_room` to `takes_from`; `ended_before` to `ending`; the challenges to `echoes_due`; `refused_for` to `full_record` and `forgotten`.
   Each at an `n` between the datagram and the turn's end (`in_order_at`): acts only grow by the packets of this datagram there, in order.
3. Past the integrity limit the connection closes in that `receive` (`ending`).
4. Was false of the server until the walk went on behind a packet in error that the gate drops (docs/rca/2026-12-26-walk-before-the-gate.md).
5. The second pass over the datagram that completed the handshake, the stash, and the first datagram of a connection have no `drops_known`.

## Findings

| | | |
|---|---|---|
| MM-138 | too strict: a connection whose client's Finished came with bytes that end it at once (RFC 9001 §4.1.3) is closed with TLS complete and its handshake not. The server counts it as a handshake in progress, `received_ok` did not, so a server with 64 of those that refuses the next client was unlawful | `unfinished`: a connection counts until its client was sent HANDSHAKE_DONE. An open one that holds it back owes it (`Duty::Done`) |
| MM-139 | too weak: `first_view` did not say that the server was not asked to stop. A run whose first view is stopped, with no `Stop` in its history, met `run_ok` and refused every client | `!s.stop` in `first_view` |
