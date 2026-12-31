# Telling connection `j` of a reset behind `b`'s connection ID (row reset-token-addr)

RFC 9000 §10.3.1; docs/rca/2026-12-28-reset-token-behind-another-connections-id.md ("Without diverting"). The statement does not change.

**State: wired, proved both ways, and joined to `reset_seen` ("Step 5" below). Open: the residuals listed there.**

## Design

A unit of its own, after `b`'s, in the same turn:

    theorem::Unit::Told { d: Seq<u8>, from: Addr, now: u64 }

- `unit_step`: `exists|j| told_of == Some(j) && #[trigger] told_step(old, j, d, from, now, new)`; history, route and every other slot stay.
- `unit_turn`: `now == old.last_now && clock_read(old.hist)`, `old.hist.last() == Ev::Recv { now, from, bytes: d }`.
- `run_ok`: a `Told` at `k` follows the datagram's unit: `k > 0`, `units[k - 1]` is `Datagram` of the same `d`, `from`, `now`, and
  `told_token::tell_due(run[k - 1], d, from, run[k]) == Some(j)` for the `j` it steps. With `b`'s log as before and `b` not newly draining, no life
  takes the datagram's position, so `owned_once` holds with `j`'s `Reset` there.
- `exact::moved_next`: `Unit::Told` pushes `Act::Reset { at: old.hist.len() - 1 }` to the life of `j`, if `j`'s connection then drains
  (`exact::reset_now(conn_in(old, j), new.slots[j].q, d)`), and gives it the position (`owner`). No other unit changes.

Why a unit of its own, not two slots in `Datagram`: every lemma on `dispatch_ok`'s arms says the other slots stand (`units_frame(.., Some(c))`);
`Told` is a one-slot unit with no history, the shape `Timer` and `Pump` have.

## What quic must say

    fn packets_taken(&self) -> (n: u64)          // QuicServerApi, through H3ServerApi and ConnApi
        ensures n == self.view().v_conn_spec().rx_log.len() (mod 2^64, or saturating with the premise in wf)

A counter beside `rx_log`, advanced where `on_datagram_b` sets it (`conn/rx.rs`, `rx_log = Ghost(l)`), and in `conn_inv`.

## Shell

`units_g::dgram`: after `existing(b, ..)`, `tell(j, d, from, now)` when `told_pair` gives `(b, j)` and `packets_taken` of `b` is unchanged and `b` did
not start draining. It is `reset`'s body without the receipt. The token lookup is one fn on each side: `told_token::token_owner` (spec) and
`CidTable::token_owner(d)` (exec), the first owner; a table keyed by (address, token, connection) replaces the two bodies.
`UnitOut.2` then holds two views: the datagram's and the told one's.

## Left out

`b` only *refuses* a packet of the datagram (`Act::Refused`): `takes` counts it, so `j`'s `Reset` cannot be there. It stays in `reset_corner`, by name:
`names_no_other(h, ls, at, j) || (b refused a packet at at)`.

## Order of work

1. quic `packets_taken` with its clause (quic, quictls, h3s API). 2. `Unit::Told`, `unit_step`, `unit_turn`, `run_ok`; every `match` on `Unit` in the
shell (about 118 files name it; most arms are `Timer`'s). 3. `moved_next` and the ledger's lemmas. 4. Exec, `server_ok_run`'s proof.
5. `resets_left::reset_corner` shrinks; the test `respond_g::a_reset_behind_another_connections_id_is_heard` loses its `#[ignore]`.

## Step 1, state (2026-12-29)

Done in quic, verified on five seeds by module (and quick.sh quic once, before the two lemmas):

- `RecvPns` counts the packet numbers it processed; `Connection::packets_taken(k)` returns it. This replaces the single
  `packets_taken() == rx_log.len()` of the sketch above: the receive loop's contract is untouched.
- (A lemma of `conn_rx_logged` over one step was here and is gone: `quictls::told_marks` takes the count from
  `RecvPns::lemma_taken` directly.)

Not done, and next:

- quictls gives the shell only its own log (`qs_taken::rx_logged`), not `conn_rx_logged` of each pass. It needs one more clause,
  composed over the passes of `QuicServerG::receive`: the log moved ==> `quic::rfc_conn::taken_new(o.h3s.conn, n.h3s.conn)`,
  and the numbers only grow (`taken_within`). The other way (the log stood ==> the counts are equal) follows from `recs_told`.
- The query through `ConnApi`, `H3ServerApi`, `QuicServerApi`.
- Then `Unit::Told`, `moved_next` and the dispatch, as above. No shell file is changed yet, and `reset_corner` is as it was.

## Step 2, state (2026-12-29)

- The query is `taken_mark` (`quic::taken_mark`, through `ConnApi`, `H3ServerApi`, `QuicServerApi`), not two counts: `mark_stood` also
  says that `b` did not start draining, and did not leave `Open` for anything but the AEAD limit.
- `Unit::Told { c, d, from, now }`, its `unit_step` and `unit_turn`, and `run_ok` (`told_token::all_follow`) are in. A `Told` follows its
  datagram unit with only `Slot` units between.
- The `Reset` act of a `Told` is not of `moved_next`: a `Reset` is what the end of a unit says of a connection (`exact::said_acts`), so
  `exact::taken_up` gives a `Told` the datagram that the history ends in.

Found in doing it, and changed from the sketch above:

- **A datagram `b` kept.** `b` may take nothing of a datagram and keep it for later (handshake not complete), then open it in a `Pump`.
  So `tell_due` asks that `b` keeps none (`stash is None`); the exec needs a query for that.
- **`owner` stays `b`'s.** The position of the datagram stays with `b`, whose amplification count has its bytes, so
  `client_reset::reset_held` cannot ask that `j` own it. It has to say instead that no other life takes it, and that whoever owns it keeps
  no datagram from before it: an invariant over the run.
- **`Told` is a call of its own.** `on_datagram` keeps its ensures (one slot). The dispatch hands the server a note, and the server calls
  a second method for `j`.
- **Completeness.** `reset_seen` needs the run to say too that each due datagram IS followed by its `Told`; `all_follow` says only
  the converse.

Done since:

- quictls's clause is `told_marks::lemma_receive_marks`: a mark that stood means no `Got` and no `Bad` was logged. A mark that did not
  stand may also come of a close with nothing logged (`told_marks::silent_close`); the server then tells nobody.
- `tell_due` also asks that `b` is left with its own invariant (`qs_inv`, `conn_inv`), which the glue keeps.
- The ledger's invariant is `client_reset::apart`: no other life takes a reset's datagram (`others_leave`), and another life that was
  given it keeps none from before it (`none_kept`). When a `Told` comes no life takes its datagram yet (`told_clean::clean`).

Left: the exec, the completeness conjunct and `reset_corner`.

## Step 3, wiring the server: what the budgets say (2026-12-29)

Done since step 2: the connection told drains and sends nothing after it (`told_token::silent`), so the
turn can poll it once more for `flushed` and no byte goes. Not done: `server::datagram_step` does not call `on_told` yet.

The turn must, beside the datagram's own unit: tell `j`, poll `j`'s transmit (else `flushed` is false at the turn's end), and keep
`timer_kept` without its `others_kept` half for `j`. Two bounds do not hold it:

- **Time.** `on_told` asks `x_q(.. + QS_EVENTS_CAP + B_PUMP)`, which beside the datagram's is over the datagram's share. It fits if
  `j` holds no stream events (then `x_q(B_PUMP)`): check that in `owner_to_tell`, and get it at the run from `used::all_pumped`.
- **Memory.** `on_reset_candidate` pumps HTTP/3 (`m_h3s_pump`, 103 MB) and `told` runs the shell's tail (`m_tail`, 9.8 MB).
  `m_datagram(d) - m_receive(d) - m_tail()` is 707,344. So either `TURN_MEM` rises from 951,248,197 by about 121 MB, to just under
  1 GiB (a looser `master::peak_ok`: the owner's call), or `j` gets a path of its own with no pump and no tail (quictls: the
  connection's step alone, which the pump's relation allows for a draining connection with no events; shell: a tail for a slot that
  sends nothing). Whether that fits the 707,344 is not checked.

`docs/wip/told-wiring-budgets.patch` holds the unfinished first try (does not verify): `x_datagram` with room for `j`, and the
transmit of a silent connection for a small budget (`x_silent`), which either way can use.

## Step 4, state (2026-12-30): wired

The server calls `on_told` (`server::datagram_step`, `told_half`) and `a_reset_behind_another_connections_id_is_heard` runs. It took the
second way of "Step 3": `TURN_MEM` and `x_turn` are as they were, and `j` has a path of its own (`on_reset_quiet`, no HTTP/3 pump; then a
silent transmit), within the 707,344 (`mem_ask::lemma_m_told_room`). `docs/wip/told-wiring-budgets.patch` is superseded. The server tells
`j` only if it also holds no stream events and nothing waits in its queue (`units_g::dgram`, `owner_to_tell`).

Open: the run says that each `Told` follows its datagram (`told_token::all_follow`), not that each due datagram is followed by one. So
`resets_left::reset_corner` is as wide as before and `assembly::resets_answered` stays a premise. The missing proof has to meet each
condition of `tell_due` and of `owner_to_tell` or name it in `reset_corner`; `j`'s empty events and queue need an invariant between
turns. A datagram that `b` keeps and opens later has no act to say so yet. `Act::Refused` stays in the corner by name.

## Step 5: the run says both ways, and the premise narrows (cl-toldrun)

Run: `told_token::all_told`: each datagram unit that leaves a connection due (`left_due`) is followed, with only `Slot` units between, by its
`Told` (`told_follows_at`, which also says that the `Told` reset the connection). The server carries it through the units, the turn and the
run (`Server`'s invariant). `left_due` is `tell_due` without `qs_inv`/`conn_inv` of the datagram's connection after its unit, which the run
says of no view; the exec has them.

Join: `own_reset::all_behind_heard` (in `story::accounted_by`): a reset-token datagram that names another connection than the token's
own is heard by that connection (`own_heard`) unless it was given to another life too (`given_to_another`, the client's fault, §10.3.1) or
`own_reset::told_left`. So `assembly::resets_answered` asks only of `resets_left::reset_corner` (the datagrams whose first ID names another
connection) where `told_left` holds too. The premise is strictly weaker than before.

What `told_left` leaves out (`own_reset::left_at`): the token's first owner is another connection than the named one, and the server does not tell it,
because
- the named connection processed or refused a packet of the datagram, began to drain or close (`took_none` fails), or is gone after its unit;
- it keeps the datagram for later (D13's stash), so a later `Pump` may open it;
- the token's connection has not started HTTP/3 and has stream events waiting.

RFC 9000 §10.3.1 lets an endpoint skip the check when a packet of the datagram was processed; quinn and ngtcp2 check the token after the
datagram fails to decrypt, so the first item is what they do too. The other two are deferrals a lawful client does not reach: it sends a
reset for one connection, behind another's ID only by copying.


Checked at 51818da17: the modules changed and those that read their statements, on Z3 seeds 0 to 4, each fn under 8,000,000; `cargo test`. No crate
was run whole on seeds 1 to 4.

Merged with phase-srv-int at 73abe3cd5 and checked at 53bd8a61b: the shell whole on seed 0 (four fns over the cap, then split or cut), the
modules of those four and of the conflicts on seeds 0 to 4, and `cargo test`.

## Emptying `told_left`: where it stands (2026-12-31)

Done:

- The server tells `c` unless `b` took or refused a packet of the datagram or began to drain by it (`told_token::took_none`, read off `receive`'s `shut` and the marks).
  A close of `b`'s own that no packet caused hides nothing (docs/rca/2026-12-31-silent-close-hid-the-reset.md).
- A `b` that keeps a datagram no longer hides it: the glue drops it (`receive`'s `spare`), and what a `b` with no path for the datagram holds is not counted
  (`theorem::shut_out`).
- `c` not started with stream events waiting cannot be: a connection that looks for a token is complete and has started.
- `b` processed or refused a packet: no premise is needed (`own_reset::lemma_behind_took`; the statement's `opened_by_one`).

- `b` is still there after its unit (`theorem::dispatch_ok` of `Existing`: the table names only slots there are).
- `b` began to drain and processed no packet: then it was given the token too (`given_to_another`), for such a drain follows only a token it looked for on
  the datagram's path (`quictls::resets::lemma_receive_token`, `own_reset::lemma_drained_takes`). For a closing `b` this needed quic to say that a connection
  not open keeps its peer's IDs (`conn_frames_judged`).

Left (`own_reset::left_at`, row reset-told-left): `b` refuses with KEY_UPDATE_ERROR. It needs a change of the server, which does not tell `c` then: `receive`'s
`shut` false for that close where no packet was processed, `took_none` to allow that `Bad` entry, and that the refusal leaves the packet numbers received as
they were (a clause of `quic::conn::frame_stop::packets_from`'s close by error).

## `told_left` is empty (cl-toldrun, 2026-12-31)

The last case is closed (docs/rca/2026-12-31-key-update-refusal-hid-the-reset.md). `told_token::took_none` is "the log gained no entry that the life keeps, and the
connection did not begin to drain"; the gate passes a KEY_UPDATE_ERROR of this datagram that counted no packet number (`TakenMark::update`). `own_reset::lemma_none_left`
says that no unit leaves a connection that took nothing without telling the token's one, so `own_reset::all_behind_heard` has no exception and
`assembly::resets_answered` is deleted: `received_ok`'s `reset_seen` is proved of every datagram.

Choice: RFC 9000 §10.3.1 lets the check be skipped only where "any packet from a datagram is successfully processed". A packet refused for a key update is not, though it
authenticated, so the check is made. quinn compares the token only where decryption fails, and so would not reset `c`; our reading is the stricter one, and no lawful
client can tell (the datagram needs a forged AEAD tag).
