# cl-sent3: the order of the acts after a connection is closed

Task: `acts_allowed`, what is left of `act_ok::order_left` of a client that moved (row mm-rec-paths). Started from phase-cl-sent2.

## Done

`order_left` asks nothing of an act that `shut_after::walked_at` says (`acts_left` is given it in place of `order_run::viewed`). No clause
of the statement changed, and no premise was added: the premise asks for less. `walked_at` is `viewed` or one of:
- `shut_sent`: the act is, or follows, a datagram sent when no open connection led the life. Its clock reads and datagrams satisfy `shuts`
  with that close's reason: such a connection takes nothing in and only closes (`quits_told::lemma_unit_still`).
- `told_why`: at a view whose acts come before it, the client's CONNECTION_CLOSE was taken (`may_go_on`, by `ending`), or the connection
  was closing and had sent nothing, and the act is a clock read (`shuts`, with the reason of `shut_ticks::lemma_closing_reason`).
- `idle_since`: since an act that a view shows, nothing was taken in or sent and recovery did nothing. So of the clock read of the datagram
  that closes, its first packet, and of every unit that opens nothing.

`order_run::viewed_at` also takes the act right after a view's acts (`order_done::lemma_done_end`).

## Left

Of `order_left`, of a client that moved: the packets of the datagram that closes after its first (coalesced), and what stands between them.
It needs the walk of `paths_heard` over the history of a datagram whose connection is not open after it (cut before the closing packet,
`woven::cut_ld`); `paths_heard::lemma_dg_of` asks that it stays open.

The address of a datagram that only closes (`window_held`) is left, and rests on the same walk: at an open view the active path is the one
the acts are on (`chal_run::sends_settled`), and nothing says it after the datagram that closed. Of a transmit from an open connection it is
proved for closes too (`sent_aimed::lemma_aim_from`), but no close is expected there, so nothing was taken out of the premise for it.

Persistent congestion of a moved client (`window_held`) was not started. It asks for the converse of `theorem_persistent` (row
mm-persist-all), which docs/areas/cl-sent1.md says is closed for one address on phase-cl-joinlives; that branch is not in this one's base.

The other lemmas near the limit (`paths_heard::lemma_from_unit`, `lemma_dg_no_drop`, `paths_pumped::lemma_pg_of`) were not split: those
modules did not change.

## Checked

act_ok, assembly, critic::premises, host, order_done, order_run, paths_join, quits_told, server, shut_after and shut_ticks in one run per
seed, seeds 0-4. cargo test -p shell and the text gates pass. `scripts/carryovers.sh` is red as on the base (critic/lawful.rs cites the
closed row mm-revert-too-small). No crate was run whole.
