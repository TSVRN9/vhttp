# cl-resent3: row mm-quits-settled, an `Opened` behind the packet that ended the connection (premise `acts_allowed`)

Takes over cl-resent2 (docs/areas/cl-resent2.md), on phase-srv-int with cl-resent2 and cl-quits merged.

## Done

`act_ok::order_left` assumes something of such an `Opened` only where the last packet opened before it brought an ACK frame
(`quits_told::acked_last`): else `settled` holds by its definition (`lemma_unacked_settled`). Left, so: an Initial ACK ahead of a Handshake
CONNECTION_CLOSE, and the like.

## Left: weave the datagram that ends its connection

A way to it, not yet proved:

- The history is that of the entries before the one that ended it: the `m` of `quictls::api_spec::qs_ran::cut_at`, which
  `qsg::cuts::lemma_ended_by` gives of every call (`log_ran(calm, m, log.take(j), ..)`). So it is the history of an open connection over
  a prefix of the log, and `home_log::Rx` takes it as data.
- `woven::woven(m, addrs, false, o, b, xs)` needs no change: an ACK frame with no step in `m` (those of the ending packet and behind it)
  gets no act.
- Then every clause of the whole lives has to be proved of the acts it adds, as `ending_home.rs` does for the transmit that ends its
  connection (`lemma_ending_split` and its users).
- The ending packet's own ACK frames stay undone in such a life; an `Opened` behind it stays in `order_left`.

## Merge repairs

- `act_ok::sent_left` is `window_left` alone: the merge of cl-resent2 had kept a call of `packet_left`, which that branch removed.
- `gone_first::lemma_run_first` was at 8.84M of the 8M cap on the merged tree; split (`lemma_run_unit`).

Checked, on the merged tree: `scripts/quick.sh` of h3, quictls and quic whole on seed 0; `quick.sh shell` whole on seed 0, whose one failure was
that lemma, and `shell/gone_first` after the split on seeds 0-4; `cargo test -p shell -p quic -p quictls -p h3`; textgate, proof-callers,
exec-callers, check-quotes, duvet, stub-gate and citations. `scripts/carryovers.sh` and `requirements.sh` need history this clone does not have.
