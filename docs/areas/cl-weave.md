# cl-weave: row mm-quits-settled, the datagram that ends its connection (premise `acts_allowed`)

Takes over cl-resent3 (docs/areas/cl-resent3.md).

## Done

The whole life of a connection that a datagram ended now has what loss recovery did before the ending packet. So of an Initial ACK ahead of a
Handshake CONNECTION_CLOSE, the ACK's `Acked` and `Lost` acts stand between the two packets and the second one is `settled`. Before,
`acts_allowed` asked `may_go_on` of it with that ACK undone, which no such life meets.

- `woven::whole_one` has an arm for that unit: the acts woven with `cut_ld`, recovery's history up to the ending packet
  (`woven::cut_there`, `cut_history`, `cut_before`).
- `ending_heard`: that history exists for every delivered datagram that ended its connection (`lemma_cut_there`), and the shape of the whole
  life then (`lemma_cuts_shape`).
- Every clause family of the whole lives is proved over it (`home_end::lemma_cut_done` is the front, ruled and settled, and the rest of the
  unit after it).

No statement of the theorem and no excuse changed, and the text of `act_ok::order_left` is as it was.

## Left

- `order_left`'s `Opened` arm. For a datagram unit nothing should be left of it: the server takes no packet behind the one that ended the
  connection (`Connection::on_counted_b` returns on a closing connection, `on_gated_one_b` stops the loop), and `qs_ran::cut_at` has `none_got`
  behind the cut; no server change is needed. A `Pump` unit is not covered: it feeds stashed packets (`qsg::cuts::lemma_cut_stash`), so it can
  take a packet with an ACK frame and then one that ends the connection, and `whole_one` weaves no history for it (read from the code, no
  test). So the arm stays. To remove it: the same arm of `whole_one` for a `Pump` that ends its connection, then `quits_told::turn_told` can be
  false of an `Opened` (`pure_ok`, with "no `Opened` of the unit but its first act behind the front" out of `home_end::lemma_cut_done`).
- Copies to merge: `home_end::lemma_heard_shut` is `ending_home::lemma_woven_shut` with `tx` false; `home_end`'s front lemmas are
  `ending_heard`'s private ones with more in their ensures.

## Before merging phase-srv-int

This branch holds the old cl-pathact history (a0c3ac1a5 and its revert 85c42c492). A merge with a side that has phase-cl-pathact's content can
drop pathact's deadline fix without a conflict: compare crates/quic/src/path.rs (`challenge_waits`, `deadline`, `pto_us`) after it.

## Checked (at d112c1af3)

`scripts/quick.sh` of the changed modules and the users of what changed in them (24 targets), seeds 0-4; `cargo test -p shell -p quic -p quictls
-p h3`; textgate, proof-callers, exec-callers, check-quotes, stub-gate and duvet. Not merged with phase-srv-int: see above.
