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

- `order_left`'s `Opened` arm. It still stands for a packet behind the ending one, where the last packet opened had an ACK frame that no act
  follows: the ending packet's own ACK frames, or one of a packet behind it. Where the connection ended for a reason that `ending` has (the
  client's CONNECTION_CLOSE or reset, an error that must close) `may_go_on` holds by `ending`, which `quits_told::turn_told` does not say yet:
  that is the next step. Where it did not (an error the server may close for, a connection ended without a word), `may_go_on` asks `settled`
  and `shuts` allows no `Opened`; whether the server opens such a packet there is not settled. Not checked.
- Copies to merge: `home_end::lemma_heard_shut` is `ending_home::lemma_woven_shut` with `tx` false; `home_end`'s front lemmas are
  `ending_heard`'s private ones with more in their ensures.

## Before merging phase-srv-int

This branch holds the old cl-pathact history (a0c3ac1a5 and its revert 85c42c492). A merge with a side that has phase-cl-pathact's content can
drop pathact's deadline fix without a conflict: compare crates/quic/src/path.rs (`challenge_waits`, `deadline`, `pto_us`) after it.
