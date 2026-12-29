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

## `order_left`'s `Opened` arm is gone

Of a connection that only quits, `act_ok::order_left` now excuses nothing of an `Opened`; the one arm left is the clock read of a connection
that went silent. So every packet a quitting life takes finds all that the last ACK frames decided done. No statement got weaker: an excuse
narrowed.

The last revision of this file said a `Pump` could take a packet with an ACK and then one that ends the connection. **That was wrong.** A
refeed opens the stashed datagram under 1-RTT keys alone, and a short header takes the rest of the datagram: one packet at most
(`qs_taken::one_got`, ensured by `pump_refed`; `qsg::cuts::lemma_pump_one_got`). So no history had to be woven for it.

What `quits_told` now says of an `Opened` behind the packet that shut: it is a 1-RTT packet taken after TLS failed (`late_open`), which
`opened_ok` refutes (a 1-RTT packet is taken only when the handshake is complete, `act_ok::lemma_order_arm`'s premise). The unit that ended
the connection gives one packet opened at most behind the woven front (`lemma_acts_behind`, `lemma_unit_lone`).

## Left

- `order_left`'s `Tick` arm (`went_silent`), one ground now: the datagram that closed and also reset (docs/areas/cl-resent2.md).
- Copies to merge: `home_end::lemma_heard_shut` is `ending_home::lemma_woven_shut` with `tx` false; `home_end`'s front lemmas are
  `ending_heard`'s private ones with more in their ensures.

## Retiring IDs is no excuse of a silent end

`went_silent` lost `told_retire`: of the `Tick` arm it excused every clock read after a packet that retires IDs, whether or not the
connection ended. Such a packet ends a connection only when it has a second path (`conn_stranded`), and a client that stays gives it one
(`gone_home::lemma_one_path`). So `shut_why::gone_for` says at which view the retiring ended it (`went_at`), and `shut_ticks::lemma_view_gone`
refutes that view. No statement got weaker: an excuse narrowed. The ruling asked for in docs/areas/cl-quits.md is not needed.

## Packet numbers used up are no excuse either

`went_silent` lost its count of 2^31 packets (or `pn_end`). A connection that its numbers closed has acts that `master::spent` says so of
(`gone_pn::lemma_dry_open`, proved for `Gone`), so its life is ending; `gone_pn::lemma_spent_later` carries that to each later view and
`lemma_rest_is_spent` to the whole life. `shut_why::gone_for` no longer has `spent_all`: `went_at` names the view that the numbers closed.

## phase-srv-int

Batches 11 (b73046202) and 12 (b460a5db0) are merged into this branch. crates/quic/src/path is as there. Batch 12 put
`shut_ticks::lemma_timer_idle` over the cap (8,026,456); without its second `hide` it is at 16% in dev.

## Checked

On the tree with batch 12: `scripts/quick.sh shell` whole on seed 0; the changed `quictls` modules and their users (29) on
seeds 0 to 4; thirteen `shell` modules (the changed ones and their users) on seeds 1 to 4; the cheap gates and
`cargo test -p shell -p quic -p quictls -p h3`.
For `went_silent` after that: `shell/shut_ticks`, `shut_why` and `act_ok` on seeds 0 to 4, and the cheap gates.
After the numbers ground too: `shell/gone_pn`, `shut_why`, `shut_ticks`, `act_ok`, `gone_home` and `gone_idle` on seeds 0 to 4, and the
cheap gates.
