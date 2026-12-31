# cl-shutrest: the arms of `gone_excused` at one client address

Takes over from cl-shutwords. The table of the histories is in `cl-goneshut.md`; this note says which of its rows left "left".

## A datagram of ours after the packet: the first turn, and a client the server did not wait for

The row "the datagram sent in the connection's first turn, before any clock read; or the client having sent more, no wait after its last
datagram" is proved: `gone_probed::closed_probed` no longer asks a clock read before the datagram (`probed_at`), and its may-close arm takes
also a client of whose bytes at the last clock read there are no more than `u64::MAX / 4` (`counted_from`), whatever it sent after the packet
and whether or not the server waited (`gone_probed_room`). The first turn needed no clock read: a slot born with a unit is closed by no
later one without a packet (`gone_kept::lemma_born_mute`). For the client that sent more, the first clock read at or past the end of the
period is taken (`gone_past::read_of`): the connection was not Closed there, so it was held back at that view or an earlier one.

Left of the row: a client of more than `u64::MAX / 4` bytes, which `closed_past` also leaves.

**Checked**: `quick.sh` on `shell/{gone_probed,gone_probed_room,gone_idle,gone_brought,gone_past}`, seeds 0 to 4; `cargo test --workspace`,
`cargo check --all-targets`; the text gates of `prepush.sh` but `carryovers` (fails on docs/roadmap.md, the merge's) and `requirements`' history
walk (the clone is shallow). Not run: a whole crate, ct-check, `mutants`.
