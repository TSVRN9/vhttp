# `turned_away` could be true of any request: the GOAWAYs sent were a `choose` with no witness

## What

`master::turned_away` ("a GOAWAY we sent says request `id` is not processed") read the identifiers from
`goaways_in(l, n)`: a `choose` of the GOAWAYs in the first `n` bytes of our control stream. When fewer bytes than the
SETTINGS preamble were sent, no sequence satisfies it, and Verus's `choose` is then an arbitrary value. So the statement
allowed `turned_away` to hold of any request before the control stream went out: it excused `Duty::Reply` and demanded a
`Duty::Reset` there, both by a value nothing fixes. The choice also did not ask for varints, and the bytes of a number no
varint holds are those of 0, so a huge "identifier" was a witness for `GOAWAY 0`.

## How found

Lifting `Duty::Reset` for turned-away requests (row owes-lift): a proof from `turned_away` to anything needs the chosen
value to satisfy the predicate, which needs a witness.

## Fix

`goaways_in` is empty unless the empty sequence is a witness (`goaways_by`), asks for varints, and takes the longest.
That a longest one exists is proved (`parted::lemma_goaways_in`). The excuse is narrower, the demand is pinned: no run
that was refused is now accepted.

## Class

A `choose` in a statement, with no proof that its predicate can be met: the spec then says "some value", and an excuse
built on it excuses whatever Z3 likes. Checked every `choose` of `crates/shell/src/master*`: `progress.rs` (the newly
valid address) is under an `exists` in the same fn, `master.rs` (the acts up to a tick) likewise; those in
`master_proof.rs` are proof code. To keep the class closed: write `if exists {choose} else {..}`, and prove a lemma that
unfolds it (skill theorem-clauses).
