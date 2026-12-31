# `counts-for.patch`: a change of the statement that waits for the owner

**Not to be applied without the owner's word.** It **loosens** an excuse of the master statement, and the commit that applies it
must say so plainly, and how.

**How it loosens.** `master::progress::set_aside` today asks `m` to account for every ID `c` with `cid_for(h, a, c, x)`. With the
patch it asks that only where `counts_for(h, a, c, x)` too: `c` is empty, or `twice_given`, or went to no address yet, or went to
`x`, or went to some `y` with `one_id(h, a, x, y)` (packets from `x` and from `y` under one Destination Connection ID). An ID that
went only further along a chain of such addresses no longer counts against `x`. So `no_id_for(x)` holds in more runs, and with it
everything that reads it: `unusable`, `revertible`, `last_homed`, `reverts_past`, `path_ok`, `no_path`. `cid_for`, `id_goes`,
`same_id` and `without_id` are unchanged, so what may be sent is unchanged. RFC 9000 §9.5 (quoted at `counts_for`) lets an ID be
kept only for a packet with the same Destination Connection ID from a new address.

**Why.** `crates/quic/tests/shared_id_two_hops.rs`, and item (D) of `../cl-pathact.md`: without it `path_ok` is false of that run.

**Cases** (in the patch, `critic/lawful.rs`): refused still, where `x` is directly joined to a holder
(`lemma_stays_behind_joined_rejects`) and where an ID was never sent (`lemma_stays_behind_unused_rejects`); accepted, where no ID
that may go to `x` counts against it, as in the run (`lemma_moves_past_unjoined_rejects`). The premises of
`lemma_stays_behind_rejects` and `lemma_reverts_past_an_id_rejects` gain `counts_for`. That the run's acts meet the accepted
case is by reading; no lemma is about that run itself.

**Checked with it applied** (on 8abb99943's code). Seed 0, each module by itself: every module of `shell` that names `no_id_for`,
`set_aside`, `unusable`, `revertible`, `last_homed`, `reverts_past`, `no_path` or `path_ok`: `act_ok`, `counted`, `critic::{acts,
clauses, cut, debt, fixed, held, lawful, master_rejects, refusals, rests, silences}`, `gone_told`, `master`, `master::progress`,
`mtu_acts`, `one_road`, `paths_{agree, fresh, heard, packet, pumped, q_ack, resp, unit, valid, walk, win}`, `roads`,
`shut_silent`, `uses_rest`, `waited_lives`, `woven`. Seeds 1-4: `master::progress`, `critic::lawful`. Comment and text gates.
**Not** checked: `shell` whole (the one run of it was killed for memory on this machine, 16 GB), `quictls` (no use of these).
