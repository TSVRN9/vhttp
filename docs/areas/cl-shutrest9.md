# cl-shutrest9

Takes over from cl-shutrest8 (`cl-shutrest8.md`). No file under `master/` differs from the base.

## Taken out of the premise, in part

`gone_fed::fed_kept` excused every 1-RTT packet whose last act before it, loss recovery's aside, was bytes for TLS. That took in the usual
packet of a datagram that follows the one completing the handshake in the same clock read. It now asks also that no datagram came in between
the draw of that call of TLS and the packet's datagram (`gone_fed::came_between`), so it holds of a call made in the packet's own turn, or of a
pump before it. `took_far` and `led_last` take the history for this. The clause excuses less: `came_between` is false only where the old
predicate held.

The proof is `gone_first::lemma_unit_fresh`: a datagram's or a pump's calls of TLS are of its own turn's draw, and no datagram is read between
that draw and the one whose packets it takes (`lemma_none_came`).

`gone_held::lemma_held_back` and `gone_lead::lemma_led_kc` are split or freed of a lemma's facts to stay under 8M.

## Still open

`gone_excused` is still not false at one address, and no item of it is gone: `fed_kept` is narrower, not empty.

- The pump's kept 1-RTT packet (RFC 9001 §5.7), which this area was to take out. Still `fed_kept`.
- A shutdown's close with no room, as `cl-shutrest7.md` states it. Not looked into further.

## A pump that ends a connection has loss recovery's acts

`woven::whole_one` gave a pump that ends a connection no recovery acts (`put_all`). It now weaves it, as it does a datagram, by the history
before the packet it took (`woven::weave_ld`, `pump_ld`, from `quictls::qsg::fed_one::fed_cut`): the backlog's step, whose `Counted` and
`Persist` now stand before the packet's act, and then TLS's calls. `gone_spread::spread` no longer says the unit's first act is next to the
life's: nothing read it, and it is false of such a pump. No file under `master/` changed: the accounts admit what a run does, and what a run
does includes these acts already.

## What is left of the pump case

`fed_kept` is still in the premise. With it there, `gone_first::lemma_unit_first` shows that the unit taking a life's last packet is no pump
(`!(u is Pump)`), and `gone_first::lemma_first_woven` rests on that. Taking `fed_kept` out needs a pump's case there, where the claim that
the packet's act stands next to the acts before the unit (`after_first`) is false once the backlog sends again: it has to allow recovery's
acts before it, and `gone_lead` and `early_facts` read it.

What that case has to show, read from the code and not yet tried:

- `gone_first::first_ended` bounds the PTO of the connection after the unit by `ended_for` of the acts before the packet. For a pump these
  have to take in the backlog step's acts (`woven::pump_acts`): `Counted` always, and `Persist`, which resets `min_rtt`, when a lost batch is
  done. Whether the bound holds without them is not known.
- So `counts_seen` is needed at the slot between the backlog step and TLS's calls (`fed_cut`'s `m`), a state no view of the run has. The
  home invariant is proved across a whole unit only.
- `lemma_slot_first`, `lemma_slot_log` and `lemma_slot_pto` are stated over `receive_step`, and each needs a pump's form.
- Where the backlog is empty, torn down or of an old generation (`pump_acts` empty), only the last item is needed.

## Checked

At a24c07bf0 (the narrowed `fed_kept`): the `shell` modules changed and their users (38 modules), seeds 0 to 4, 916 verified, 0 errors each,
dearest `home_end::lemma_stayed_till`, 7.44M.

At 832ac34ba (the pump's acts), rlimit 4, `--no-cheating`, `--no-lifetime`, one Verus run per crate per seed, seeds 0 to 4:

- `shell`, 52 modules (those changed, those that name a changed lemma or spec, and their users found so far): 1919 verified, 0 errors each,
  dearest `gone_lone::lemma_full_est`, 7.77M on seed 4.
- `quictls`, `qsg::fed_one`, `qsg::went`, `qsg::born_rtt`, `api_spec::qs_step` and `qsg`: 1332 verified, 0 errors each. Dearest
  `qsg::fed_one::lemma_pump_taken`, 7.96M on each seed: under 8M with little to spare.

`cargo test -p shell -p quictls` passes. `textgate`, `check-quotes`, `proof-callers`, `exec-callers`, `ask-sites`, `gates-wired`,
`stub-gate` pass. Not run: a whole crate, ct-check, prepush, `carryovers`, `cost-charge`, `deps-gate`, `rfc-quantity`.
