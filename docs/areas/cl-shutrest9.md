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

## What the pump case needs

- `woven::whole_one` gives an ending pump no loss recovery acts (`put_all`), though the pump's backlog step, before TLS's, may emit `Counted` and
  `Persist`. `Persist` resets `min_rtt`, which the probe timeout after the packet depends on. So an ending pump has to be woven by the history
  before the kept packet; `quictls::qsg::fed_one::lemma_fed_pump` gives it (`fed_cut`), and the shell uses it nowhere yet.
- Then each proof that reads `ending_heard::cuts_here` as a datagram's needs a pump's case (`home_end`, `home_fired`, `gone_kept`,
  `paths_counted`, `acked_run`, `quits_told` and others), and `gone_first::lemma_unit_first` a pump branch that is not `false`.
- A datagram's own refeed (`receive` takes the kept packet once its TLS step completes the handshake) is `closed_led`'s where a packet of the
  datagram was taken before the call. It falls to `fed_kept` only if none was.

## Checked

At a24c07bf0: the `shell` modules this branch changed and their users (38 modules) in one Verus run per seed (rlimit 4, `--no-cheating`,
`--no-lifetime`), seeds 0 to 4: 916 verified, 0 errors each, dearest `home_end::lemma_stayed_till`, 7.44M. `cargo test -p shell`: 50 passed.
`textgate`, `check-quotes`, `proof-callers`, `exec-callers`, `ask-sites`, `gates-wired`, `stub-gate` pass. Not run: a whole crate, ct-check,
prepush, `carryovers`, `cost-charge`, `deps-gate`, `rfc-quantity`.
