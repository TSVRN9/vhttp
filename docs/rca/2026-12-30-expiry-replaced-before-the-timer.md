# A probe whose time was over is replaced, and never given up (cl-pathact, row mm-path-backoff; 2026-12-30). Open

**Status (2026-12-30)**: ruled: quic's datagram step and its postconditions stay. Fixed in the shell on cl-recpaths (55029c2f7), where a turn serves
the due timer of the work's own connection before its datagram; closed once that is merged here. The other run below (an answer before its
challenge) is covered by cl-recpaths9 (baedb10c8), which reads only answers that count.

- **Defect**: in the server. `Connection::ask_moved` challenges the path the client left anew when the challenge out there is no longer
  waited for (`ask_if(!waits, before, ..)`), which includes one whose time has passed and that no timer has handled. `Paths::start_challenge`
  replaces it: the path gets no `AmpEv::Expired`, so a probe of 1200 bytes on a path validated in small datagrams marks no `mtu_failed`. The
  client turns back and the server goes with it, to a path `master::too_small` says carries no 1200 bytes (RFC 9000 §14.2).
- **Run**: docs/areas/cl-pathact-wip/expiry-replaced-test.patch, `an_expired_challenge_replaced_before_its_timer_is_given_up` (quic
  tests/path_given_up.rs). Fails on this tree with timers not run (active path 1, expected 0); passes with them run.
- **Fix**: not made. Giving the path up at that datagram contradicts postconditions of the datagram step, which hold now only because
  nothing is given up there (see below), and the rule is that none is weakened.
- **Escape**: `a_new_challenge_is_owed_once_the_time_is_over` checks that a new challenge goes, with and without the timers, and nothing of
  what became of the old one. No theorem says that a challenge whose time passed is recorded as given up: `theorem_mtu_failed_rfc9000_14_2`
  and `theorem_expired_rfc9000_8_2_4` speak of the `Expired` events there are.

## What a fix in the datagram step runs into

The new challenge itself must stay: `conn_paths::paths_asked` asks a challenge in time of the path left after every move (§9.3.3). So the old
one has to be given up in the same datagram, and then these no longer hold:

- `conn_paths::paths_stand(final, old)`, an ensures of `ask_moved` and part of `frame_stop`'s relation: giving up a Validated path without
  its MTU sets `mtu_failed` and drops it from the history, so `reaches` and `newest_here` change for that path.
- `path_heard::why_ok` and `path_ev_ok`: no `AmpEv::Expired` in a datagram step (`paths_step(.., PathWhy::Packet, ..)`). The shell's
  `conn_fed` already allows one, dated by the clock; these two are quic's.

Both would need "but for the path left, when its time was over". That is true of the new behaviour and is literally weaker. A fix that keeps
them would record at the datagram that the old probe's time ran out, and have the next timer mark the path: it needs a new `AmpEv`, and
`path_run::theorem_mtu_failed_rfc9000_14_2` (which asks that the challenge given up be the one out) changes its words too. Running due timers
in the server's loop before a datagram would change no statement and prove nothing: the theorem is over every order of units.

## The other run of the row: an answer before its challenge

`master::challenged(h, a, n, x, true)` counts a PATH_RESPONSE wherever it is in the acts. A life that opens a response with 8 bytes `d`, lets
a path to `x` fail, and later draws `d` again for a challenge there has, by the words
`forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)` (`given_up`, `path_failed`), an
answered challenge after `n`: the path is un-failed, while the server, which never takes an answer before its challenge, keeps it failed.
By reading, not run. `answered_in` and `carried_full` order the two since fdde1e7e9; `challenged` does not. A ruling on the statement.
