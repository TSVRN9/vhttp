# `turn` read the clock before it waited for a datagram (phase sc, Task 23)

Status: fixed on phase-sc-t23, in the commit that adds this file. Found by review of b055058 before any merge. New class
C24.

- **Defect.**
  - `Server::turn` as first written (b055058) did its work in this order:
    1. read the clock, giving `now`;
    2. recorded a random pool;
    3. picked a unit, and with no due timer and no backlog called `io.recv(rx, deadline)`.
  - That `recv` blocks until a datagram arrives or the earliest deadline passes, and with no timer it blocks
    indefinitely. The datagram that woke it was then dispatched at the `now` read before the wait, which can be
    minutes or hours old.
  - An accepted connection got `started = now`, and its PTO and idle deadlines were computed from that stale `now`. At
    the next turn's clock read, its idle timer was already due. So the first connection after an idle period was
    closed by its own idle timer.
  - Smaller waits skewed send times and RTT samples.
  - quinn and quiche both wait first and then read the clock.
  - Fix: `turn` now waits first (`server::wait`, the only `recv`, called before `observe`). It waits only when nothing
    is held, no timer is due at `last_now`, and there is no backlog. A datagram received is held in `Server::held` and
    dispatched after the clock read: in this turn, or after a timer or backlog step that came due during the wait.
- **Escape.**
  - The model's time is any monotone value (`now = max(last_now, clock)`; `Io` has no ensures, design §5.2 rule 3).
  - No Verus fact relates `now` to the wall clock, so every proof holds for a stale `now` as well as a fresh one.
  - The S7 spike copied the order from §5.3's sketch, which lists the clock first without placing the wait.
- **Class.**
  - New: C24 STALE TIME, a time value carried across a call that can wait.
  - The proofs cannot see this class: it is about the premise "time inside `Io` calls" (TRUSTED.md's premise list),
    not about the model.
- **Catch.**
  - A proof obligation is not possible. Wall-clock freshness has no Verus statement against an ensures-free `Io`, and
    adding an `Io` ensures would add trust.
  - The structural guard now: `recv` is called in one place, `server::wait`, and `turn` calls `wait` before `observe`.
    Its doc comment says why.
  - Proposed, at the cutover (the first `Units` implementation, when `turn` can run): a test with a counting fake
    `Io` that asserts that each turn's `recv` call precedes its `clock` call. Rule 11 forbids wall-clock tests; this
    one counts calls. A test alone does not close the class (rule 9), so the class stays open, owner: the cutover
    (SH-*).
- **Evidence.** The order is visible in `Server::turn` (`wait` then `observe`) and in b055058's `one_unit` (`recv`
  after `observe`).
