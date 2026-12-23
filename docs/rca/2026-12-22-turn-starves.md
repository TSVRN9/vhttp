# A due timer took the whole turn, so other connections could wait for ever (phase cl-outsdrop2; 2026-12-22)

Status: fixed on phase-cl-outsdrop2. New class C35. The shape: a loop that picks one of several kinds of work by a fixed order, with no
statement of how long the others wait.

- **Defect.** `Server::turn` did one unit: a due timer's, else the backlog's, else a datagram's. Three waits had no bound:
  1. A backlog that never emptied kept every datagram out (fixed by cl-outsdrop, 400881be: the two alternate).
  2. A timer due on every turn kept both the backlog and the socket out. No proof ruled out such a run; how a peer would bring one about
     was not tried.
  3. The earliest deadline always went first. The turn's work can arm a deadline that is long past (an ACK sets the PTO count to zero, RFC
     9002 section 6.2.1, so the PTO of an old packet is due at once), and that one then went before a timer due earlier in real time.
- **Escape.** T1 to T8 say what each unit may do, never that a unit comes. `woke_ok` says that some due timer is served, not which. The
  RFCs set no such bound, so no requirement was missing from a list; the server's own claim (E6) asked for it and had no theorem.
- **Fix.** A due timer is served first and the turn then does its work as well (`Server::turn`, `halves`). A slot in rotation is looked at
  before the earliest deadline (`Server::timer_at`). The bounds are theorems over the run since boot, in `host::served`: `backlog_served`
  (`2 * i + 2` turns from place `i`), `socket_asked` (2 turns), `timers_looked` (102 turns).
- **Class.** C35 WAIT WITH NO BOUND. It is closed for the turn: each of its three sources of work has its theorem, `Src` lists them, and a
  fourth would have to take its place in `turn_fair`. Three exclusions stand in the statements: a draw with no fresh connection
  IDs and two pools with an ID in common, both read off the drawn bytes; and, for timers, the clock's last value (2^64 - 1 microseconds).
- **Evidence.** `fair::theorem_fair`, `fair::theorem_timers`; `Server::turn` ensures `run_step`, `turn_tied`, `woke_ok`.
