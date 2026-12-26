# cl-redteam: the master theorem read by someone who wants to get past it

What was asked of each clause of `crates/shell/src/master.rs`: which lawful server fails it, and which bad one meets it. Fixed in the text, with a critic each:

| Finding | Kind | The clause now | Refused by |
|---|---|---|---|
| MM-164 64 Initials from forged addresses excuse refusing everyone else | too weak | `crowded` asks that all but 8 of those in the way were `shown` | `critic::begun::lemma_crowded_by_strangers_rejects`, `lemma_one_initial_rejects` |
| MM-165 no idle timeout, or an endless one | too weak | `params_ok`: at most `idle_most()`, ten minutes | `critic::begun::lemma_never_idle_rejects` |
| MM-166 the bytes of connections that have ended | too weak | `held_for`: no more connections counted than lives not over | `critic::peak::lemma_bytes_of_the_dead_rejects` |

RCA: docs/rca/2026-12-26-crowded-by-strangers.md. What is now stricter than an RFC is in the list of docs/master-theorem.md.

Left open: `mm-shown-failed` (a TLS failure counts as shown), `mm-slow-handshake` (no clause that a handshake past its deadline is given up).

Entry points: `Server::turn`, `part` and `stop` have no `requires`; those of `boot` are met by `serve_keyed` (host.rs), as read.
