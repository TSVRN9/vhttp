# Area: clause G on the TLS side (cl-costmaster)

End state: every call the shell makes into TLS ends and costs O(d + log n), d the bytes the call was given or produced
and n the size of the state it touches; the shipped server's theorem says so, and no work can escape the charge.

With: cl-costcid (quic, h3, shell), cl-mirarea (the analyser's model), cl-live (the master theorem's statement).

## The statement

Read off what `Server::turn` ensures; each layer's bound sits inside the next:

| Layer | Spec fn | Where |
|---|---|---|
| turn | `x_turn(turn_in, turn_sent, size)` | `crates/shell/src/theorem.rs` |
| start-up, once | `x_boot(args, files)`: linear in them, quadratic in the key file (its RSA key and primality certificate are checked) | `crates/shell/src/server.rs` |
| connection | `x_qs_bytes`, `x_qs_call`, `x_qs_accept`, `x_qs_pump`, `x_qs_respond`, `x_qs_body` | `crates/quictls/src/api.rs` |
| TLS | `x_tls_on_crypto(level, d)` and the other `x_tls_*` | `crates/tls/src/api.rs` |

`x_turn(d, k, n) = c_turn_byte * (d + 1) + c_turn_dgram * k + c_turn_unit + c_turn_level * (log2 n + 1)`: `d` the bytes
received, `k` the datagrams sent, `n` the connections held (what a connection holds enters at its cap, in the constants:
carryover cost-n-slots). MC-7 (docs/rca/2026-12-22-turn-constant.md) brought it here:

| Term | Before | Now | What is left in it |
|---|---|---|---|
| fixed | 1.4e17 | 2.8e9 | a pump of the backlog (1.6e9 of it the events of a kept 1500-byte datagram), TLS's one flight (1.1e8: two P-256 multiplications and a signature) |
| a datagram sent | in the fixed term | 1.7e7 | one connection call, its three packets at most and their copies |
| a byte received | 2^25 and more | 2.3e6 | an event a byte: a STREAM frame's fixed cost in h3 (2^20) charged to each byte, twice (quic's own rate is 18,004) |

Constants only go down.

## What makes a charge inescapable

The bound counts ticks, so it says nothing about work no tick pays. Three parts close that, all proved:

1. Verus: a callee that costs takes the Budget, and a loop decreases it. A loop that spends nothing does not terminate.
2. ctmir's `cost_ctl` (cl-costcid's): over the shipped binary's MIR, from what the program calls on the server each turn,
   steps <= 30000 * ticks + K0. A loop, a recursion or a drop no tick pays is refused in every body reached.
3. ctmir's `cost_rel_mir`: a budgeted fn's MIR steps are at most `k1 * ticks + k0`. `budget_cover` refuses a dump with a
   budgeted body that is no root, the binary's included. A `none` line in `tools/ct-driver/expected-budget.txt` or
   `expected-budget-inst.txt` is a fn this part does not reach; the top one is `Server::turn` in `os-bin`.

Units: one per byte or slot read, copied or wiped; one per flat buffer freed; one per slot whose drop does work.

## Uncharged

Drops: none left in the turn. Every owner of values frees them on the Budget, and `cost_ctl` refuses any other
(docs/rca/2026-12-22-owned-slots-leak.md; shell respond_g's three `.._give_their_memory_back` tests).
Start-up: a run of `cost_ctl` from `Server::boot`; four drops of emptied lists are still open there (sc-boot-empty-drops).
Copies and fills of a length inside the standard library: the `open` rows of `tools/ct-driver/cost-rows.txt`
(cat-C15-semantic-cost, cl-costcid's).

## Order

0. The four open drops of start-up, then `host::program` as the root.
1. The per-byte rate: weigh an event by its frame, not by each byte (at the 64 KiB cap the rate still admits 35 * d^2).
2. The steps a tick stands for: 30000 now (1000000 before). What holds it above 5000 is listed by running `ct-front ctl` with a
   lower `bound`: each is a round, or a stretch between two ticks, that wants a tick of its own.
3. The `none` lines of tls and quictls: rewrite what needs no model (`Option::is_some`, tuple constants, `<[u8; 96]>::as_slice`);
   the rest is cl-mirarea's (std bodies, `Box`). quic, quictls, h3 and shell encoded, so the binary's dump holds every body.
4. ct-check's comparison with the pins moved into `ctmir::claim` (sc-budget-unticked (4)).

## In progress (2026-12-22, not ready: no prepush yet)

- To do before `Ready:`: `expected-budget*.txt`, `expected-steps.txt`, the selftest vectors;
  `scripts/ct-check.sh` past `claim`; a fresh reviewer; `scripts/prepush.sh`.
- Merges ahead: cl-mirarea (`Vec::set` at any type, `vstd::unreached`), then `translate-crate core`, `alloc` and `vstd`.
