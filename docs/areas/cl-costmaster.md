# Area: clause G on the TLS side (cl-costmaster)

End state: every call the shell makes into TLS ends and costs O(d + log n), d the bytes the call was given or produced
and n the size of the state it touches; the shipped server's theorem says so, and no work can escape the charge.

With: cl-costcid (quic, h3, shell), cl-mirarea (the analyser's model), cl-live (the master theorem's statement).

## The statement

Read off what `Server::turn` ensures; each layer's bound sits inside the next:

| Layer | Spec fn | Where |
|---|---|---|
| turn | `x_turn(turn_in, turn_out, size)` | `crates/shell/src/theorem.rs` |
| connection | `x_qs_bytes`, `x_qs_call`, `x_qs_accept`, `x_qs_pump`, `x_qs_respond`, `x_qs_body` | `crates/quictls/src/api.rs` |
| TLS | `x_tls_on_crypto(d)` and the other `x_tls_*` | `crates/tls/src/api.rs` |

`x_turn` is a constant of 1.4e17 today, and its `d` and `log n` terms are lost in it (finding MC-7). Where it comes from:

| Factor | Why | Needed |
|---|---|---|
| 1026 times the dearest unit | every poll is charged as a backlog unit (2^46) | a poll's own cost, 1.8e11, once per datagram sent |
| 93% of a backlog unit | 1 MiB of held stream events, charged when none is handed on | the bytes handed on |
| 2^25 a byte | a whole h3 call per held byte, then each layer's headroom | what the callees prove; quic's receive proves 18,004 |
| 2.2e8 fixed | TLS's two flights (two P-256 multiplications and a signature each) | this: it is the work |

The shape to reach: `c_byte * d + c_dgram * k + c_level * (log2 n + 1) + c_fixed`, `d` with the held bytes handed to h3, `k`
the datagrams sent, `n` with what the touched connection holds.

Constants only go down.

## What makes a charge inescapable

The bound counts ticks, so it says nothing about work no tick pays. Two halves close that, both proved:

1. Verus: a callee that costs takes the Budget, and a loop decreases it. A loop that spends nothing does not terminate.
2. ctmir's `cost_rel_mir`: a budgeted fn's MIR steps are at most `k1 * ticks + k0`. `budget_cover` refuses a dump with a
   budgeted body that is no root, the binary's included. A `none` line in `tools/ct-driver/expected-budget.txt` or
   `expected-budget-inst.txt` is a fn this half does not reach; the top one is `Server::turn` in `os-bin`.

Units: one per byte or slot read, copied or wiped; one per flat buffer freed; one per slot whose drop does work.

## Uncharged on the TLS side

Done: quictls's key wipes, its walks over the event list, and the events' drops (a `Secrets` event wipes 64 bytes).
Left: the `Drop` of `glue::Rand` (483 bytes, drawn by the shell), `accept`'s parse of the first DCID, and tls's own wipes and
drops (`wipe_kx_b`, `wipe32` in the flight, the schedule), each to be read against its tick.

## Order

1. MC-7: polls at their own cost (shell), the events handed on (quictls), then the per-byte rate (quic's glue, with cl-costcid).
2. The uncharged list.
3. The `none` lines of tls and quictls: rewrite what needs no model (`Option::is_some`, tuple constants, `<[u8; 96]>::as_slice`);
   the rest is cl-mirarea's (std bodies, `Box`). quic, quictls, h3 and shell encoded, so the binary's dump holds every body.
4. ct-check's comparison with the pins moved into `ctmir::claim` (sc-budget-unticked (4)).
