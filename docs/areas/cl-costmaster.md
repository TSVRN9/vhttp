# Area: clause G on the TLS side (cl-costmaster)

End state: every call the shell makes into TLS ends and costs O(d + log n), d the bytes the call was given or produced
and n the size of the state it touches; the shipped server's theorem says so, and no work can escape the charge.

With: cl-costcid (quic, h3, shell), cl-mirarea (the analyser's model), cl-live (the master theorem's statement).

## The statement

No new cost fn. The clause is read off what `Server::turn` already ensures, and each layer's bound sits inside the next:

| Layer | Spec fn | Where |
|---|---|---|
| turn | `x_turn(turn_in, turn_out, size)` | `crates/shell/src/theorem.rs` |
| connection | `x_qs_bytes`, `x_qs_call`, `x_qs_accept`, `x_qs_pump`, `x_qs_respond`, `x_qs_body` | `crates/quictls/src/api.rs` |
| TLS | `x_tls_on_crypto(d)` and the other `x_tls_*` | `crates/tls/src/api.rs` |

Constants only go down.

## What makes a charge inescapable

The bound counts ticks, so it says nothing about work no tick pays. Two halves close that, both proved:

1. Verus: a callee that costs takes the Budget, and a loop decreases it. A loop that spends nothing does not terminate.
2. ctmir's `cost_rel_mir`: a budgeted fn's MIR steps are at most `k1 * ticks + k0`. `budget_cover` refuses a dump with a
   budgeted fn that is no root. A `none` line in `tools/ct-driver/expected-budget.txt` is a fn this half does not reach.

Units: one per byte or slot read, copied or wiped; one per flat buffer freed; one per slot whose drop does work.

## Uncharged on the TLS side (read from the code, 2026-12-22; the list grows as the audit goes on)

- `qsg::keychg::key_events` loops over the event list with no Budget.
- `qsg::events::apply`'s loop decreases `ev.len() - i`, not the Budget; `TlsTp::find` ticks once, before its loop.
- `forget_pair`, `forget_sec`, `PacketKeys::wipe` and the `Drop` of `glue::Rand` and of the TLS key exchange wipe uncharged.
- The buffers `feed`, `pump_refeed` and `stash_keep` free.

## Order

1. Merge `phase-cl-costtls`; pins from a measured `ct-check`.
2. The uncharged list above, callee by callee, inside the present bounds.
3. The `none` lines of tls and quictls: the reason of each, then the construct with the most fns behind it, in ctmir, with a
   proof and no new trusted row. Files agreed with cl-mirarea first.
4. HKDF fns no shipped code calls, deleted.
