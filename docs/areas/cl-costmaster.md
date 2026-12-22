# Area: clause G on the TLS side (cl-costmaster)

End state: every call the shell makes into TLS ends and costs O(d + log n), d the bytes the call was given or produced
and n the size of the state it touches; the shipped server's theorem says so, and no work can escape the charge.

With: cl-costcid (quic, h3, shell), cl-mirarea (the analyser's model), cl-live (the master theorem's statement).

## The statement

Read off what `Server::turn` ensures; each layer's bound sits inside the next:

| Layer | Spec fn | Where |
|---|---|---|
| turn | `x_turn(turn_in, turn_sent, size)` | `crates/shell/src/theorem.rs` |
| connection | `x_qs_bytes`, `x_qs_call`, `x_qs_accept`, `x_qs_pump`, `x_qs_respond`, `x_qs_body` | `crates/quictls/src/api.rs` |
| TLS | `x_tls_on_crypto(d)` and the other `x_tls_*` | `crates/tls/src/api.rs` |

`x_turn(d, k, n) = c_turn_byte * (d + 1) + c_turn_dgram * k + c_turn_unit + c_turn_level * (log2 n + 1)`: `d` the bytes
received, `k` the datagrams sent, `n` the slots and the trees' caps. MC-7 (docs/rca/2026-12-22-turn-constant.md) brought it here:

| Term | Before | Now | What is left in it |
|---|---|---|---|
| fixed | 1.4e17 | 4.7e9 | a pump of the backlog, TLS's two flights (1.1e8: two P-256 multiplications and a signature each) |
| a datagram sent | in the fixed term | 1.7e8 | one connection call and its copies |
| a byte received | 2^25 and more | 2.3e6 | what each layer adds to quic's 18,004 |

Constants only go down.

## What makes a charge inescapable

The bound counts ticks, so it says nothing about work no tick pays. Three parts close that, all proved:

1. Verus: a callee that costs takes the Budget, and a loop decreases it. A loop that spends nothing does not terminate.
2. ctmir's `paid_loops`: in every body that takes the Budget, each cycle and each recursion ticks, and each callee that can loop
   takes the Budget or is listed with its reason (`tools/ct-driver/counted-budget.txt`). It reads every budgeted body.
3. ctmir's `cost_rel_mir`: a budgeted fn's MIR steps are at most `k1 * ticks + k0`. `budget_cover` refuses a dump with a
   budgeted body that is no root, the binary's included. A `none` line in `tools/ct-driver/expected-budget.txt` or
   `expected-budget-inst.txt` is a fn this part does not reach; the top one is `Server::turn` in `os-bin`.

Units: one per byte or slot read, copied or wiped; one per flat buffer freed; one per slot whose drop does work.

## Uncharged on the TLS side

Done: quictls's key wipes, its walks over the event list, and the events' drops (a `Secrets` event wipes 64 bytes).
`Rand`'s wipe is charged by the shell that draws it. tls's key schedule returns its work and its callers assert it.
Left: `accept`'s parse of the first DCID, and tls's own wipes and drops (`wipe_kx_b`, `KeyPhase`), each to be read against its
tick. Drops in general are carryover sc-budget-drops.

## Order

1. The per-byte rate, with cl-costcid.
2. The uncharged list, then sc-budget-drops.
3. The `none` lines of tls and quictls: rewrite what needs no model (`Option::is_some`, tuple constants, `<[u8; 96]>::as_slice`);
   the rest is cl-mirarea's (std bodies, `Box`). quic, quictls, h3 and shell encoded, so the binary's dump holds every body.
4. ct-check's comparison with the pins moved into `ctmir::claim` (sc-budget-unticked (4)).

## In progress (2026-12-22, not ready: no prepush yet)

- quic, crypto, tls and loader are cl-costcid's, whole. Its b23a7c95 did the quic sweep on its own and further than ours (the
  unbudgeted twins deleted, buffers that refuse an unpaid drop, `List`, the slab), so our quic sweep is dropped for it. Kept
  from here: h3's refills, the constructors that pay their fill, `paid_loops`, `paid_drops`.
- `paid_loops` and `paid_drops` on the merged dump: quictls clean; h3 and the shell down to byteq's helpers and
  `authority_covered`; quic about 170 lines, sent to cl-costcid. `ctmir::cost_ctl` (its whole-program check) may replace both:
  one of the two stays.
- To do before `Ready:`: the os-bin dump on the rules; `expected-budget*.txt`, `expected-steps.txt`, the selftest vectors;
  `scripts/ct-check.sh` past `claim`; carryover `sc-budget-unticked`; a fresh reviewer; `scripts/prepush.sh`.
- Merges ahead. cl-mirarea (f5f3c2f3): keep its `ByteQueue::with_slots_b` over our `new_b`; `paid_drops` must read the raw dump,
  not the unboxed one. Recheck on the merged tree, and pay what is left of: `RouteTable::lookup`, `RetryKey::{check, decide,
  retry}`, `Connection::path_state`, `Recovery::on_discard`, `initial_keys_b`, `flight_{kx,mid,sig,tail,end}_b`; then add
  `translate-crate core`, `alloc` and `vstd`. When cl-costcid lowers `x_conn_tx`, `c_open_byte` and `c_protect_*`, lower
  `c_qs_tx`, `c_qs_pump` and `c_turn_dgram` here.
