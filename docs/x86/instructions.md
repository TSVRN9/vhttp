# Instructions and our own assembly: the plan of the area

The area: every instruction form of the shipped image, the rules that make compiled code and MIR one term, the runtime's assembly and the calls into it. The checker is `design.md` §8, the simulation `calls.md` §2.

## 1. State

| Piece | State | Where it is shown |
|---|---|---|
| The decoder on every byte of `.text` | the same boundaries and lengths as objdump, 100,999 instructions of the build of 2026-12-22, none different; tested, not proved | `tests/decode_text.rs` |
| Our assembly, `crates/rt/src/{mem,rt,start}.s` | every routine proved on the image's bytes | `mem.rs`, `alloc.rs`, `rt_sys.rs`, `rt_boot.rs`; `tests/image.rs` |
| The calls into it | proved, from the compiler's wrapper on (`runtime.md` §6), and as steps of the simulation (`calls.md` §2.5) | `tests/glue.rs` |
| DIV, `u128` shifts and `*`, double shifts and rotates by CL | proved (`design.md` §8.4) | `tests/tv_div.rs`, `tests/tv_wide.rs` |
| `zeroext` | an obligation of each call, a fact at each entry (`design.md` §7.2) | `tests/tv_zext.rs` |
| Cuts for loops | a producer, not trusted; one cut per loop | `tests/cuts/mod.rs` |

**There is no hand-written crypto assembly in the image.** What ties crypto's machine code to its Verus contracts is a `fn_refines` row of the compiled function and `thm_contract` (`source.md` §2).

## 2. What is left, in this order

1. The walk of E6 calls the checks of `calls.md` §2.5 at a leaf. Until then nothing calls them. Nothing decides `sends_plain` yet, and `leaf_goes` waits for its producer (E4).
2. The 49 loops without cuts are counted on the `fn_refines` rows, over `ctmir::sem`. 17 of them stop at `cold_path`, which has no meaning there and is a no-op in `sem_eff`, so the count says little of the
   simulation. The producer to write is the one for `ef_cut::Stop`, and it needs the walk to propose to. Still open for both: loops with more than one cut, and loops whose invariant is no sum of what arrives.
3. The 11 returns that differ. By hand they were terms that LLVM built in a way no rule covers, or a result area that the code leaves as the psABI does not have it.
4. Three rows stop at the witness call, because `ctmir`'s `lower_const` refuses a constant that is a tuple.
5. Forms still refused (`design.md` §8.1): each is in `core` or in assembly that is proved apart, or no function stops at it first.

## 3. Findings

- `main_ok` has the hypotheses `main_stack`, and `calls6` has `frame_ok` (`runtime.md` §6): they are not in `TRUSTED.md`.
- The theorems on realloc and on the wrappers have no witness that a state meets their hypotheses.
- `x % c == 0` as a rotated product, a 32-bit `%` by 7 in a chain, and a quotient by 30 of a sum do not match a rule of `tv_rule_div`.
