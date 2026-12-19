# CT-ASM statement: a terminal call's arguments were not observed

## Defect

A direct call to a `terminal_paths` entry (`core::panicking::panic_bounds_check`, `core::result::unwrap_failed`, ...)
ended the run with only its `Pc` in the trace (`StepOut::Halt(seq![Pc])`), and the judge accepted every such call
without looking at its arguments. Those std entry points format their arguments and print them: a bounds-check
index in decimal, an error through `Debug`. The time they take depends on the values, and the text reaches stderr.
A root that passed a secret to one was accepted. CTASM-ATTACK reproduced it with a secret `rdi` handed to
`panic_bounds_check`.

## How it escaped

CTASM-R10 was written as "the claim covers each run up to its first terminal call". That treats the call as the end
of observation, but the call is the last step, and its operands go into code the statement never models. No
adversarial review asked what the halting step itself discloses.

## Class

An event that ends observation (a halt or an exit into unmodelled code) while handing data across the boundary. Any
value passed into code outside the model must itself be observed.

## Catch

- `sem::step` halts with `Pc` then `Vt(term_args(s))`: the six psABI argument registers `rdi, rsi, rdx, rcx, r8, r9`.
  The terminal std fns are not in the dumps, so their FnAbi arity is not available, and all six are observed.
- `judge_ctl::post_ctl` passes a terminal call only if those six are public (`term_args_pub`). `sound_ctl` proves
  the two halting traces equal (`lemma_term_args_ctl`). It proves the converse address match too
  (`lemma_term_conv_ctl`), so that no call halts in the statement while the judge treats it as an ordinary call.
- `tests/attack.rs::terminal_args_must_be_public` covers it.
- The class's other boundary is an import call. It already faults (CTASM-R9), so nothing crosses there.

## Not closed here

The registers carry the pointers that `panic_fmt`'s `fmt::Arguments` and `unwrap_failed`'s `&dyn Debug` are passed
as. The values they point to are still not observed. That is reported as open work (see the CTASM-STMT report). It
is not covered by this fix.
