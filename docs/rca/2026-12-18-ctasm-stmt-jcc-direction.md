# CT-ASM statement: a `Jcc` whose target is its fall-through leaked nothing

## Defect

`sem::step` observed a branch's direction only through the next `Pc`. For `je .+2` both directions reach the same
`Pc`, so `ct_asm` held for a branch on a secret, although the branch predictor records the direction and
mispredicts on it. Today's judge rejected such a branch anyway (its `Jcc` rule wants a public condition), so no shipped
root was affected, but a judge refinement could have accepted it with every proof intact.
CTASM-ATTACK found it (`tests/attack.rs`).

## How it escaped

The statement (`sem`, `theorem`) was reviewed against the semantics it transcribes, never adversarially: no one asked
what a hostile program could do and still meet it.

## Class

Leakage of an event that the observation model encodes only indirectly (through a later `Pc` or address), where the
indirect encoding collapses for some operands.

## Catch

- `sem_data::data_operands` gives `Jcc` its direction (`jcc_dir`), which `step` leaks as the non-DOIT `Vt`. Two runs
  that branch differently now differ at that step, whatever the targets.
- The proof obligation: `sound_ctl::lemma_jcc_step_ctl` states the events with the direction, and `lemma_two_jcc_ctl`
  must show both runs take the same one (`lemma_cond_eq_ctl`).
- `tests/attack.rs::jcc_to_fallthrough_rejected` keeps the fixture.
- The class: design §5.4's leakage list now names the direction as a `Jcc`'s data operand. A future transfer form
  must state its direction the same way.
