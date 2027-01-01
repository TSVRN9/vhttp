# A due timer issued no connection ID though its own part of the pool was fresh

**What.** `UnitsG::on_timer` gave its timer unit IDs only when the whole turn's draw (`draw`, twelve ranges and twelve
spares) succeeded. The unit takes the first part's four ranges alone. With those four fresh and the draw out of spares,
the ID owed (RFC 9000 §5.1.1, a SHOULD) was not issued and the redraw was put off. Found on porting cl-joinlives, whose
step relation asks the timer unit for a fresh part.

**Effect.** Only on a draw with more than twelve bad 8-byte candidates, which a working random source does not give.

**Cause.** `on_timer` judged the unit's input by a wider predicate (`fresh_pool`) than the unit reads; `on_timer_of`
judged it by `part_new`.

**Class.** Both callers of `timer_unit` now pass `part_new` of the pool they hand it, so `ids` is `part_fresh` at every
timer unit. Test: `a_timer_with_a_fresh_part_issues_the_id_owed`.
