//! The variable-time table (docs/design/ct-asm.md §5.4, CTASM-R4): `doit(i)` holds when `i` is on Intel's Data
//! Operand Independent Timing list, transcribed with the document's revision cited per row (the DOIT task). An
//! instruction off the list leaks its data operands (`sem::Leak::Vt`), so the judgement rejects it on a secret
//! operand. That the list holds on the CPU (with DOITM set) is premise P-CPU, not this spec. The placeholder
//! calls nothing DOIT: every instruction leaks its operands, the conservative direction.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
use vstd::prelude::*;

verus! {

// SC-STUB: sc-ct-asm
pub open spec fn doit(i: Instr) -> bool { false }

} // verus!
