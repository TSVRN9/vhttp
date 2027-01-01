//! The scaffold's spec layer for h3 (SC-3, design §9.6, §9.10): the connection's view `SpecH3`, `H3Conn`'s call specs
//! over it, and the step relations `H3Api` (Task 21) ensures. Spec only: no exec fn lives here.
pub mod h3_codes;
pub mod h3_glue;
pub mod h3_heads;
pub mod h3_must;
pub mod h3_own;
pub mod h3_silent;
pub mod h3_limit;
pub mod h3_refused;
pub mod h3_req_ends;
pub mod h3_uni_on;
pub mod h3_spoken;
pub mod h3_unsaid;
pub mod h3_wlen;
pub mod h3_wtgt;
pub mod h3_height;
pub mod h3_step;
pub mod h3_stays;
pub mod h3_verb;
pub mod h3_view;
pub mod h3_vocab;
/// The bytes a call may ask of the allocator.
pub mod mem_ask;
