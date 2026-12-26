//! The query layer of the verified database: a SQL subset over an abstract ordered map (docs/db/query/interface.md).
#![allow(non_shorthand_field_patterns)] // `verus!` spells out `Struct { mut field }`
pub mod agg;
pub mod adopt;
pub mod alter;
pub mod ast;
pub mod bind;
#[cfg(verus_only)]
pub mod blind;
pub mod cases;
pub mod change;
pub mod checks;
pub mod codec;
#[cfg(verus_only)]
pub mod cost;
pub mod cursor;
pub mod dml;
pub mod each;
pub mod entries;
pub mod eval;
pub mod fall;
pub mod exec;
pub mod fold;
pub mod gather;
pub mod grammar;
pub mod index;
pub mod inplace;
pub mod ixscan;
pub mod layout;
pub mod join;
pub mod lex;
pub mod links;
pub mod map;
pub mod meter;
pub mod nest;
pub mod order;
pub mod outer;
pub mod parse_expr;
pub mod parse_stmt;
pub mod pass;
pub mod pile;
pub mod plan;
pub mod query;
#[cfg(verus_only)]
pub mod reach;
pub mod refmap;
pub mod refs;
pub mod reorder;
pub mod reshape;
pub mod returning;
pub mod scan;
pub mod schema;
pub mod sem;
pub mod slots;
pub mod sort;
pub mod stage;
#[cfg(verus_only)]
pub mod stay;
pub mod store;
pub mod sweep;
#[cfg(verus_only)]
pub mod toll;
pub mod sub;
pub mod syn;
pub mod text;
pub mod ties;
pub mod uniq;
pub mod united;
pub mod upend;
pub mod upsert;
pub mod val;
pub mod values;
pub mod ways;
