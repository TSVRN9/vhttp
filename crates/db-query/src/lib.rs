//! The query layer of the verified database: a SQL subset over an abstract ordered map (docs/db/query/interface.md).
pub mod agg;
pub mod ast;
pub mod bind;
pub mod codec;
pub mod eval;
pub mod grammar;
pub mod lex;
pub mod map;
pub mod parse_expr;
pub mod parse_stmt;
pub mod refmap;
pub mod schema;
pub mod sem;
pub mod sort;
pub mod stage;
pub mod syn;
pub mod val;
