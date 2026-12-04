//! HTTP/3 (RFC 9114) and QPACK (RFC 9204): error codes, the frame codec, the QPACK codecs, the
//! verified stream machines and the server connection (`conn`).
//! Every `Err(code)` from the 2a codecs is a connection-level code; the HTTP/3 layer classifies it.
pub mod codes;
pub mod api;
pub mod api_spec;
pub mod conn;
pub mod legacy_conn;
pub mod frame;
pub mod head;
pub mod head_dec;
pub mod limits;
pub mod message;
pub mod qpack;
pub mod req_fold;
pub mod req_spec;
pub mod req_steps;
pub mod req_stream;
pub mod req_machine;
pub mod request;
pub mod settings_machine;
pub mod uni;
pub mod uni_tok;
