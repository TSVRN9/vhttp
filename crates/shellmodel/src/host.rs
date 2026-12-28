//! The constants, specs and small lemmas of shell's `host` that the modules below it read.
#![allow(unused_imports)]
use byteq::wipe::*;
use vstd::prelude::*;
use crate::io::{OPEN_LEN, RAND_POOL, SEC_LEN};
use crate::sockaddr::*;
use crate::sys::*;
use crate::theorem::{Addr, MAX_RECV};
#[cfg(verus_keep_ghost)]
use crate::wire::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{server_ok, server_ok_run, Ev, SpecConfig, SpecServer, Unit};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::assembly::mastered;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::compose::explained;
#[allow(unused_imports)]
use crate::master::Res;
#[allow(unused_imports)]
use crate::story::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::fair::{asides_apart, asides_few, asks_of, backlog_served, lemma_apart_new, lemma_run_in, placed, run_at, run_in, sched_real, socket_asked, theorem_timers, timers_looked, woven, Run};
#[cfg(verus_keep_ghost)]
use crate::waits::{few_asides, no_wait_over, theorem_few_asides, theorem_waits};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::taken::{datagrams_ok, lemma_datagrams};
use byteq::budget::mint;
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{meter, octets, Live};
use loader::load::args::args;
use loader::load::pem::forget;
use quictls::api_spec::mem_ask::sizes_ok;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::args::{files_of, lemma_args_in, spec_args};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, config_of, spec_listen, tot};
use loader::load::{listen, LoadErr};

verus! {

/// The most bytes of one of the operator's files. The certificate entries hold at most 64 KiB (`tls::config`'s
/// MAX_CERT_CHAIN) and PEM adds a third, so no chain or key the loader accepts comes near it.
pub const MAX_FILE: usize = 0x10_0000;

pub type Strs = Seq<Seq<u8>>;

/// The bytes of `c`, in order.
pub open spec fn joined(c: Strs) -> Seq<u8>
    decreases c.len(),
{
    if c.len() == 0 {
        Seq::empty()
    } else {
        joined(c.drop_last()) + c.last()
    }
}

/// The monotone clock in µs, from 0 to the last but one of `u64` (`Io::clock`).
pub open spec fn micros(s: i64, ns: i64) -> int {
    let us = (if s < 0 { 0 } else { s as int }) * 1_000_000 + (if ns < 0 { 0 } else { ns as int }) / 1000;
    if us >= u64::MAX { u64::MAX - 1 } else { us }
}

/// `l`, then one `getrandom` for each chunk of `got`.
pub open spec fn random_calls(l: Seq<Call>, got: Strs) -> Seq<Call> {
    l + got.map_values(|b: Seq<u8>| Call::Random { got: b })
}

} // verus!
