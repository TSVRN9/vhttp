//! The argument grammar: `--cert VALUE`, `--key VALUE`, each exactly once and in any order, and at most one
//! positional argument (the listen address). A flag with no value (the last argument) and any other argument that
//! starts with `--` are rejected. `cert` and `key` are the indices of the values and `addr` the positional's index,
//! because `files[i]` is the content of the file the i-th argument names (`crates/os/src/lib.rs::inputs`).
use crate::load::der::bytes_eq;
use vstd::prelude::*;

verus! {

pub struct SpecArgs {
    pub cert: int,
    pub key: int,
    pub addr: Option<int>,
}

pub struct Args {
    pub cert: usize,
    pub key: usize,
    pub addr: Option<usize>,
}

impl View for Args {
    type V = SpecArgs;

    open spec fn view(&self) -> SpecArgs {
        SpecArgs {
            cert: self.cert as int,
            key: self.key as int,
            addr: match self.addr {
                Some(i) => Some(i as int),
                None => None,
            },
        }
    }
}

/// `--cert`.
pub open spec fn flag_cert() -> Seq<u8> {
    seq![45u8, 45, 99, 101, 114, 116]
}

/// `--key`.
pub open spec fn flag_key() -> Seq<u8> {
    seq![45u8, 45, 107, 101, 121]
}

/// An argument that starts with `--`.
pub open spec fn dashed(x: Seq<u8>) -> bool {
    x.len() >= 2 && x[0] == 45 && x[1] == 45
}

/// The arguments from `i` on, with the indices found so far.
pub open spec fn spec_args_from(
    a: Seq<Seq<u8>>,
    i: int,
    cert: Option<int>,
    key: Option<int>,
    addr: Option<int>,
) -> Option<SpecArgs>
    decreases a.len() - i,
{
    if i < 0 || i >= a.len() {
        match (cert, key) {
            (Some(c), Some(k)) => Some(SpecArgs { cert: c, key: k, addr }),
            _ => None,
        }
    } else if a[i] == flag_cert() {
        if cert is Some || i + 1 >= a.len() {
            None
        } else {
            spec_args_from(a, i + 2, Some(i + 1), key, addr)
        }
    } else if a[i] == flag_key() {
        if key is Some || i + 1 >= a.len() {
            None
        } else {
            spec_args_from(a, i + 2, cert, Some(i + 1), addr)
        }
    } else if dashed(a[i]) {
        None
    } else if addr is Some {
        None
    } else {
        spec_args_from(a, i + 1, cert, key, Some(i))
    }
}

/// `a` is the arguments after the program name.
pub open spec fn spec_args(a: Seq<Seq<u8>>) -> Option<SpecArgs> {
    spec_args_from(a, 0, None, None, None)
}

proof fn lemma_args_from_in(a: Seq<Seq<u8>>, i: int, cert: Option<int>, key: Option<int>, addr: Option<int>)
    requires
        0 <= i,
        cert matches Some(c) ==> 0 <= c < i && c < a.len(),
        key matches Some(k) ==> 0 <= k < i && k < a.len(),
        cert matches Some(c) ==> key != Some(c),
    ensures
        spec_args_from(a, i, cert, key, addr) matches Some(x) ==> 0 <= x.cert < a.len() && 0 <= x.key < a.len() && x.cert != x.key,
    decreases a.len() - i,
{
    if i < a.len() {
        if a[i] == flag_cert() {
            if cert is None && i + 1 < a.len() {
                lemma_args_from_in(a, i + 2, Some(i + 1), key, addr);
            }
        } else if a[i] == flag_key() {
            if key is None && i + 1 < a.len() {
                lemma_args_from_in(a, i + 2, cert, Some(i + 1), addr);
            }
        } else if !dashed(a[i]) && addr is None {
            lemma_args_from_in(a, i + 1, cert, key, Some(i));
        }
    }
}

/// The two files `spec_args` names are two arguments.
pub proof fn lemma_args_in(a: Seq<Seq<u8>>)
    ensures
        spec_args(a) matches Some(x) ==> 0 <= x.cert < a.len() && 0 <= x.key < a.len() && x.cert != x.key,
{
    lemma_args_from_in(a, 0, None, None, None);
}

/// The operator's files, one for each argument, empty but for the two the arguments name. The program keeps the key file's
/// octets apart from the rest: nothing public is stored beside them (docs/carryovers.tsv sc-ct-taint-sem).
pub open spec fn files_of(args: Seq<Seq<u8>>, cert: Seq<u8>, key: Seq<u8>) -> Seq<Seq<u8>> {
    let a = spec_args(args);
    Seq::new(
        args.len(),
        |i: int| if a matches Some(a) && i == a.cert {
            cert
        } else if a matches Some(a) && i == a.key {
            key
        } else {
            Seq::empty()
        },
    )
}

/// `spec_args`, and the work: at most 12 units per argument (one per argument read, and each flag compare's octets).
pub fn args(a: &[Vec<u8>]) -> (r: (Option<Args>, Ghost<nat>))
    ensures
        r.1@ <= 12 * a@.len(),
        match r.0 {
            None => spec_args(a@.map_values(|v: Vec<u8>| v@)) is None,
            Some(x) => spec_args(a@.map_values(|v: Vec<u8>| v@)) == Some(x@),
        },
{
    let n = a.len();
    let ghost sa = a@.map_values(|v: Vec<u8>| v@);
    let mut cert: Option<usize> = None;
    let mut key: Option<usize> = None;
    let mut addr: Option<usize> = None;
    let mut i: usize = 0;
    let ghost mut work: nat = 0;
    while i < n
        invariant
            n == a@.len(),
            work <= 12 * i,
            i <= n,
            sa == a@.map_values(|v: Vec<u8>| v@),
            spec_args_from(
                sa,
                i as int,
                opt_view(cert),
                opt_view(key),
                opt_view(addr),
            ) == spec_args(sa),
        decreases n - i,
    {
        let x = &a[i];
        let cf: [u8; 6] = [45, 45, 99, 101, 114, 116];
        let kf: [u8; 5] = [45, 45, 107, 101, 121];
        proof {
            assert(sa[i as int] == x@);
            assert(cf@ =~= flag_cert());
            assert(kf@ =~= flag_key());
            assert(x@.subrange(0, x@.len() as int) =~= x@);
        }
        let (is_cert, Ghost(w1)) = bytes_eq(x.as_slice(), 0, x.len(), &cf);
        proof {
            work = work + 1 + w1;
        }
        if is_cert {
            if cert.is_some() || i + 1 >= n {
                return (None, Ghost(work));
            }
            cert = Some(i + 1);
            i += 2;
        } else {
            let (is_key, Ghost(w2)) = bytes_eq(x.as_slice(), 0, x.len(), &kf);
            proof {
                work = work + w2;
            }
            if is_key {
                if key.is_some() || i + 1 >= n {
                    return (None, Ghost(work));
                }
                key = Some(i + 1);
                i += 2;
            } else if x.len() >= 2 && x[0] == 45 && x[1] == 45 {
                return (None, Ghost(work));
            } else if addr.is_some() {
                return (None, Ghost(work));
            } else {
                addr = Some(i);
                i += 1;
            }
        }
    }
    match (cert, key) {
        (Some(c), Some(k)) => (Some(Args { cert: c, key: k, addr }), Ghost(work)),
        _ => (None, Ghost(work)),
    }
}

pub open spec fn opt_view(o: Option<usize>) -> Option<int> {
    match o {
        Some(i) => Some(i as int),
        None => None,
    }
}

} // verus!
