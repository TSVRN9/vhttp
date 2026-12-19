//! CTMIR-ATTACK (adversarial review of the MIR-level CT claim): candidate gaps, one fn each.
//! Dumped by hand into crates/ctmir/tests/data/attack.json, the way scripts/ct-check.sh dumps
//! tools/ct-fixtures (ct-lib.sh `shipped`); crates/ctmir/tests/attack.rs runs the verified
//! pipeline over that dump with manifest.txt. Not built by any gate.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
#![allow(static_mut_refs, unreachable_code, clippy::all)]

pub mod ct {
    pub fn declassify<T>(x: T) -> T {
        x
    }
}

pub mod fx {
    use core::sync::atomic::{AtomicU8, Ordering};

    // ---- terminal paths: a secret decides whether the run returns
    #[ct::secret(k)]
    pub fn atk_if_panic(k: u8) -> u8 {
        if k == 0 {
            panic!()
        }
        1
    }

    #[ct::secret(k, j)]
    pub fn atk_panic_fmt(k: u8, j: u8) -> u8 {
        if k == 0 {
            panic!("{}", j)
        }
        1
    }

    #[ct::secret(k)]
    pub fn atk_unreachable(k: u8) -> u8 {
        if k == 0 {
            unsafe { core::hint::unreachable_unchecked() }
        }
        1
    }

    #[ct::secret(k)]
    pub fn atk_hang(k: u8) -> u8 {
        let mut i = k;
        while i != 0 {
            i = i | 1;
        }
        1
    }

    #[ct::secret(a)]
    #[ct::public(k)]
    pub fn atk_bounds_panic(a: &[u8; 16], k: &[u8; 4]) -> u8 {
        // the index is public, its bound is the public length: control
        a[k.len()]
    }

    // ---- shapes: a secret parameter whose value is all shape
    pub enum Bit {
        Zero,
        One,
    }

    #[ct::secret(b)]
    pub fn atk_secret_enum(b: Bit) -> u8 {
        match b {
            Bit::Zero => 0,
            Bit::One => 1,
        }
    }

    #[ct::secret(o)]
    pub fn atk_secret_option(o: Option<u8>) -> u8 {
        match o {
            Some(x) => x,
            None => 0,
        }
    }

    // the explicit marker: secret, its variant declared public (printed `shape=o`)
    #[ct::secret_shape_public(o)]
    pub fn atk_secret_option_marked(o: Option<u8>) -> u8 {
        match o {
            Some(x) => x,
            None => 0,
        }
    }

    #[ct::secret(k)]
    pub fn atk_secret_len(k: &[u8]) -> u8 {
        if k.len() == 32 { 1 } else { 0 }
    }

    // ---- writable statics
    static mut SM: u8 = 0;
    #[ct::public(x)]
    pub fn atk_static_mut(x: u8) -> u8 {
        if unsafe { SM } == 0 { x } else { 0 }
    }

    static AT: AtomicU8 = AtomicU8::new(0);
    #[ct::public(x)]
    pub fn atk_atomic(x: u8) -> u8 {
        if AT.load(Ordering::Relaxed) == 0 { x } else { 0 }
    }

    thread_local! { static TL: core::cell::Cell<u8> = const { core::cell::Cell::new(0) }; }
    #[ct::public(x)]
    pub fn atk_tls(x: u8) -> u8 {
        if TL.with(|c| c.get()) == 0 { x } else { 0 }
    }

    static IMM: [u8; 4] = [1, 2, 3, 4];
    #[ct::public(x)]
    pub fn atk_static_imm(x: u8) -> u8 {
        if IMM[0] == 1 { x } else { 0 }
    }

    // ---- closures and fn pointers (unit-like in the model)
    #[ct::secret(k)]
    pub fn atk_closure_branch(k: u8) -> u8 {
        let c = || if k == 0 { 1 } else { 2 };
        c()
    }

    #[ct::secret(k)]
    pub fn atk_closure_ok(k: u8) -> u8 {
        let c = |x: u8| x ^ k;
        c(3)
    }

    #[ct::secret(k)]
    pub fn atk_fnptr(k: u8, f: fn(u8) -> u8) -> u8 {
        f(k)
    }

    // ---- operators and intrinsics
    #[ct::secret(k)]
    pub fn atk_cmp(k: u8) -> u8 {
        (k.cmp(&5) as i8) as u8
    }

    #[ct::secret(k, j)]
    pub fn atk_max(k: u8, j: u8) -> u8 {
        k.max(j)
    }

    #[ct::secret(k)]
    pub fn atk_unchecked(k: u8) -> u8 {
        unsafe { k.unchecked_add(200) }
    }

    #[ct::secret(k, x)]
    pub fn atk_rotate(k: u32, x: u32) -> u32 {
        x.rotate_left(k)
    }

    #[ct::secret(k)]
    pub fn atk_lz(k: u32) -> u32 {
        k.leading_zeros()
    }

    #[ct::secret(a, b)]
    pub fn atk_u128_mul(a: u128, b: u128) -> u128 {
        a.wrapping_mul(b)
    }

    // ---- branches whose outcomes look alike
    #[ct::secret(k)]
    pub fn atk_same_target(k: u8) -> u8 {
        match k {
            0 => 1,
            _ => 1,
        }
    }

    // ---- drop glue that branches on a secret
    pub struct S {
        pub k: u8,
    }
    impl Drop for S {
        fn drop(&mut self) {
            if self.k == 0 {
                self.k = 1;
            }
        }
    }
    #[ct::secret(k)]
    pub fn atk_drop(k: u8) -> u8 {
        let _s = S { k };
        1
    }

    // ---- declassify and labels
    #[ct::secret(k)]
    pub fn atk_declass_all(k: &[u8; 16]) -> u8 {
        let d = crate::ct::declassify(*k);
        if d[3] == 0 { 1 } else { 0 }
    }

    #[ct::secret(k)]
    pub fn atk_undeclared(k: u8, key2: u8) -> u8 {
        if key2 == 0 { k } else { 0 }
    }

    // two declassify calls on one source line: one report site
    #[ct::secret(k)]
    pub fn atk_two_declass_one_line(k: &[u8; 16]) -> u8 {
        let a = crate::ct::declassify(k[0]); let b = crate::ct::declassify::<u8>(k[1]);
        if a == 0 { if b == 0 { 1 } else { 2 } } else { 0 }
    }

    // ---- std rows: a secret length through truncate, then a push (capacity is not modelled)
    #[ct::secret(n)]
    #[ct::public(v)]
    pub fn atk_truncate_push(v: &mut Vec<u8>, n: u8) {
        v.truncate((n & 1) as usize);
        v.push(1);
    }
}
