//! Constant-time checker fixtures, built only by `scripts/ct-check.sh` under ct-driver. Every
//! `fx::` fn below except the `helper_*` and `cost_*` ones is a root in `manifest.txt`. Positive
//! controls must get `ok`; each negative control must be rejected with its stated kind (the comment
//! after it) among the reported kinds. `expected.txt` holds the verdicts. The `cost_*` fns are the
//! `cost-root`s of `cost-manifest.txt`, with verdicts in `expected-cost.txt`.
// The `ct` tool, as in crates/crypto/src/lib.rs (the shipped config enables `register_tool` under verus_keep_ghost).
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]

/// The shims at the paths the manifest loader accepts: `<crate>::ct::declassify` and `ct_fixtures::ct::ghost_fallback`.
pub mod ct {
    /// Mapped to `Declassify`.
    pub fn declassify<T>(x: T) -> T {
        x
    }

    /// Mapped to `GhostUnit`: the erased `Ghost(..)` argument shape of vstd's
    /// `Ghost::assume_new_fallback(|| unreachable!())`.
    pub fn ghost_fallback<T>(_f: fn() -> T) {}
}

/// The fixtures. They are not at the crate root, where `ct::secret` would resolve to the `ct`
/// module (E0433).
pub mod fx {
    // ------------------------------------------------------------------ helpers (not roots)

    #[ct::secret(x)]
    pub fn helper_secret(x: u8) -> u8 {
        x ^ 0x5a
    }

    #[ct::secret(x)]
    pub fn helper_chain(x: u8) -> u8 {
        helper_secret(x) ^ 1
    }

    pub fn helper_unlabeled(x: u8) -> u8 {
        x ^ 1
    }

    pub fn helper_mut_unlabeled(buf: &mut [u8; 16]) {
        buf[0] = 1;
    }

    #[ct::secret(buf, k)]
    pub fn helper_update(buf: &mut [u8; 16], k: u8) {
        buf[0] ^= k;
    }

    // ------------------------------------------------------------------ positive controls

    #[ct::secret(bit, a, b)]
    pub fn pos_masked_select(bit: u8, a: u8, b: u8) -> u8 {
        let m = (bit & 1) * 0xff;
        (a & m) | (b & !m)
    }

    #[ct::secret(k)]
    pub fn pos_public_loop_over_secret_array(k: &[u8; 16]) -> u8 {
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < 16 {
            acc ^= k[i];
            i += 1;
        }
        acc
    }

    #[ct::secret(k)]
    pub fn pos_len_of_secret_slice(k: &[u8]) -> usize {
        k.len()
    }

    #[ct::secret(k)]
    pub fn pos_declassified_branch(k: &[u8; 16]) -> u8 {
        if crate::ct::declassify(k[0]) == 7 {
            k[1] ^ 3
        } else {
            k[2] | 5
        }
    }

    #[ct::secret(k)]
    pub fn pos_call_chain(k: &[u8; 16]) -> u8 {
        helper_chain(k[3])
    }

    #[ct::secret(k)]
    pub fn pos_mut_param_update(k: &[u8; 16]) -> u8 {
        let mut buf = [0u8; 16];
        helper_update(&mut buf, k[1]);
        buf[0]
    }

    #[ct::secret(bit, a, b)]
    pub fn pos_u128_mul_mask(bit: u128, a: u128, b: u128) -> u128 {
        let m = (bit & 1) * u128::MAX;
        (a & m) | (b & !m)
    }

    #[ct::secret(k)]
    pub fn pos_ghost_arg(k: &[u8; 16]) -> u8 {
        crate::ct::ghost_fallback(|| 0u8);
        k[0] ^ 1
    }

    /// Labelled by a manifest `label` line instead of an attribute.
    pub fn pos_label_line(k: u8, n: u8) -> u8 {
        k ^ n
    }

    #[ct::public]
    pub fn pos_bare_public(x: u32) -> u32 {
        if x > 3 {
            x ^ 5
        } else {
            x | 9
        }
    }

    // ------------------------------------------------------------------ negative controls

    #[ct::secret(k)]
    pub fn neg_secret_if(k: &[u8; 16]) -> u8 {
        // SecretSwitch
        if k[0] == 7 {
            k[1] ^ 3
        } else {
            k[2] | 5
        }
    }

    #[ct::secret(s)]
    pub fn neg_secret_match(s: u8) -> u8 {
        // SecretSwitch
        match s {
            0 => 11,
            1 => 22,
            5 => 33,
            _ => 44,
        }
    }

    #[ct::secret(k)] #[ct::public(p)]
    pub fn neg_secret_and_and(k: &[u8; 16], p: u8) -> u8 {
        // SecretSwitch (on the rhs of the short circuit)
        if p == 1 && k[0] == 2 {
            p ^ 3
        } else {
            p | 5
        }
    }

    #[ct::secret(k)] #[ct::public(p)]
    pub fn neg_secret_early_return(p: u8, k: u8) -> u8 {
        // SecretSwitch. The secret is the second param but listed first.
        if k == 0 {
            return p ^ 1;
        }
        p | 6
    }

    #[ct::secret(k)]
    pub fn neg_secret_while(k: u8) -> u8 {
        // SecretSwitch
        let mut x = k;
        let mut n = 0u8;
        while x > 0 {
            x >>= 1;
            n += 1;
        }
        n
    }

    #[ct::secret(i)] #[ct::public(t)]
    pub fn neg_secret_index(t: &[u8; 16], i: usize) -> u8 {
        // SecretIndex, and SecretAssert from the bounds check on the same index
        t[i]
    }

    #[ct::secret(d)] #[ct::public(n)]
    pub fn neg_secret_div(n: u32, d: u32) -> u32 {
        // SecretDivOperand, and SecretAssert from the divide-by-zero check
        n / d
    }

    #[ct::secret(x)]
    pub fn neg_secret_rem_u128(x: u128) -> u128 {
        // SecretDivOperand (secret dividend, constant divisor)
        x % 1_000_003
    }

    #[ct::secret(s)] #[ct::public(x)]
    pub fn neg_secret_shift(x: u32, s: u32) -> u32 {
        // SecretShift
        x << s
    }

    #[ct::secret(k)]
    pub fn neg_secret_to_unlabeled_helper(k: &[u8; 16]) -> u8 {
        // ArgLabel
        helper_unlabeled(k[0])
    }

    #[ct::secret(a, b)]
    #[inline(never)]
    fn helper_ctx_mix(a: u8, b: u8) -> u8 {
        (a ^ b) & 0x7f
    }

    #[ct::secret(out, a)]
    #[inline(never)]
    fn helper_ctx_store(out: &mut [u8; 4], a: u8) {
        out[1] = helper_ctx_mix(a, 1);
    }

    #[ct::secret(k)] #[ct::public(x)]
    pub fn pos_context_public_branch(k: u8, x: u8) -> u8 {
        // one helper called on secrets and on public data: each call has its own labels, so the branches are public
        let mut b = [0u8; 4];
        helper_ctx_store(&mut b, x);
        if b[1] == 3 || helper_ctx_mix(x, 5) == 9 { 0 } else { helper_ctx_mix(k, x) }
    }

    #[ct::secret(k)] #[ct::public(x)]
    pub fn neg_context_secret_branch(k: u8, x: u8) -> u8 {
        // SecretSwitch: the public call does not lend its labels to the secret one
        if helper_ctx_mix(x, 5) == 9 { return 0; }
        if helper_ctx_mix(x, k) == 9 { 0 } else { 1 }
    }

    #[ct::secret(k)] #[ct::public(x)]
    pub fn neg_context_mut_raised(k: u8, x: u8) -> u8 {
        // SecretSwitch: a public buffer that a call writes a secret into is secret
        let mut b = [x; 4];
        helper_ctx_store(&mut b, k);
        if b[1] == 3 { 0 } else { 1 }
    }

    #[ct::public(x)]
    pub fn neg_unresolved_callee(x: u64) -> u32 {
        // Unresolved: u64::count_ones is not in ctmir::sem's std model
        x.count_ones()
    }

    #[ct::secret(z)]
    pub fn neg_unknown_param_name(k: u8) -> u8 {
        // Attr
        k
    }

    #[ct::secret(a)]
    pub fn neg_missing_param_name(a: u8, b: u8) -> u8 {
        // Attr
        a ^ b
    }

    #[ct::secret(a)] #[ct::public(a)]
    pub fn neg_duplicate_param_name(a: u8) -> u8 {
        // Attr
        a
    }

    #[ct::secrett(k)]
    pub fn neg_unknown_attr(k: u8) -> u8 {
        // Attr
        k
    }

    pub fn neg_root_without_label(k: u8) -> u8 {
        // Root
        k
    }

    /// Labelled by a manifest `label` line that does not name `b`.
    pub fn neg_label_line_missing_param(a: u8, b: u8) -> u8 {
        // Attr
        a ^ b
    }

    #[ct::secret(x)]
    pub fn neg_float(x: f32) -> f32 {
        // Unsupported
        x * 2.0
    }

    #[ct::public(p)]
    pub fn neg_raw_pointer(p: *const u8) -> usize {
        // Unsupported
        p as usize
    }

    #[ct::public(v, x)]
    pub fn neg_intr_type_args(v: &mut Vec<u64>, x: u64) {
        // Unsupported: ctmir::sem's std model admits `Vec::push` at u8 and (u64, u64) only; this
        // call reaches it at u64
        v.push(x)
    }

    #[ct::secret(k)]
    pub fn neg_mut_param_label(k: &[u8; 16]) -> u8 {
        // ArgLabel and MutLabel: a secret buffer passed as an unlabeled (public) `&mut` param
        let mut b = *k;
        helper_mut_unlabeled(&mut b);
        b[0]
    }

    #[ct::public(c)]
    pub fn neg_char(c: char) -> u32 {
        // Unsupported
        c as u32
    }

    #[ct::public(b)]
    pub fn pos_box(b: Box<u8>) -> u8 {
        *b
    }

    #[ct::public(d)]
    pub fn neg_dyn(d: &dyn core::fmt::Debug) -> u8 {
        // Unsupported
        let _ = d;
        1
    }

    #[ct::public(f, x)]
    pub fn neg_fn_pointer_call(f: fn(u8) -> u8, x: u8) -> u8 {
        // Unsupported
        f(x)
    }

    #[ct::public(x)]
    pub fn neg_closure_call(x: u8) -> u8 {
        // Unsupported
        let f = |y: u8| y ^ 1;
        f(x)
    }

    #[ct::public(v)]
    pub fn neg_drop_non_vec(v: Vec<Vec<u8>>) -> u8 {
        // Unsupported: the drop glue of Vec<Vec<u8>> frees more than one Vec<int> buffer
        let _ = &v;
        1
    }

    #[ct::public(c)]
    pub fn neg_interior_mut(c: &core::cell::Cell<u8>) -> u8 {
        // Unsupported
        let _ = c;
        1
    }

    // ------------------------------------------------------------------ ambiguous keys
    // `ct_key` strips generic args, so `W::<u32>::f` and `W::<u64>::f` (two defs) and
    // `id::<u32>`/`id::<u64>` (one def, two instances) each share one key.

    pub struct W<T>(pub T);

    impl W<u32> {
        pub fn f(x: u32) -> u32 {
            x ^ 1
        }

        #[ct::public(x)]
        pub fn g(x: u32) -> u32 {
            x
        }

        pub fn h(x: u32) -> u32 {
            x ^ 3
        }
    }

    impl W<u64> {
        pub fn f(x: u64) -> u64 {
            x ^ 2
        }

        #[ct::public(x)]
        pub fn g(x: u64) -> u64 {
            x
        }

        pub fn h(x: u64) -> u64 {
            x ^ 4
        }
    }

    pub fn id<T>(x: T) -> T {
        x
    }

    #[ct::public(x)]
    pub fn neg_ambiguous_callee(x: u32) -> u64 {
        // Unsupported: two defs reached under the key ct_fixtures::fx::W::f
        W::<u32>::f(x) as u64 ^ W::<u64>::f(x as u64)
    }

    #[ct::public(a, b)]
    pub fn neg_ambiguous_generic(a: u32, b: u64) -> u64 {
        // Unsupported: two instances of `id` reached under one key that a manifest line (label) names
        id(a) as u64 ^ id(b)
    }

    pub fn id2<T>(x: T) -> T {
        x
    }

    #[ct::public(a, b)]
    pub fn pos_generic_two_instances(a: u32, b: u64) -> u64 {
        // two instances of `id2` under one key no policy line names: each is translated (Task 16 F7 ruling)
        id2(a) as u64 ^ id2(b)
    }

    pub trait Mix {
        fn mix(x: Self) -> u64;
    }

    impl Mix for u32 {
        #[ct::secret(x)]
        fn mix(x: Self) -> u64 {
            0
        }
    }

    impl Mix for u64 {
        #[ct::secret(x)]
        fn mix(x: Self) -> u64 {
            x
        }
    }

    #[ct::secret(x)]
    pub fn id3<T: Mix>(x: T) -> u64 {
        T::mix(x)
    }

    #[ct::secret(a, b)]
    pub fn neg_ambiguous_labels(a: u32, b: u64) -> u64 {
        // AmbiguousLabels: two instances of the unnamed `id3` whose return labels differ (public from u32's `mix`,
        // secret from u64's)
        id3(a) ^ id3(b)
    }

    #[ct::public(x)]
    pub fn pos_key_first_root(x: u32) -> u32 {
        // binds ct_fixtures::fx::W::h to W::<u32>::h for this crate
        W::<u32>::h(x)
    }

    #[ct::public(x)]
    pub fn neg_key_second_root(x: u64) -> u64 {
        // Unsupported: a later root reaches W::<u64>::h under the key the first root bound
        W::<u64>::h(x)
    }

    #[derive(Clone, Copy)]
    pub enum Discr {
        A = 3,
        B = 7,
    }

    #[ct::public(d)]
    pub fn neg_enum_discriminant(d: Discr) -> u8 {
        // Unsupported: core `Discr` reads variant indices, not discriminant values
        match d {
            Discr::A => 1,
            Discr::B => 2,
        }
    }

    // ------------------------------------------------------------------ 8b translator coverage

    #[ct::public(x)]
    pub fn pos_str_unit(x: u8) -> Option<&'static str> {
        // `&'static str` is an opaque `Unit`
        if x == 0 {
            Some("e")
        } else {
            None
        }
    }

    #[ct::public]
    pub fn neg_str_len(s: &str) -> usize {
        // Unresolved: `str::len` is not in the std model, so no read of a `str` translates
        s.len()
    }

    #[ct::public(v, i)]
    pub fn pos_vec_elem_pair(v: &Vec<(u64, u64)>, i: usize) -> u64 {
        // VecLen and VecIndex at element (u64, u64)
        if i < v.len() {
            v[i].0
        } else {
            0
        }
    }

    pub struct TwoVecs {
        pub a: Vec<u8>,
        pub b: Vec<u8>,
    }

    #[ct::public(o, t)]
    pub fn pos_drop_bounded(o: Option<Vec<u8>>, t: TwoVecs) -> u8 {
        // drop glue that frees at most three Vec<u8> buffers
        let _ = (&o, &t);
        1
    }

    #[ct::secret_shape_public(k)]
    pub fn pos_drop_secret_option(k: Option<Vec<u8>>) -> u8 {
        // drop glue branches on the variant of a secret: ok under D7 once declared shape-public (CTMIR-A1), pinned here
        let _ = &k;
        1
    }

    pub struct WithDrop {
        pub v: Vec<u8>,
    }

    impl Drop for WithDrop {
        fn drop(&mut self) {}
    }

    #[ct::public(w)]
    pub fn neg_drop_user_impl(w: WithDrop) -> u8 {
        // Unsupported: the drop glue runs `<WithDrop as Drop>::drop`
        let _ = &w;
        1
    }

    pub struct Boxed {
        pub l: Box<u64>,
    }

    /// rustc copies `x` out, writes through the copy's box and returns `copy x`: two names for one box.
    #[ct::public(x)] #[ct::secret(b)]
    pub fn neg_box_two_names(x: Option<Boxed>, b: u64) -> Option<Boxed> {
        // Unsupported: MIR's `_0 = copy _1` must see the write through the other name, and this model would lose it
        match x {
            Some(mut s) => {
                *s.l = b;
                Some(s)
            }
            None => None,
        }
    }

    #[ct::public(a)] #[ct::secret(b)]
    pub fn neg_box_two_names_leak(a: u64, b: u64) -> u64 {
        // the callee is refused, so the secret in the box cannot be read back as public and branched on
        match neg_box_two_names(Some(Boxed { l: Box::new(a) }), b) {
            Some(y) => {
                if *y.l > 3 {
                    1
                } else {
                    a / 3
                }
            }
            None => 1,
        }
    }

    #[ct::public(a)] #[ct::secret(b)]
    pub fn neg_box_secret(a: u64, b: u64) -> u64 {
        // SecretSwitch: a secret written into a box is secret when it is read back
        let mut p = Box::new(a);
        *p = b;
        if *p > 3 {
            1
        } else {
            a / 3
        }
    }

    #[ct::public(a)] #[ct::secret(b)]
    pub fn pos_box_write(a: u64, b: u64) -> u64 {
        let mut p = Box::new(0u64);
        *p = a;
        if *p > 3 {
            b
        } else {
            b ^ 1
        }
    }

    #[ct::public(x)]
    pub fn pos_const_direct_tag(x: u8) -> Option<u64> {
        // allocated constants of a Direct-tag enum
        if x == 0 {
            Some(5)
        } else {
            None
        }
    }

    pub enum Code {
        Conn(u64),
        Stream(u64),
    }

    #[ct::public(x)]
    pub fn pos_const_niche(x: u8) -> Option<Code> {
        // allocated constants of an enum niche-encoded in `Code`'s tag
        if x == 0 {
            Some(Code::Stream(7))
        } else {
            None
        }
    }

    // A closure in an inherent impl's fn, the impl in another module than its type (as quic's conn/ submodules are):
    // the closure's item has no instance (the fn's own instance calls it), its name holds `::<impl ..>` and ends in its
    // `{closure#0}` segment. It cannot be a root whose key does not end in `}` (rel.rs `item_may_be`), so every root
    // keeps its one candidate (before, every root of such a crate was ambiguous: docs/rca/).
    pub struct Cl(pub u8);

    mod cl_impl {
        impl super::Cl {
            pub fn get(&self) -> u8 {
                let f = |y: u8| y ^ 1;
                f(self.0)
            }
        }
    }

    #[ct::public(x)]
    pub fn pos_root_beside_impl_closure(x: u8) -> u8 {
        x ^ 1
    }

    // Generic impls with no instance of their own items (as h3's `ReqStream::<H>`): such an item may be a root only if
    // the root keeps its name's text before its first `<` and after its last `>` (rel.rs `item_may_be`, `may_key`).
    // `Gen::<T>::get` frames no other root, so pos_root_beside_generic_impl keeps its one candidate (before, every root
    // of the crate was ambiguous: docs/rca/2026-12-07-ct-generic-item-ambiguity.md). `gen_impl`'s impl sits in another
    // module than its type, so rustc prints its item `..gen_impl::<impl ct_fixtures::fx::Gen<T>>::twice` and its
    // instance with the argument substituted inside the kept `<impl ..>` segment. `Amb::<[u8; N]>::run`'s possible key
    // `ct_fixtures::fx::Amb::run` is also `Amb::<u8>::run`'s, so the root `Amb::run` stays ambiguous.
    pub struct Gen<T>(pub T);

    impl<T> Gen<T> {
        pub fn get(&self) -> &T {
            &self.0
        }
    }

    mod gen_impl {
        impl<T: Copy> super::Gen<T> {
            pub fn twice(&self) -> (T, T) {
                (self.0, self.0)
            }
        }
    }

    pub fn helper_gen_twice(x: u8) -> (u8, u8) {
        Gen(x).twice()
    }

    #[ct::public(x)]
    pub fn pos_root_beside_generic_impl(x: u8) -> u8 {
        x ^ 1
    }

    pub struct Amb<T>(pub T);

    impl Amb<u8> {
        #[ct::public(x)]
        pub fn run(x: u8) -> u8 {
            x ^ 1
        }
    }

    impl<const N: usize> Amb<[u8; N]> {
        pub fn run(x: u8) -> u8 {
            x ^ 2
        }
    }

    pub struct Zst;

    impl Zst {
        pub fn get(&self, x: u8) -> u8 {
            x ^ 1
        }
    }

    #[ct::public(x)]
    pub fn pos_const_ref_zst(x: u8) -> u8 {
        // a constant `&Zst` method receiver
        Zst.get(x)
    }

    pub struct Pair {
        pub a: u8,
        pub b: u64,
    }

    pub fn helper_pair(p: &Pair) -> u64 {
        p.b ^ p.a as u64
    }

    #[ct::public]
    pub fn neg_const_ref_non_zst() -> u64 {
        // Unsupported: a constant `&Pair` (a pointer to non-zero-sized data)
        helper_pair(&Pair { a: 1, b: 2 })
    }

    #[ct::public]
    pub fn pos_vec_new_pair() -> Vec<(u64, u64)> {
        // VecNew at element (u64, u64); returned, so no drop of a Vec<(u64, u64)>
        Vec::new()
    }

    #[ct::public(v, x)]
    pub fn pos_vec_push_pair(v: &mut Vec<(u64, u64)>, x: u64) {
        // VecPush at element (u64, u64), through `&mut`
        v.push((x, x))
    }

    pub const SOME_REF: Option<&'static u8> = Some(&5);

    #[ct::public]
    pub fn neg_const_pointer_tag() -> Option<&'static u8> {
        // Unsupported: the niche tag of a whole-constant `Some(&_)` is a pointer (written as a
        // named const: `Some(&5)` inline is an Aggregate around a constant `&u8` operand)
        SOME_REF
    }

    #[repr(i8)]
    pub enum SignedTag {
        A(u8),
        B(u8),
    }

    #[ct::public(x)]
    pub fn neg_const_signed_tag(x: u8) -> SignedTag {
        // Unsupported: a constant of a Direct-tag enum whose tag is signed
        if x == 0 {
            SignedTag::A(5)
        } else {
            SignedTag::B(7)
        }
    }

    #[ct::public(s)]
    pub fn neg_mut_str(s: &mut str) -> u8 {
        // Unsupported: only shared `str` refs are the opaque `Unit`
        let _ = &s;
        1
    }

    // ------------------------------------------------------------------ cost fixtures

    pub fn helper_cost_xor(s: &[u8]) -> u8 {
        let n = s.len();
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < n {
            acc ^= s[i];
            i += 1;
        }
        acc
    }

    pub fn cost_pos_straight(a: u64, b: u64) -> u64 {
        (a ^ b) & 0xff
    }

    pub fn cost_pos_loop_const(k: &[u8; 16]) -> u8 {
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < 16 {
            acc ^= k[i];
            i += 1;
        }
        acc
    }

    pub fn cost_pos_loop_len(s: &[u8]) -> u8 {
        let n = s.len();
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < n {
            acc ^= s[i];
            i += 1;
        }
        acc
    }

    pub fn cost_pos_nested(s: &[u8]) -> u8 {
        let n = s.len();
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < n {
            let mut j = 0usize;
            while j < n {
                acc ^= s[j];
                j += 1;
            }
            i += 1;
        }
        acc
    }

    pub fn cost_pos_early_exit(s: &[u8], x: u8) -> usize {
        let n = s.len();
        let mut i = 0usize;
        while i < n {
            if s[i] == x {
                return i;
            }
            i += 1;
        }
        n
    }

    pub fn cost_pos_call(s: &[u8]) -> u8 {
        helper_cost_xor(s) ^ 1
    }

    pub fn cost_neg_off_progress(s: &[u8]) -> usize {
        // the counter advances by data, not by 1
        let n = s.len();
        let mut off = 0usize;
        while off < n {
            off = off + s[off] as usize + 1;
        }
        off
    }

    pub fn cost_neg_parsed_count(s: &[u8; 16]) -> u8 {
        // a counted loop whose bound is an input byte
        let n = s[0] as usize;
        let mut acc = 0u8;
        let mut i = 0usize;
        while i < n {
            acc ^= 1;
            i += 1;
        }
        acc
    }

    pub fn cost_neg_recursion(n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            cost_neg_recursion(n - 1)
        }
    }

    pub fn cost_neg_while_true_break_on_data(s: &[u8; 16]) -> u8 {
        // no counter: the only exit tests a byte, and the index is a fresh temp each time round
        let mut a = 0u8;
        loop {
            let b = s[(a & 15) as usize];
            if b == 0 {
                return a;
            }
            a = b;
        }
    }

    pub fn cost_neg_not_typed(x: &mut u8) -> &mut u8 {
        // Unsupported: a `&mut` return local is a local type outside the subset
        x
    }

    pub fn cost_neg_not_typed_declassify(x: &mut u8) -> u8 {
        // Unsupported: a declassify argument must be an int, bool or array of them
        let y = crate::ct::declassify(x);
        *y
    }
}
