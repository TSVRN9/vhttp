"""gen.py SEED FNS INPUTS OUT: writes a cargo package `semfuzz` into the empty directory OUT: FNS random fns of safe Rust in
the subset `ctmir::sem` models (src/lib.rs), and an example (examples/vectors.rs) that runs each natively on INPUTS random
inputs and prints the vectors, in tools/ct-driver/selftest.txt's format. scripts/sem-fuzz.sh runs both through the
analyser. A sanity check of the model: nothing rests on it.

Built without overflow checks, as the verified crates ship (`+` wraps; the translator takes no CheckedBinaryOp).
An index is often left unreduced and a divisor unguarded, so panics are compared too."""
import random
import sys
from pathlib import Path

INTS = ['u8', 'u16', 'u32', 'u64', 'u128', 'usize', 'i8', 'i16', 'i32', 'i64', 'i128', 'isize']
UNS = {t: 'u' + t[1:] if t != 'isize' else 'usize' for t in INTS}
WIDTH = {t: 64 if t.endswith('size') else int(t[1:]) for t in INTS}

# Types: an int name, 'bool', ('tup', [T]), ('arr', T, n), ('opt', T), ('st', k) and ('en', k), the last two declared items.


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.structs, self.enums, self.fns, self.n = [], [], [], 0

    def pick(self, xs):
        return xs[self.r.randrange(len(xs))]

    def p(self, x):
        return self.r.random() < x

    def name(self, c='v'):
        self.n += 1
        return f'{c}{self.n}'

    # ------------------------------------------------------------ types
    def ty(self, d=2):
        if d == 0 or self.p(0.55):
            return self.pick(INTS + ['u8', 'u32', 'u64', 'usize', 'bool', 'bool'])
        k = self.r.randrange(5)
        if k == 0:
            return ('tup', [self.ty(d - 1) for _ in range(self.r.randint(2, 3))])
        if k == 1:
            return ('arr', self.ty(d - 1), self.r.randint(1, 5))
        if k == 2:
            return ('opt', self.ty(d - 1))
        if k == 3 and self.structs:
            return ('st', self.r.randrange(len(self.structs)))
        if k == 4 and self.enums:
            return ('en', self.r.randrange(len(self.enums)))
        return self.pick(INTS)

    def rs(self, t):
        if isinstance(t, str):
            return t
        if t[0] == 'tup':
            return '(' + ', '.join(map(self.rs, t[1])) + ')'
        if t[0] == 'arr':
            return f'[{self.rs(t[1])}; {t[2]}]'
        if t[0] == 'opt':
            return f'Option<{self.rs(t[1])}>'
        return ('S' if t[0] == 'st' else 'E') + str(t[1])

    def lit(self, t):
        w = WIDTH[t]
        lo, hi = (0, 2**w - 1) if t[0] == 'u' else (-(2 ** (w - 1)), 2 ** (w - 1) - 1)
        x = self.pick([0, 1, 2, 3, hi, lo, self.r.randint(lo, hi), self.r.randint(0, min(hi, 200))])
        # MIN by name: a second `-` in front of its literal does not compile
        return f'{t}::MIN' if x < 0 and x == lo else f'({x}{t})' if x < 0 else f'{x}{t}'

    # ------------------------------------------------------------ expressions
    def places(self, env, want, mut=False):
        """Paths of type `want` into the variables of env (name -> (type, mutable))."""
        out = []

        def go(path, t, d):
            if t == want:
                out.append(path)
            if d == 0 or isinstance(t, str):
                return
            if t[0] == 'tup':
                for i, u in enumerate(t[1]):
                    go(f'{path}.{i}', u, d - 1)
            elif t[0] == 'st':
                for i, u in enumerate(self.structs[t[1]]):
                    go(f'{path}.f{i}', u, d - 1)
            elif t[0] == 'arr':
                go(f'{path}[{self.index(env, t[2])}]', t[1], d - 1)

        for v, (t, m) in env.items():
            if (m or not mut) and t[0] not in ('sl', 'vec'):
                go(v, t, 3)
        return out

    def index(self, env, n):
        """An index for an array of length n: usually in bounds."""
        if self.p(0.3):
            return str(self.r.randrange(n))
        us = [v for v, (t, _) in env.items() if t == 'usize']
        if us and self.p(0.8):
            i = self.pick(us)
            return i if self.p(0.12) else f'{i} % {n}'
        return str(self.r.randrange(n))

    def ex(self, env, t, d):
        if d > 0 and self.p(0.08):
            return f'(if {self.ex(env, "bool", d - 1)} {{ {self.ex(env, t, d - 1)} }} else {{ {self.ex(env, t, d - 1)} }})'
        ps = self.places(env, t)
        if ps and (d == 0 or self.p(0.45)):
            return self.pick(ps)
        if t == 'bool':
            return self.boolean(env, d)
        if isinstance(t, str):
            return self.integer(env, t, d)
        sub = max(d - 1, 0)
        if t[0] == 'tup':
            return '(' + ', '.join(self.ex(env, u, sub) for u in t[1]) + ')'
        if t[0] == 'arr':
            if self.p(0.4):
                return f'[{self.ex(env, t[1], sub)}; {t[2]}]'
            return '[' + ', '.join(self.ex(env, t[1], sub) for _ in range(t[2])) + ']'
        if t[0] == 'opt':
            return f'None::<{self.rs(t[1])}>' if self.p(0.3) else f'Some({self.ex(env, t[1], sub)})'
        if t[0] == 'st':
            return f'S{t[1]} {{ ' + ', '.join(f'f{i}: {self.ex(env, u, sub)}' for i, u in enumerate(self.structs[t[1]])) + ' }'
        vs = self.enums[t[1]]
        k = self.r.randrange(len(vs))
        return f'E{t[1]}::V{k}' + ('(' + ', '.join(self.ex(env, u, sub) for u in vs[k]) + ')' if vs[k] else '')

    def boolean(self, env, d):
        if d == 0:
            return self.pick(['true', 'false'])
        k = self.r.randrange(4)
        if k == 0:
            return f'(!{self.ex(env, "bool", d - 1)})'
        if k == 1:
            return f'({self.ex(env, "bool", d - 1)} {self.pick(["&&", "||", "&", "|", "^", "==", "<"])} {self.ex(env, "bool", d - 1)})'
        t = self.pick(INTS)
        return f'({self.ex(env, t, d - 1)} {self.pick(["==", "!=", "<", "<=", ">", ">="])} {self.ex(env, t, d - 1)})'

    def integer(self, env, t, d):
        if t == 'usize' and self.p(0.25):
            ls = [v for v, (u, _) in env.items() if u[0] in ('sl', 'vec')]
            if ls:
                return f'{self.pick(ls)}.len()'
        if t == 'u8' and self.p(0.3):
            ls = [(v, u) for v, (u, _) in env.items() if u[0] == 'vec' or u == ('sl', 'u8')]
            us = [v for v, (u, _) in env.items() if u == 'usize']
            if ls and us:
                (v, u), i = self.pick(ls), self.pick(us)
                s = f'{v}.as_slice()' if u[0] == 'vec' else v
                return f'{s}[{i}]' if self.p(0.15) else f'(if {i} < {v}.len() {{ {s}[{i}] }} else {{ {self.lit("u8")} }})'
        if d == 0:
            return self.lit(t)
        k = self.r.randrange(10)
        a = self.ex(env, t, d - 1)
        if k < 5:
            return f'({a} {self.pick(["+", "-", "*", "&", "|", "^"])} {self.ex(env, t, d - 1)})'
        if k == 5:
            b = self.ex(env, t, d - 1)
            return f'({a} {self.pick(["/", "%"])} {b if self.p(0.5) else "(" + b + " | 1)"})'
        if k == 6:
            s = self.pick(['u8', 'u32', t])
            b = self.ex(env, s, d - 1)
            return f'({a} {self.pick(["<<", ">>"])} {b if self.p(0.3) else f"({b} & 7)"})'
        if k == 7:
            return f'(!{a})' if t[0] == 'u' or self.p(0.5) else f'(-{a})'
        if k == 8 and t in ('u32', 'u64'):
            return f'{a}.{"wrapping_sub" if t == "u64" and self.p(0.5) else "wrapping_add"}({self.ex(env, t, d - 1)})'
        f = self.pick(INTS + ['bool'])
        return f'({self.ex(env, f, d - 1)} as {t})'

    # ------------------------------------------------------------ statements
    def block(self, env, ret, d, n, loop, ind):
        """`n` statements over env (copied: a block's lets end with it); `loop`: inside one, so `break` may appear."""
        env, out, pad = dict(env), [], '    ' * ind
        for _ in range(n):
            k = self.r.randrange(12)
            muts = [v for v, (t, m) in env.items() if m and t[0] not in ('sl', 'vec')]
            if k < 3 or not muts:
                t, v = self.ty(), self.name()
                out.append(f'{pad}let mut {v}: {self.rs(t)} = {self.ex(env, t, 2)};')
                env[v] = (t, True)
            elif k < 6:
                v = self.pick(muts)
                t, path = env[v][0], v
                while not isinstance(t, str) and t[0] in ('tup', 'arr', 'st') and self.p(0.8):
                    if t[0] == 'arr':
                        t, path = t[1], f'{path}[{self.index(env, t[2])}]'
                    else:
                        fs = t[1] if t[0] == 'tup' else self.structs[t[1]]
                        i = self.r.randrange(len(fs))
                        t, path = fs[i], f'{path}.{i}' if env and t[0] == 'tup' else f'{path}.f{i}'
                out.append(f'{pad}{path} = {self.ex(env, t, 2)};')
            elif k == 6 and d > 0:
                out += [f'{pad}if {self.ex(env, "bool", 2)} {{', *self.block(env, ret, d - 1, 2, loop, ind + 1), f'{pad}}} else {{',
                        *self.block(env, ret, d - 1, 1, loop, ind + 1), f'{pad}}}']
            elif k == 7 and d > 0:
                i = self.name('i')
                inner = dict(env)
                inner[i] = ('usize', False)
                body = self.block(inner, ret, d - 1, 2, True, ind + 1)
                out += [f'{pad}let mut {i}: usize = 0;', f'{pad}while {i} < {self.r.randint(1, 4)} {{', f'{pad}    {i} += 1;', *body, f'{pad}}}']
                env[i] = ('usize', False)
            elif k == 8 and d > 0:
                out += self.switch(env, ret, d, loop, ind)
            elif k == 9:
                out += self.call(env, pad)
            elif k == 10:
                out += self.vec(env, pad)
            elif loop and self.p(0.5):
                out.append(f'{pad}if {self.ex(env, "bool", 1)} {{ {self.pick(["break", "continue"])}; }}')
            elif self.p(0.4):
                out.append(f'{pad}if {self.ex(env, "bool", 1)} {{ return {self.ex(env, ret, 1)}; }}')
        self.last = env
        return out

    def switch(self, env, ret, d, loop, ind):
        pad = '    ' * ind
        es = [('en', k) for k in range(len(self.enums))] + [('opt', self.ty(1)), self.pick(INTS)]
        have = [t for t, _ in env.values() if t[0] in ('en', 'opt')]
        t = self.pick(have) if have and self.p(0.7) else self.pick(es)
        out = [f'{pad}match {self.ex(env, t, 1)} {{']

        def arm(pat, binds):
            inner = dict(env)
            inner.update({v: (u, False) for v, u in binds})
            out.extend([f'{pad}    {pat} => {{', *self.block(inner, ret, d - 1, 1, loop, ind + 2), f'{pad}    }}'])

        if isinstance(t, str):
            hi = min(2 ** (WIDTH[t] - 1) - 1, 2**64)
            for x in sorted({0, 1, self.r.randint(0, hi), hi}):
                arm(f'{x}{t}', [])
            arm('_', [])
        elif t[0] == 'opt':
            v = self.name('b')
            arm('None', [])
            arm(f'Some({v})', [(v, t[1])])
        else:
            for k, fs in enumerate(self.enums[t[1]]):
                bs = [(self.name('b'), u) for u in fs]
                arm(f'E{t[1]}::V{k}' + ('(' + ', '.join(v for v, _ in bs) + ')' if bs else ''), bs)
        return out + [f'{pad}}}']

    def call(self, env, pad):
        """A call of an earlier fn of the same group (so runs stay short), its `&mut` arguments distinct variables."""
        fs = self.fns[len(self.fns) - len(self.fns) % 4:]
        if not fs or self.calls >= 2:
            return []
        f, params, ret = self.pick(fs)
        out, args, used = [], [], set()
        for kind, t in params:
            if kind == 'val':
                args.append(self.ex(env, t, 1))
            elif kind == 'sl':
                n, v = self.r.randint(0, 5), self.name('a')
                out.append(f'{pad}let {v}: [{self.rs(t)}; {n}] = [' + ', '.join(self.ex(env, t, 1) for _ in range(n)) + '];')
                args.append(f'&{v}')
            else:
                vs = [v for v, (u, m) in env.items() if m and u == t and v not in used]
                if vs:
                    v = self.pick(vs)
                else:
                    v = self.name()
                    out.append(f'{pad}let mut {v}: {self.rs(t)} = {self.ex(env, t, 1)};')
                    env[v] = (t, True)
                used.add(v)
                args.append(('&' if kind == 'ref' else '&mut ') + (v if not v.startswith('p') or v not in self.refs else f'*{v}'))
        # by-value arguments must not read a variable a `&mut` argument borrows: evaluate them first
        for i, (kind, t) in enumerate(params):
            if kind == 'val':
                v = self.name('a')
                out.append(f'{pad}let {v}: {self.rs(t)} = {args[i]};')
                args[i] = v
        v = self.name()
        self.calls += 1
        out.append(f'{pad}let mut {v}: {self.rs(ret)} = {f}({", ".join(args)});')
        env[v] = (ret, True)
        return out

    def vec(self, env, pad):
        vs = [v for v, (t, _) in env.items() if t[0] == 'vec']
        if not vs or self.p(0.2):
            v = self.name('w')
            init = self.pick(['Vec::new()', 'Vec::with_capacity(8)', f'vec![{self.ex(env, "u8", 1)}; {self.r.randint(0, 6)}]'])
            env[v] = (('vec',), True)
            return [f'{pad}let mut {v}: Vec<u8> = {init};']
        v = self.pick(vs)
        k = self.r.randrange(3)
        if k == 0:
            return [f'{pad}{v}.push({self.ex(env, "u8", 2)});']
        if k == 1:
            return [f'{pad}{v}.truncate({self.r.randint(0, 5)});']
        ss = [s for s, (t, _) in env.items() if t == ('sl', 'u8')]
        if ss:
            return [f'{pad}{v}.extend_from_slice({self.pick(ss)});']
        return [f'{pad}{v}.push({v}.len() as u8);']

    # ------------------------------------------------------------ items
    def items(self):
        out = []
        for k in range(4):
            fs = [self.ty(1) for _ in range(self.r.randint(1, 4))]
            out.append(f'#[derive(Clone, Copy)]\npub struct S{k} {{ ' + ', '.join(f'pub f{i}: {self.rs(t)}' for i, t in enumerate(fs)) + ' }')
            self.structs.append(fs)
            # two variants at least: a one-variant, fieldless enum's value has two forms in sem (`()` and `#0()`)
            vs = [[self.ty(1) for _ in range(self.r.randint(0, 2))] for _ in range(self.r.randint(2, 4))]
            out.append(f'#[derive(Clone, Copy)]\npub enum E{k} {{ '
                       + ', '.join(f'V{i}' + ('(' + ', '.join(map(self.rs, v)) + ')' if v else '') for i, v in enumerate(vs)) + ' }')
            self.enums.append(vs)
        return out

    def fn(self):
        f, self.n, self.calls, self.refs = f'f{len(self.fns)}', 0, 0, set()
        params, env, sig = [], {}, []
        for k in range(self.r.randint(1, 4)):
            kind = self.pick(['val', 'val', 'ref', 'mut', 'sl'])
            t = self.ty(1) if kind == 'sl' else self.ty()
            if kind == 'val' and t[0] == 'arr':
                kind = 'ref'  # the vector grammar passes a plain array by reference
            if kind == 'ref' and t in INTS:
                kind = 'val'  # and an int by value only
            v = f'p{k}'
            params.append((kind, t))
            if kind == 'sl':
                sig.append(f'{v}: &[{self.rs(t)}]')
                env[v] = (('sl', t), False)
            else:
                sig.append(f'{v}: ' + {'val': '', 'ref': '&', 'mut': '&mut '}[kind] + self.rs(t))
                if kind != 'val':
                    self.refs.add(v)
                env[v] = (t, kind == 'mut')
        ret = self.ty()
        body = self.block(env, ret, 3, self.r.randint(2, 6), False, 1)
        tail = self.ex(self.last, ret, 2)
        text = '\n'.join([f'pub fn {f}({", ".join(sig)}) -> {self.rs(ret)} {{', *body, f'    {tail}', '}'])
        self.fns.append((f, params, ret))
        return self.derefs(text)

    def derefs(self, text):
        """A whole `&T`/`&mut T` parameter read or written as a value is `(*p)`; fields and indexes auto-deref."""
        import re
        head, body = text.split('{\n', 1)
        for v in self.refs:
            body = re.sub(rf'(?<![\w.*]){v}\b(?![.\[\w])', f'(*{v})', body)
        return head + '{\n' + body

    # ------------------------------------------------------------ vectors
    def vectors(self, inputs):
        out = [SHOW]
        for k, fs in enumerate(self.structs):
            out.append(f'impl V for S{k} {{ fn show(&self) -> String {{ tup("#0", &[' + ', '.join(f'self.f{i}.show()' for i in range(len(fs)))
                       + f']) }} fn rnd(r: &mut R) -> Self {{ S{k} {{ ' + ', '.join(f'f{i}: V::rnd(r)' for i in range(len(fs))) + ' } } }')
        for k, vs in enumerate(self.enums):
            pats = [f'E{k}::V{i}' + ('(' + ', '.join(f'x{j}' for j in range(len(v))) + ')' if v else '')
                    + f' => tup("#{i}", &[' + ', '.join(f'x{j}.show()' for j in range(len(v))) + '])' for i, v in enumerate(vs)]
            rnds = [f'{i} => E{k}::V{i}' + ('(' + ', '.join('V::rnd(r)' for _ in v) + ')' if v else '') for i, v in enumerate(vs)]
            rnds[-1] = '_' + rnds[-1][rnds[-1].index(' '):]
            out.append(f'impl V for E{k} {{ fn show(&self) -> String {{ match self {{ ' + ', '.join(pats)
                       + f' }} }} fn rnd(r: &mut R) -> Self {{ match r.next() % {len(vs)} {{ ' + ', '.join(rnds) + ' } } }')
        out.append('fn main() {\n    std::panic::set_hook(Box::new(|_| {}));\n    let r = &mut R(%d);' % self.r.getrandbits(63))
        for f, params, ret in self.fns:
            out.append(f'    for _ in 0..{inputs} {{')
            args, shows, outs = [], [], ['x.show()']
            for i, (kind, t) in enumerate(params):
                m = 'mut ' if kind == 'mut' else ''
                rt = f'Vec<{self.rs(t)}>' if kind == 'sl' else self.rs(t)
                out.append(f'        let {m}a{i}: {rt} = V::rnd(r);')
                args.append({'val': '', 'ref': '&', 'sl': '&', 'mut': '&mut '}[kind] + f'a{i}')
                shows.append(('"mut:".to_string() + &' if kind == 'mut' else '') + f'a{i}.show()')
                if kind == 'mut':
                    outs.append(f'a{i}.show()')
            out.append(f'        let s = [{", ".join(shows)}].join(" ");')
            out.append(f'        let o = catch_unwind(AssertUnwindSafe(|| {{ let x = {f}({", ".join(args)}); [{", ".join(outs)}].join(" ") }}));')
            out.append(f'        println!("semfuzz::{f} {{s}} => {{}}", o.unwrap_or("panic".into()));\n    }}')
        return '\n'.join(out + ['}', ''])


SHOW = '''//! Written by tools/ct-fixtures/semfuzz/gen.py.
#![allow(unused)]
use semfuzz::*;
use std::panic::{catch_unwind, AssertUnwindSafe};
struct R(u64);
impl R {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}
trait V { fn show(&self) -> String; fn rnd(r: &mut R) -> Self; }
fn tup(h: &str, xs: &[String]) -> String { format!("{h}({})", xs.join(",")) }
fn arr(xs: Vec<String>) -> String { if xs.is_empty() { "-".into() } else { format!("[{}]", xs.join(",")) } }
macro_rules! ints { ($($t:ident $u:ident),*) => { $( impl V for $t {
    fn show(&self) -> String { format!("{:#x}{}", *self as $u, stringify!($t)) }
    fn rnd(r: &mut R) -> Self {
        let x = ((r.next() as u128) << 64 | r.next() as u128) as $t;
        match r.next() % 8 { 0 => 0, 1 => $t::MAX, 2 => $t::MIN, 3 | 4 => x & 7, _ => x }
    }
} )* }; }
ints!(u8 u8, u16 u16, u32 u32, u64 u64, u128 u128, usize usize, i8 u8, i16 u16, i32 u32, i64 u64, i128 u128, isize usize);
impl V for bool { fn show(&self) -> String { self.to_string() } fn rnd(r: &mut R) -> Self { r.next() & 1 == 1 } }
impl<A: V, B: V> V for (A, B) {
    fn show(&self) -> String { tup("", &[self.0.show(), self.1.show()]) }
    fn rnd(r: &mut R) -> Self { (V::rnd(r), V::rnd(r)) }
}
impl<A: V, B: V, C: V> V for (A, B, C) {
    fn show(&self) -> String { tup("", &[self.0.show(), self.1.show(), self.2.show()]) }
    fn rnd(r: &mut R) -> Self { (V::rnd(r), V::rnd(r), V::rnd(r)) }
}
impl<T: V, const N: usize> V for [T; N] {
    fn show(&self) -> String { arr(self.iter().map(V::show).collect()) }
    fn rnd(r: &mut R) -> Self { std::array::from_fn(|_| V::rnd(r)) }
}
impl<T: V> V for Vec<T> {
    fn show(&self) -> String { arr(self.iter().map(V::show).collect()) }
    fn rnd(r: &mut R) -> Self { (0..r.next() % 7).map(|_| V::rnd(r)).collect() }
}
impl<T: V> V for Option<T> {
    fn show(&self) -> String { match self { None => "None".into(), Some(x) => format!("Some({})", x.show()) } }
    fn rnd(r: &mut R) -> Self { if r.next() % 3 == 0 { None } else { Some(V::rnd(r)) } }
}'''


def main():
    seed, fns, inputs, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4])
    g = Gen(seed)
    items = g.items()
    text = [g.fn() for _ in range(fns)]
    (out / 'src').mkdir()
    (out / 'examples').mkdir()
    (out / 'Cargo.toml').write_text('[package]\nname = "semfuzz"\nversion = "0.1.0"\nedition = "2021"\n\n[workspace]\n\n'
                                    '[profile.release]\noverflow-checks = false\n')
    (out / 'src/lib.rs').write_text('//! Written by tools/ct-fixtures/semfuzz/gen.py.\n#![allow(warnings, arithmetic_overflow, unconditional_panic)]\n' + '\n'.join(items + text) + '\n')
    (out / 'examples/vectors.rs').write_text(g.vectors(inputs))


main()
