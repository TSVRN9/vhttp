"""x86_inventory.py BINARY MAP CRYPTO_DIR: prints docs/x86/inventory.md (run by scripts/x86-inventory.sh; not a gate).
BINARY is the shipped server, MAP lld's map of the same link, CRYPTO_DIR the extracted units of crypto's rlib. Every
instruction of BINARY is attributed to the input section the map puts at its address, and that section to the crate that
defines its symbol (the v0 mangled path). Fails on an instruction, operand, crate or section it has no class for."""
import bisect, collections, glob, os, re, struct, subprocess, sys

C = collections.Counter
VERIFIED = ['byteq', 'crypto', 'h3', 'loader', 'quic', 'quictls', 'shell', 'shellmodel', 'tls', 'wire']
DEPS = {'vstd', 'vest_lib', 'verus_builtin'}
SYSROOT = {'core', 'alloc', 'std', 'compiler_builtins', 'panic_unwind', '__rustc', 'addr2line', 'adler2', 'gimli', 'hashbrown',
           'memchr', 'miniz_oxide', 'object', 'rustc_demangle', 'unwind', 'std_detect', 'cfg_if', 'libc'}
COLS = VERIFIED + ['deps', 'os', 'std-inst', 'std-pre', 'C']
PREFIX = {'lock', 'rep', 'repz', 'repnz', 'data16', 'addr32', 'cs', 'ds', 'es', 'ss', 'fs', 'gs', 'notrack', 'bnd'}


def die(m):
    print('x86-inventory: ' + m, file=sys.stderr)
    sys.exit(1)


def run(*a, inp=None):
    p = subprocess.run(a, input=inp, capture_output=True, text=True, env=dict(os.environ, LC_ALL='C'))
    if p.returncode: die('%s failed: %s' % (' '.join(a[:3]), p.stderr[-500:]))
    return p.stdout


# ---- instruction classes: every mnemonic of the binary must be in one (a new extension cannot pass unnamed)
JCC = {'j' + c for c in 'a ae b be e ne g ge l le o no p np s ns'.split()}
CMOV = {'cmov' + c[1:] for c in JCC}
SET = {'set' + c[1:] for c in JCC}
SHIFT = set('shl shr sar rol ror rcl rcr shld shrd'.split())
BASE = JCC | CMOV | SET | SHIFT | set('''mov movabs movzx movsx movsxd lea push pop add sub adc sbb inc dec neg not and or xor cmp
    test mul imul div idiv cdqe cwde cqo cdq bt bts btr btc bsf bsr bswap xchg cmpxchg xadd movs stos nop call jmp ret leave int3
    ud2 hlt'''.split())
SSE = set('''movaps movups movss movlps movhps movlhps movhlps movmskps xorps andps andnps orps shufps unpcklps unpckhps'''.split())
SSE2 = set('''movd movq movdqa movdqu movapd movupd movsd movlpd movhpd movmskpd pmovmskb xorpd andpd andnpd orpd shufpd unpcklpd
    unpckhpd pand pandn por pxor paddb paddw paddd paddq psubb psubw psubd psubq pmuludq pmullw pmulhuw pmaddwd pcmpeqb pcmpeqw
    pcmpeqd pcmpgtb pcmpgtw pcmpgtd psllw pslld psllq pslldq psrlw psrld psrlq psrldq psraw psrad pshufd pshuflw pshufhw punpcklbw
    punpcklwd punpckldq punpcklqdq punpckhbw punpckhwd punpckhdq punpckhqdq packuswb packsswb packssdw pinsrw pextrw pminub pmaxub
    pminsw pmaxsw pavgb psadbw paddusb psubusb'''.split())
OTHER = {'tzcnt': 'BMI1', 'pause': 'PAUSE (a NOP before SSE2)', 'endbr64': 'CET-IBT (a NOP without it)'}
ABSENT = [('system entry', 'syscall sysenter int'), ('identification, time, randomness', 'cpuid xgetbv rdtsc rdtscp rdrand rdseed rdpmc'),
          ('crypto extensions', 'aesenc aesenclast aesdec aesdeclast aeskeygenassist aesimc pclmulqdq sha256rnds2 sha256msg1 sha256msg2 sha1rnds4'),
          ('fences and cache control', 'mfence lfence sfence clflush clflushopt clwb prefetcht0 prefetcht1 prefetcht2 prefetchnta serialize'),
          ('BMI2, ADX, LZCNT, POPCNT, MOVBE', 'mulx adcx adox rorx shlx shrx sarx pdep pext bzhi lzcnt popcnt movbe'),
          ('flags and direction', 'pushf popf lahf sahf cld std clc stc cmc'),
          ('timing mode', 'setdoitm wrdoitm rddoitm'), ('x87', 'fld fstp fild fistp'),
          ('floating-point arithmetic', 'addss addsd mulss mulsd divss divsd sqrtss sqrtsd ucomiss ucomisd cvtsi2sd cvttsd2si')]


# The prose states these as absent; each is also in no class, so ext() fails on it. Keep them out of the classes.
if any(m in BASE | SSE | SSE2 | set(OTHER) for _, l in ABSENT for m in l.split()): die('a mnemonic is both classed and listed as absent')


def ext(mn):
    if mn in BASE: return 'x86-64 base'
    if mn in SSE: return 'SSE'
    if mn in SSE2: return 'SSE2'
    if mn in OTHER: return OTHER[mn]
    die('no class for mnemonic %r (add it to tools/x86_inventory.py)' % mn)


# ---- operands
REG = {}
for i, (a, b) in enumerate(zip('rax rbx rcx rdx'.split(), 'abcd')):
    REG[a] = (a, 'r64'); REG['e%sx' % b] = (a, 'r32'); REG['%sx' % b] = (a, 'r16'); REG['%sl' % b] = (a, 'r8'); REG['%sh' % b] = (a, 'r8h')
for q in 'rsi rdi rbp rsp'.split():
    REG[q] = (q, 'r64'); REG['e' + q[1:]] = (q, 'r32'); REG[q[1:]] = (q, 'r16'); REG[q[1:] + 'l'] = (q, 'r8')
for i in range(8, 16):
    for s, k in (('', 'r64'), ('d', 'r32'), ('w', 'r16'), ('b', 'r8')): REG['r%d%s' % (i, s)] = ('r%d' % i, k)
for i in range(16): REG['xmm%d' % i] = ('xmm%d' % i, 'xmm')
WIDTH = {'BYTE': 'm8', 'WORD': 'm16', 'DWORD': 'm32', 'QWORD': 'm64', 'XMMWORD': 'm128'}
IMM = re.compile(r'-?(0x[0-9a-f]+|\d+)$')
SHAPES = ['[b]', '[b+d]', '[b+i*s]', '[b+i*s+d]', '[i*s+d]', '[rip+d]', '[abs]']


def shape(a):
    if a.startswith('rip'): return '[rip+d]'
    d = bool(re.search(r'[+-]0x[0-9a-f]+$', a))
    t = re.sub(r'[+-]0x[0-9a-f]+$', '', a)
    if IMM.match(t): return '[abs]'
    p = t.split('+')
    if any(x.split('*')[0] not in REG and x.split('*')[0] != 'riz' for x in p): die('address %r' % a)
    if len(p) == 2: return '[b+i*s+d]' if d else '[b+i*s]'
    if '*' in p[0]: return '[i*s+d]'
    return '[b+d]' if d else '[b]'


def operand(o, mn):
    """(form, address shape or None)"""
    if o in REG:
        if mn in SHIFT and o == 'cl': return 'cl', None
        return REG[o][1], None
    if IMM.match(o): return ('imm64' if mn == 'movabs' else 'imm'), None
    m = re.match(r'(?:(\w+) PTR )?(?:([c-g]s|es|ss):)?\[(.*)\]$', o)
    if m:
        s = shape(m.group(3))
        if mn == 'lea': return s, None
        w = WIDTH.get(m.group(1) or '')
        if not w: die('operand %r of %s' % (o, mn))
        return ('fs:' if m.group(2) == 'fs' else '') + w, s
    m = re.match(r'(\w+) PTR (fs):(0x[0-9a-f]+)$', o)
    if m: return 'fs:' + WIDTH[m.group(1)], '[abs]'
    die('operand %r of %s' % (o, mn))


class Ins:
    __slots__ = 'addr pre mn ops note form shapes text tgt'.split()

    def __init__(s, addr, text):
        s.addr, s.tgt = addr, None
        text, _, s.note = text.partition('#')
        s.text = text = re.sub(r'\s+', ' ', re.sub(r'<.*', '', text)).strip()
        w = text.split(' ')
        s.pre = []
        while w and (w[0] in PREFIX or w[0].startswith('rex')): s.pre.append(w.pop(0))
        if not w: die('a bare prefix at %x: %r' % (addr, text))
        s.mn = w[0]
        rest = ' '.join(w[1:])
        s.shapes = []
        if s.mn == 'xchg' and rest == 'ax,ax': s.mn, s.ops, s.form = 'nop', [], 'nop (66 90)'; return
        if (s.mn in JCC or s.mn in ('call', 'jmp')) and re.match(r'(0x)?[0-9a-f]+$', rest) and rest not in REG:
            s.ops, s.tgt, s.form = [rest], int(rest, 16), s.mn + ' rel'; return
        s.ops = [x for x in re.split(r',(?![^\[]*\])', rest) if x]
        f = []
        for o in s.ops:
            k, sh = operand(o, s.mn)
            f.append(k)
            if sh and s.mn != 'nop': s.shapes.append(sh)
        p = [x for x in s.pre if x in ('lock', 'rep', 'repz', 'repnz')]
        s.form = ' '.join(p + [s.mn] + ([', '.join(f)] if f else []))


def disasm(path, *extra):
    """[(symbol, [Ins])], and the relocation at each address"""
    out, rel = [], {}
    for l in run('objdump', '-d', '-M', 'intel', '--no-show-raw-insn', *extra, path).split('\n'):
        m = re.match(r'([0-9a-f]+) <(.*)>:$', l)
        if m: out.append((m.group(2), [])); continue
        m = re.match(r'\s+([0-9a-f]+):\t(.*)$', l)
        if m:
            if m.group(2).startswith('R_X86_64_'): continue
            if '(bad)' in m.group(2): die('undecodable bytes in %s at %s' % (path, m.group(1)))
            out[-1][1].append(Ins(int(m.group(1), 16), m.group(2)))
    return out


# ---- v0 symbols: the crate that defines the item (an impl's method: the crate of the impl)
class V0:
    def __init__(s, sym): s.t, s.i = sym[2:], 0
    def peek(s): return s.t[s.i] if s.i < len(s.t) else ''
    def eat(s, c):
        if s.peek() == c: s.i += 1; return True
        return False
    def b62(s):
        j = s.t.index('_', s.i); v = s.t[s.i:j]; s.i = j + 1
        n = 0
        for c in v: n = n * 62 + '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'.index(c)
        return n + 1 if v else 0
    def ident(s):
        if s.eat('s'): s.b62()
        s.eat('u')
        m = re.match(r'0|[1-9]\d*', s.t[s.i:]); s.i += m.end(); n = int(m.group()); s.eat('_')
        v = s.t[s.i:s.i + n]; s.i += n
        return v
    def back(s, f):
        n = s.b62(); sv = s.i; s.i = n; r = f(); s.i = sv
        return r
    def path(s):
        c = s.peek(); s.i += 1
        if c == 'C': return s.ident()
        if c in 'MX':
            if s.eat('s'): s.b62()
            r = s.path(); s.type()
            if c == 'X': s.path()
            return r
        if c == 'Y': s.type(); return s.path()
        if c == 'N': s.i += 1; r = s.path(); s.ident(); return r
        if c == 'I':
            r = s.path()
            while not s.eat('E'):
                if s.eat('L'): s.b62()
                elif s.eat('K'): s.const()
                else: s.type()
            return r
        if c == 'B': return s.back(s.path)
        raise ValueError(c)
    def type(s):
        c = s.peek()
        if c in 'BCMXYNI' and c != 'B': s.path(); return
        s.i += 1
        if c == 'B': s.b62()
        elif c == 'A': s.type(); s.const()
        elif c in 'SPO': s.type()
        elif c in 'RQ':
            if s.eat('L'): s.b62()
            s.type()
        elif c == 'T':
            while not s.eat('E'): s.type()
        elif c == 'F':
            if s.eat('G'): s.b62()
            s.eat('U')
            if s.eat('K') and not s.eat('C'): s.ident()
            while not s.eat('E'): s.type()
            s.type()
        elif c == 'D':
            if s.eat('G'): s.b62()
            while not s.eat('E'):
                s.path()
                while s.eat('p'): s.ident(); s.type()
            if s.eat('L'): s.b62()
        elif not c.islower(): raise ValueError(c)
    def const(s):
        if s.eat('B'): s.b62(); return
        if s.eat('p'): return
        s.type()
        s.i = s.t.index('_', s.i) + 1


def owner(sym):
    try: return V0(sym).path()
    except (ValueError, IndexError, AttributeError) as e: die('cannot parse symbol %s: %r' % (sym, e))


# ---- the binary
class Elf:
    def __init__(s, path):
        s.d = open(path, 'rb').read()
        off, = struct.unpack_from('<Q', s.d, 40)
        n, = struct.unpack_from('<H', s.d, 60)
        s.sec = [struct.unpack_from('<IIQQQQIIQQ', s.d, off + 64 * i) for i in range(n)]
    def read(s, a, n):
        for _, ty, fl, va, o, sz, *_ in s.sec:
            if fl & 2 and ty != 8 and va <= a and a + n <= va + sz: return s.d[o + a - va:o + a - va + n]


def leb(d, p):
    v = s = 0
    while True:
        b = d[p]; p += 1; v |= (b & 127) << s; s += 7
        if b < 128: return v, p


def pads(elf):
    """{function start: [(call-site start, end, landing pad)]} from .eh_frame and the LSDAs (the encodings rustc emits)"""
    names = elf.sec[struct.unpack_from('<H', elf.d, 62)[0]][4]
    nm = lambda s: elf.d[names + s[0]:elf.d.index(b'\0', names + s[0])]
    sec = {nm(s): s for s in elf.sec}
    _, _, _, va, off, size, *_ = sec[b'.eh_frame']
    d, cie, out, p = elf.d[off:off + size], {}, {}, 0
    while p + 4 <= size:
        n, = struct.unpack_from('<I', d, p)
        if n == 0: p += 4; continue
        if n == 0xffffffff: die('64-bit .eh_frame entry')
        q, e = p + 4, p + 4 + n
        i, = struct.unpack_from('<I', d, q)
        if i == 0:
            z = d.index(b'\0', q + 5); aug = d[q + 5:z].decode()
            x = leb(d, z + 1)[1]; x = leb(d, x)[1]; x = leb(d, x)[1]
            enc = {}
            if aug.startswith('z'):
                x = leb(d, x)[1]
                for c in aug[1:]:
                    if c in 'RL': enc[c] = d[x]; x += 1
                    elif c == 'P': x += 1 + {0: 8, 3: 4, 4: 8}[d[x] & 7]
                    elif c != 'S': die('.eh_frame augmentation ' + aug)
            if enc.get('R', 0x1b) != 0x1b or enc.get('L', 0x1b) != 0x1b: die('.eh_frame pointer encoding %r' % enc)
            cie[p] = enc
        elif 'L' in cie[q - i]:
            fn = va + q + 4 + struct.unpack_from('<i', d, q + 4)[0]
            x = leb(d, q + 12)[1]
            rel, = struct.unpack_from('<i', d, x)
            if rel: out[fn] = lsda(elf, va + x + rel, fn)
        p = e
    return out


def lsda(elf, a, fn):
    s = next(s for s in elf.sec if s[2] & 2 and s[1] != 8 and s[3] <= a < s[3] + s[5])
    d, p = elf.d, s[4] + a - s[3]
    if d[p] != 0xff: die('LSDA landing-pad base at %x' % a)
    p += 1
    p = p + 1 if d[p] == 0xff else leb(d, p + 1)[1]
    if d[p] != 1: die('LSDA call-site encoding %d at %x' % (d[p], a))
    n, p = leb(d, p + 1)
    end, out = p + n, []
    while p < end:
        st, p = leb(d, p); ln, p = leb(d, p); lp, p = leb(d, p); _, p = leb(d, p)
        if lp: out.append((fn + st, fn + st + ln, fn + lp))
    return out


class Fn:
    __slots__ = 'sym name col own lo hi ins at'.split()


def load(binary, mapf):
    fns = []
    pat = re.compile(r'^\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S.*):\(\.(text|init|fini|plt)(\.[^)]*)?\)$')
    for l in open(mapf):
        m = pat.match(l.rstrip('\n'))
        if not m or m.group(5) and m.group(4) in ('init', 'fini'): continue
        f = Fn()
        f.lo = int(m.group(1), 16); f.hi = f.lo + int(m.group(2), 16)
        if f.lo == f.hi: continue
        obj, s = m.group(3), (m.group(5) or '')[1:]
        f.sym = s = re.sub(r'^unlikely\.', '', s)
        base = os.path.basename(obj)
        sysr = '/rustlib/' in obj
        if s.startswith('_R'): f.own = owner(re.sub(r'\.llvm\.\d+$', '', s))
        elif s == 'main': f.own = 'os'
        elif s == 'rust_eh_personality': f.own = 'std'
        elif not s and (re.match(r'(Scrt1|crt\w+)\.o$', base) or obj == '<internal>'): f.own = 'C'; f.sym = base + ' .' + m.group(4)
        else: die('section %r of %s has no class' % (s, obj))
        if f.own in VERIFIED or f.own in ('os', 'C'): f.col = f.own
        elif f.own in DEPS: f.col = 'deps'
        elif f.own in SYSROOT: f.col = 'std-pre' if sysr else 'std-inst'
        else: die('crate %s (%s) has no class' % (f.own, s))
        f.ins = []
        fns.append(f)
    fns.sort(key=lambda f: f.lo)
    los = [f.lo for f in fns]
    pad = C()
    for sym, ins in disasm(binary):
        for i in ins:
            k = bisect.bisect_right(los, i.addr) - 1
            if k >= 0 and i.addr < fns[k].hi: fns[k].ins.append(i)
            elif i.mn == 'int3': pad[i.form] += 1
            else: die('%x: %s is in no input section' % (i.addr, i.text))
    syms = collections.defaultdict(set)
    for l in run('nm', binary).split('\n'):
        w = l.split()
        if len(w) == 3: syms[int(w[0], 16)].add(w[2])
    for f in fns:
        if not f.ins or f.ins[0].addr != f.lo: die('%s: no instruction at its start' % f.sym)
        if f.col != 'C' and f.sym not in syms[f.lo]: die('the map puts %s at %x, the binary does not' % (f.sym, f.lo))
        f.at = {i.addr: k for k, i in enumerate(f.ins)}
    names = [re.sub(r'\.llvm\.\d+$', '', f.sym) for f in fns]
    for f, n in zip(fns, run('c++filt', inp='\n'.join(names) + '\n').split('\n')): f.name = re.sub(r'\[[0-9a-f]{8,16}\]', '', n)
    return fns, los, sum(pad.values())


CALLER_SAVED = set('rax rcx rdx rsi rdi r8 r9 r10 r11'.split())
NODEF = {'cmp', 'test', 'push', 'bt', 'nop', 'jmp', 'ret', 'ud2', 'int3', 'pause', 'endbr64', 'hlt'} | JCC


def defines(i, r):
    """does i write register r? 'call' if a call clobbers it"""
    if i.mn == 'call': return 'call' if r in CALLER_SAVED else None
    if i.mn in ('mul', 'div', 'idiv', 'cqo', 'cdq') or i.mn == 'imul' and len(i.ops) == 1:
        if r in ('rax', 'rdx'): return True
    if i.mn in ('cdqe', 'cwde', 'cmpxchg') and r == 'rax': return True
    if i.mn in ('movs', 'stos') and r in ('rcx', 'rsi', 'rdi'): return True
    if i.mn in ('xchg', 'xadd') and any(o in REG and REG[o][0] == r for o in i.ops): return True
    if i.mn in NODEF or not i.ops: return None
    return True if i.ops[0] in REG and REG[i.ops[0]][0] == r else None


class Flow:
    """Targets of indirect branches: where the register's value comes from, over every path the direct jumps, the jump tables
    and the unwinder's landing pads (the LSDA's call sites) give."""
    def __init__(s, fns, los, elf, got):
        s.fns, s.los, s.elf, s.got, s.pads = fns, los, elf, got, pads(elf)

    def fn_at(s, a):
        k = bisect.bisect_right(s.los, a) - 1
        return s.fns[k] if k >= 0 and s.fns[k].lo == a else None

    def rip(s, i):
        m = re.match(r'\s*([0-9a-f]+)', i.note)
        return int(m.group(1), 16) if m and any('[rip' in o for o in i.ops) else None

    def table(s, f, k):
        """k: the jmp r. The jump table's in-function targets, or None"""
        r = REG[f.ins[k].ops[0]][0]
        w = f.ins[max(0, k - 12):k]
        ld = [i for i in w if i.mn == 'movsxd' and re.search(r'\[\w+\+\w+\*4\]$', i.ops[1])]
        if not ld or not any(i.mn == 'add' and i.ops[0] == r for i in w): return None
        b = re.search(r'\[(\w+)\+', ld[-1].ops[1]).group(1)
        ls = [i for i in f.ins[:k] if i.mn == 'lea' and i.ops[0] == b and s.rip(i)]
        if not ls: return None
        t, out = s.rip(ls[-1]), []
        while True:
            e = s.elf.read(t + 4 * len(out), 4)
            if e is None: break
            a = t + struct.unpack('<i', e)[0]
            if a not in f.at: break
            out.append(f.at[a])
        return out or None

    def preds(s, f):
        p = collections.defaultdict(set)
        s.tables = {}
        for k, i in enumerate(f.ins):
            if i.mn == 'jmp' and i.tgt is None and i.ops[0] in REG:
                t = s.table(f, k)
                if t:
                    s.tables[k] = len(t)
                    for x in t: p[x].add(k)
            if (i.mn in JCC or i.mn == 'jmp') and i.tgt in f.at: p[f.at[i.tgt]].add(k)
            if i.mn == 'call' and (s.plt.get(i.tgt) or s.got.get(s.rip(i))) == '_Unwind_Resume': continue  # never returns
            if i.mn not in ('jmp', 'ret', 'ud2', 'hlt', 'int3') and k + 1 < len(f.ins): p[k + 1].add(k)
        for a, b, lp in s.pads.get(f.lo, []):
            if lp not in f.at: die('%s: landing pad %x outside it' % (f.name, lp))
            p[f.at[lp]] |= {k for k, i in enumerate(f.ins) if a <= i.addr < b and i.mn == 'call'}
        return p

    def origin(s, f, p, k, r):
        """the set of (kind, detail) that define r before instruction k"""
        out, seen, work = set(), set(), [(k, r)]
        while work:
            k, r = work.pop()
            if (k, r) in seen: continue
            seen.add((k, r))
            if k == 0: out.add(('argument', r))
            elif not p[k] and f.ins[k].mn == 'nop': continue  # alignment after a jmp: dead
            elif not p[k]: out.add(('unknown', 'no visible predecessor'))
            for q in p[k]:
                i = f.ins[q]
                d = defines(i, r)
                if not d: work.append((q, r)); continue
                src = i.ops[1] if len(i.ops) > 1 else ''
                a = s.rip(i)
                if d == 'call': out.add(('result', 'of a call'))
                elif i.mn == 'mov' and src in REG and REG[src][1] == 'r64': work.append((q, REG[src][0]))
                elif i.mn == 'mov' and a is not None and a in s.got: out.add(('fixed', s.got[a]))
                elif i.mn == 'lea' and a is not None and s.fn_at(a): out.add(('fixed', s.fn_at(a)))
                elif i.mn == 'mov' and '[rsp' in src: out.add(('stack', src.split(' ', 2)[-1]))
                elif i.mn == 'mov' and '[' in src: out.add(('memory', src.split(' ', 2)[-1]))
                else: out.add(('computed', i.text))
        return out


# ---- output
def table(head, rows, right=1):
    w = ['|' + ' | '.join(' %s' % h if k == 0 else str(h) for k, h in enumerate(head)) + ' |',
         '|' + '|'.join('---' if k < right else '--:' for k in range(len(head))) + '|']
    w += ['| ' + ' | '.join(str(c) for c in r) + ' |' for r in rows]
    return '\n'.join(w) + '\n'


def z(n): return n or ''
def code(s): return '`%s`' % s.replace('|', '\\|')
def pct(a, b): return '%.1f%%' % (100 * a / b)


def coverage(groups, title):
    """groups: [(name, [Ins])]; the N most common forms: share of instructions, functions wholly covered"""
    cnt = C(i.form for _, g in groups for i in g)
    rank = sorted(cnt, key=lambda f: (-cnt[f], f))
    pos = {f: n for n, f in enumerate(rank)}
    need = [max(pos[i.form] for i in g) + 1 for _, g in groups]
    tot = sum(cnt.values())
    ns = [n for n in (5, 10, 15, 20, 25, 30, 40, 50, 60, 75, 100, 125, 150) if n < len(rank)] + [len(rank)]
    rows = [(n, sum(cnt[f] for f in rank[:n]), pct(sum(cnt[f] for f in rank[:n]), tot), '%d of %d' % (sum(x <= n for x in need), len(need))) for n in ns]
    mn = C(i.mn for _, g in groups for i in g)
    ms = [c for _, c in sorted(mn.items(), key=lambda t: (-t[1], t[0]))]
    mrow = ', '.join('%d: %s' % (n, pct(sum(ms[:n]), tot)) for n in (5, 10, 15, 20, 30, 40) if n < len(ms))
    return ('%s: %d functions, %d instructions, %d forms, %d mnemonics.\n\n' % (title, len(groups), tot, len(rank), len(mn)) +
            table(['N most common forms', 'instructions', 'share', 'functions using only these'], rows, 0) +
            '\nBy mnemonic alone (N: share): %s; all %d: 100%%.\n' % (mrow, len(ms)), rank, cnt)


def main(binary, mapf, cdir):
    fns, los, pad = load(binary, mapf)
    elf = Elf(binary)
    got, und = {}, {}
    for l in run('readelf', '-rW', binary).split('\n'):
        w = l.split()
        if len(w) >= 4 and w[2] == 'R_X86_64_RELATIVE': got[int(w[0], 16)] = int(w[3], 16)
        elif len(w) >= 5 and w[2] in ('R_X86_64_GLOB_DAT', 'R_X86_64_JUMP_SLOT'): got[int(w[0], 16)] = und[int(w[0], 16)] = w[4].split('@')[0]
    flow = Flow(fns, los, elf, got)
    for a, t in list(got.items()):
        if isinstance(t, int):
            f = flow.fn_at(t)
            if f: got[a] = f
            else: del got[a]
    out = []
    P = lambda s='': out.append(s)

    # branches; a PLT entry stands for the import its GOT slot holds
    plt = flow.plt = {i.addr: got[flow.rip(i)] for f in fns if f.sym.endswith(' .plt') for i in f.ins if i.mn == 'jmp' and flow.rip(i) in und}
    kinds = {c: C() for c in COLS}
    computed, tables, edges = [], [], collections.defaultdict(C)   # edges: (target) -> caller fn counts
    for f in fns:
        ind = [k for k, i in enumerate(f.ins) if i.mn in ('call', 'jmp') and i.tgt is None]
        p = flow.preds(f) if any(f.ins[k].ops[0] in REG for k in ind) else None
        for k, i in enumerate(f.ins):
            if i.tgt is not None:
                if i.tgt in f.at: continue
                t = flow.fn_at(i.tgt) or plt.get(i.tgt)
                if not t:
                    if f.col == 'C': continue
                    die('%s: %s leaves the function, to no function start' % (f.name, i.text))
                edges[t][f] += 1
                kinds[f.col]['call rel' if i.mn == 'call' else 'jmp rel to another function' if i.mn == 'jmp' else 'jcc to another function'] += 1
            elif i.mn in ('call', 'jmp'):
                o = i.ops[0]
                if o in REG:
                    if k in flow.tables:
                        kinds[f.col]['jmp r64: jump table'] += 1; tables.append((f, i, flow.tables[k])); continue
                    org = flow.origin(f, p, k, REG[o][0])
                    if all(x[0] == 'fixed' for x in org):
                        kinds[f.col]['%s r64: only fixed addresses reach it (GOT or lea)' % i.mn] += 1
                        for _, t in org: edges[t][f] += 1
                        continue
                    kinds[f.col]['%s r64: computed target' % i.mn] += 1
                    computed.append((f, i, org))
                elif flow.rip(i) in got:
                    kinds[f.col]['%s m64: through the GOT' % i.mn] += 1; edges[got[flow.rip(i)]][f] += 1
                else:
                    kinds[f.col]['%s m64: computed target' % i.mn] += 1
                    computed.append((f, i, {('memory', o.split(' ', 2)[-1])}))
        if any(i.mn == 'ret' for i in f.ins): kinds[f.col]['ret'] += sum(i.mn == 'ret' for i in f.ins)

    per = {c: C() for c in COLS}
    shp, lea, pre, exts, mns = ({c: C() for c in COLS} for _ in range(5))
    for f in fns:
        for i in f.ins:
            per[f.col][i.form] += 1; mns[f.col][i.mn] += 1; exts[f.col][ext(i.mn)] += 1
            for x in i.shapes: shp[f.col][x] += 1
            for x in set(i.pre): pre[f.col]['%s %s' % (x, i.mn) if x in ('lock', 'rep', 'repz', 'repnz') else x] += 1
    tot = C()
    for c in COLS: tot += per[c]
    ntot = sum(tot.values())

    def matrix(d, label, order=None):
        t = C()
        for c in COLS: t += d[c]
        ks = [k for k in order if t[k]] if order else sorted(t, key=lambda k: (-t[k], k))
        return table([label, 'all'] + COLS, [[code(k), t[k]] + [z(d[c][k]) for c in COLS] for k in ks])

    P('# x86-64 inventory of the shipped server\n')
    P('Generated by `scripts/x86-inventory.sh` (`tools/x86_inventory.py`); do not edit. Facts for the design of the x86-64 model that is to '
      'replace premise P-CPU and the TRUSTED.md row "Compiler and CPU preserve MIR-level CT". Unverified, and not a gate: nothing fails when '
      'the code moves away from it, so rerun the script. Counts are static (instructions in the file), not executed.\n')
    mark = len(out)
    P('## 1. What was measured\n')
    cm = run('readelf', '-p', '.comment', binary)
    P('- Build: `RUSTC_BOOTSTRAP=1 cargo --config .cargo/shipped.toml build --release --locked -p shell -p os` under tools/ct-driver, as '
      '`scripts/ct-binary.sh` builds. The binary is `os`. It was linked a second time with `-Wl,-Map`, which gave the same bytes.')
    P('- Tools, from the `.comment` section and `objdump --version`: ' + '; '.join(re.sub(r' \(/checkout.*', '', x) for x in re.findall(r'\]\s+(.*)', cm)) + '; ' + run('objdump', '--version').split('\n')[0] + '.')
    dyn = run('readelf', '-dW', binary)
    need = re.findall(r'\(NEEDED\).*\[(.*)\]', dyn)
    P('- Target `x86_64-unknown-linux-gnu`, no `target-cpu`: the baseline is x86-64-v1 (SSE2). %s, dynamically linked against %s.' % (
        'PIE with BIND_NOW (every GOT slot is filled before `_start`)' if 'NOW PIE' in dyn else die('not a BIND_NOW PIE'), ', '.join(code(n) for n in need)))
    P('- Attribution: the linker map gives each input section its address and object; the section goes to the crate that defines its symbol '
      '(for a method, the crate of the `impl`). **Code LLVM inlined counts for the function it was inlined into**, so a verified crate\'s column '
      'holds inlined `core`, `alloc` and `vstd` code too, and code of one crate inlined in another.')
    P('- Syntax: Intel. A form is the mnemonic with operand classes: `r64 r32 r16 r8` (`r8h`: ah, bh, ch, dh), `xmm`, `m8` to `m128` (the '
      'access width), `imm`, `imm64`, `rel` (a direct branch), `cl` (a shift count), `fs:` (thread-local). `lea` shows the address shape in '
      'place of a width: b base, i*s scaled index, d displacement. `lock` and `rep` are part of the form; other prefixes are in section 3.\n')
    P('Columns:\n')
    P('- (a) our crates verified by Verus: %s. `deps`: `vstd` and `vest_lib` (their own functions left out of line). `os`: our adapter crate and '
      '`main`, plain Rust that Verus never sees.' % ', '.join(code(c) for c in VERIFIED))
    P('- (b) `std-inst`: `core`, `alloc` and `std` items compiled in our build (generic instances, `drop_glue`, the allocator shim). `std-pre`: the '
      'precompiled standard library of the toolchain, with the crates it bundles (%s).' % ', '.join(sorted({f.own for f in fns if f.col == 'std-pre'} - {'core', 'alloc', 'std'})))
    P('- (c) `C`: non-Rust code in the binary: the C start files and the linker\'s PLT. libc itself is not in the binary (section 10).\n')
    P(table(['', 'all'] + COLS, [
        ['functions', len(fns)] + [sum(f.col == c for f in fns) for c in COLS],
        ['instructions', ntot] + [sum(per[c].values()) for c in COLS],
        ['bytes', sum(f.hi - f.lo for f in fns)] + [sum(f.hi - f.lo for f in fns if f.col == c) for c in COLS],
        ['mnemonics', len({m for c in COLS for m in mns[c]})] + [len(mns[c]) for c in COLS],
        ['forms', len(tot)] + [len(per[c]) for c in COLS]]))
    P('Between functions the linker fills with `int3`: %d of them, not counted anywhere below. In column C a "function" is an input section.\n' % pad)
    va = C()
    for c in VERIFIED: va += per[c]
    P('The nine verified crates together: %d instructions, %d mnemonics, %d forms.\n' % (sum(va.values()), len({m for c in VERIFIED for m in mns[c]}), len(va)))

    P('## 2. How much of `crates/crypto` the most common forms cover\n')
    s, rank, cnt = coverage([(f.name, f.ins) for f in fns if f.col == 'crypto'], 'In the linked binary (what ships)')
    P(s)
    P('The forms in rank order (count): ' + ', '.join('%s (%d)' % (code(f), cnt[f]) for f in rank) + '.\n')
    obj = []
    for u in sorted(glob.glob(cdir + '/*.rcgu.o')): obj += [x for x in disasm(u) if x[1]]
    if not obj: die('no unit in ' + cdir)
    linked = {re.sub(r'\.llvm\.\d+$', '', f.sym) for f in fns}
    un = [x for x in obj if re.sub(r'\.llvm\.\d+$', '', x[0]) not in linked]
    s, orank, ocnt = coverage(obj, 'In the object code (`libcrypto`\'s units, before the linker drops what nothing calls)')
    P(s)
    P('%d of these functions, %d instructions, are not in the binary: ghost stubs of the Erase-mode compile and code nothing shipped calls.' % (len(un), sum(len(g) for _, g in un)))
    only = sorted(set(ocnt) - set(cnt))
    P('Forms only the object has: %s. Forms only the linked code has: %s.\n' % (', '.join(map(code, only)) or 'none', ', '.join(map(code, sorted(set(cnt) - set(ocnt)))) or 'none'))
    s, _, _ = coverage([(f.name, f.ins) for f in fns if f.col in VERIFIED], 'For comparison, all nine verified crates in the linked binary')
    P(s)

    P('## 3. Mnemonics, instruction sets, prefixes, address shapes\n')
    P(matrix(mns, 'mnemonic'))
    P('By instruction set:\n')
    P(matrix(exts, 'set'))
    P('- Every SIMD instruction is 128-bit SSE or SSE2 in the legacy encoding: no operand is `ymm`, `zmm`, `mm` or a mask register, and no mnemonic has a VEX or EVEX form.')
    P('- `tzcnt` is the only BMI instruction and nothing tests for BMI1 first. Its encoding is `rep bsf`: a CPU without BMI1 runs it as `bsf`, '
      'which differs in flags, and in the result for a zero source.\n')
    P('Absent from the whole binary (searched by mnemonic):\n')
    for k, l in ABSENT: P('- %s: %s' % (k, ' '.join(map(code, l.split()))))
    P('\nPrefixes (a prefix repeated in one instruction counts once; `data16`, `cs` other than on `nop` are listed below):\n')
    P(matrix(pre, 'prefix'))
    odd = C()
    for f in fns:
        for i in f.ins:
            if i.mn != 'nop' and any(x not in ('lock', 'rep') for x in i.pre): odd[(' '.join(i.pre + [i.mn]), f.col)] += 1
    P('Redundant prefixes on instructions other than `nop`: %s.\n' % (', '.join('%s %d in %s' % (code(k), n, c) for (k, c), n in sorted(odd.items())) or 'none'))
    P('Address shapes of memory operands (`lea` and `nop` not counted):\n')
    P(matrix(shp, 'shape', SHAPES))

    P('## 4. Indirect branches\n')
    P(matrix(kinds, 'branch'))
    P('How a register target is classed: every definition that reaches the branch along the function\'s own control flow (direct jumps, decoded jump '
      'tables, and landing pads entered from the calls their LSDA lists) is found; a `nop` that nothing reaches is alignment and is dropped. If each is a load from a GOT slot or the `lea` of a function, the target is '
      'fixed. This assumes callees keep the callee-saved registers, as the ABI requires. A table\'s length is read off its entries, so a decoded table may hold '
      'extra ones.\n')
    P('**Computed targets in our crates, `deps`, `os` and `std-inst`**, one line per site:\n')
    ours = [x for x in computed if x[0].col not in ('std-pre', 'C')]
    P(table(['column', 'function', 'branch', 'where the target comes from'],
            [[f.col, code(f.name), code(i.text), '; '.join(sorted('%s %s' % (a, code(b.name if isinstance(b, Fn) else b)) for a, b in o))]
             for f, i, o in sorted(ours, key=lambda x: (COLS.index(x[0].col), x[0].name, x[1].addr))], 4) if ours else 'None.\n')
    rest = C(f.own for f, _, _ in computed if f.col == 'std-pre')
    P('In `std-pre` there are %d, by crate: %s. In `C`: %d.\n' % (sum(rest.values()), ', '.join('%s %d' % x for x in sorted(rest.items())), sum(f.col == 'C' for f, _, _ in computed)))
    P('**Jump tables** (`movsxd` of a 32-bit offset from `.rodata`, `add` the table\'s address, `jmp r64`), outside `std-pre`:\n')
    tb = collections.defaultdict(int)
    for f, i, n in tables:
        if f.col != 'std-pre': tb[(COLS.index(f.col), f.name)] += 1
    P(table(['column', 'function', 'tables'], [[COLS[c], code(n), k] for (c, n), k in sorted(tb.items())], 2) if tb else 'None.\n')

    P('## 5. Calls out of the verified crates\n')
    P('Every callee outside the nine verified crates, with the number of call sites per calling crate (tail jumps and the fixed register calls of section 4 '
      'included; a register call that several fixed targets reach counts for each). Imported C functions first.\n')
    def group(pred):
        r = []
        for t, cs in edges.items():
            col = t.col if isinstance(t, Fn) else 'libc/libgcc_s'
            if col in VERIFIED: continue
            by = C()
            for f, n in cs.items():
                if pred(f): by[f.col] += n
            if by: r.append((col, t.name if isinstance(t, Fn) else t, by))
        m = collections.OrderedDict()
        for col, n, by in sorted(r, key=lambda x: (x[0] != 'libc/libgcc_s', COLS.index(x[0]) if x[0] in COLS else -1, x[1])):
            m.setdefault((col, n), C()).update(by)
        return m
    g = group(lambda f: f.col in VERIFIED)
    P(table(['callee in', 'callee', 'sites'] + VERIFIED, [[c, code(n), sum(by.values())] + [z(by[v]) for v in VERIFIED] for (c, n), by in g.items()], 2))
    P('%d callees, %d call sites. Unwinding is a further way out: `_Unwind_Resume` above ends a landing pad, and landing pads are entered from libgcc_s.\n' % (len(g), sum(sum(b.values()) for b in g.values())))

    P('## 6. System calls\n')
    P('The binary has no `syscall`, `sysenter` or `int` instruction: every system call is made inside libc.so.6, through these %d imports (PLT and GOT), by '
      'the column that calls them. `syscall` here is libc\'s function of that name. An import with no call site is only referenced: its address is taken, or only the C start files name it.\n' % len(set(und.values())))
    im = {n: C() for n in set(und.values())}
    for t, cs in edges.items():
        if not isinstance(t, Fn):
            for f, n in cs.items(): im[t][f.col] += n
    P(table(['import', 'sites', 'called from'], [[code(n), z(sum(im[n].values())), ', '.join('%s %d' % (c, im[n][c]) for c in COLS if im[n][c])] for n in sorted(im)], 3))

    P('## 7. Atomics and fences\n')
    at = C()
    for f in fns:
        for i in f.ins:
            if 'lock' in i.pre or i.mn == 'xchg' and i.shapes: at[(f.col, f.name, i.form)] += 1
    P('No fence instruction (section 3). Locked instructions, and `xchg` with memory, which locks without the prefix:\n')
    af = {c: C() for c in COLS}
    for (c, n, fo), k in at.items(): af[c][fo] += k
    P(matrix(af, 'form'))
    vf = sorted((COLS.index(c), n, fo, k) for (c, n, fo), k in at.items() if c not in ('std-pre', 'C'))
    P('Outside `std-pre`: %s\n' % ('none.' if not vf else '\n\n' + table(['column', 'function', 'form', 'count'], [[COLS[c], code(n), code(fo), k] for c, n, fo, k in vf], 3)))
    P('Atomic loads and stores weaker than a sequentially consistent store compile to plain `mov` and cannot be told apart here. `pause`: %d, by column: %s.\n' % (
        tot['pause'], ', '.join('%s %d' % (c, per[c]['pause']) for c in COLS if per[c]['pause']) or 'none'))

    P('## 8. Timing that can depend on data\n')
    P('What the sources say, then the counts. The classes are this inventory\'s; it measured no timing.\n')
    P('- Intel (document 370550-001, USER_DOITM and SUP_DOITM, https://cdrdv2-public.intel.com/932747/spec-user-doitm-sup-doitm-x86-intel1-932747-0001-20261112.pdf): '
      'the instructions of its data-operand-independent-timing (DOIT) list have timing independent of their data when a mode is enabled, by an MSR bit (§3.1.1). For '
      'SHL, SHR, SAR, SHLD, SHRD, ROL and ROR a count of zero may time differently from a nonzero one; REP STOS leaves the list (§3.1.3).')
    P('- The DOIT list itself was **not read** (Intel\'s page refuses automated requests), so which mnemonics of this binary are on it is open. Nothing here was checked for AMD.')
    P('- `docs/crypto-binary-audit.md` names `mul` on old CPUs and searched crypto for division, bit scans and `rep`.\n')
    def lat(i):
        if i.mn in ('div', 'idiv'): return 'division: dividend and divisor'
        if i.mn in SHIFT and i.ops[-1] == 'cl': return 'shift or rotate by `cl`: a zero count'
        if 'rep' in i.pre: return '`rep` string: count, addresses, alignment'
        if i.mn in ('bsf', 'bsr', 'tzcnt'): return 'bit scan: `bsf`, `bsr`, `tzcnt`'
        if i.mn in ('mul', 'imul', 'pmuludq'): return 'multiplication (old CPUs)'
        if i.mn in JCC: return 'conditional jump: flags'
        if i.mn in CMOV: return '`cmovcc` (a data dependency, not a branch)'
        if i.mn in SET: return '`setcc`'
    lt, lf = {c: C() for c in COLS}, collections.defaultdict(C)
    for f in fns:
        for i in f.ins:
            k = lat(i)
            if k: lt[f.col][k] += 1
            if k and f.col not in ('std-pre', 'C') and k[0] in 'dsrb`' and not k.startswith(('`cmov', '`set')): lf[k][(COLS.index(f.col), f.name, i.form)] += 1
    t = C()
    for c in COLS: t += lt[c]
    P(table(['class: what it may depend on', 'all'] + COLS, [[k, t[k]] + [z(lt[c][k]) for c in COLS] for k in sorted(t, key=lambda k: (-t[k], k))]))
    P('Memory accesses depend on their address through the caches: every memory operand of section 3, `lea` and `nop` excepted. No floating-point arithmetic occurs.\n')
    P('Division, bit scans, `rep` and shifts by `cl` outside `std-pre`:\n')
    P(table(['class', 'column', 'function', 'form', 'count'], [[k.split(':')[0], COLS[c], code(n), code(fo), x] for k in sorted(lf) for (c, n, fo), x in sorted(lf[k].items())
                                                              if not k.startswith('conditional')], 4))
    P('Out of line, the `mem*` functions of libc run on whatever crypto passes them: sites in section 5, code in section 10.\n')

    P('## 9. Every form\n')
    P(matrix(per, 'form'))

    P('## 10. The shared libraries (this build host\'s; not shipped)\n')
    P('The process also runs the code of these files and the kernel\'s vDSO, all from the host it is deployed on. Figures are for the build host\'s copies, whole '
      'files, by linear disassembly.\n')
    ld = run('ldd', binary)
    rows, ifn = [], []
    for n in need:
        m = re.search(r'(?m)(\S*/%s)(?: |$)' % re.escape(n), ld)
        if not m: die('ldd does not resolve ' + n)
        path, c, mn, ymm, zmm = m.group(1), 0, C(), 0, 0
        for l in run('objdump', '-d', '-M', 'intel', '--no-show-raw-insn', path).split('\n'):
            q = re.match(r'\s+[0-9a-f]+:\t(.*)$', l)
            if not q: continue
            w = q.group(1).split()
            while len(w) > 1 and w[0] in PREFIX: w.pop(0)
            c += 1; mn[w[0]] += 1
            ymm += 'ymm' in q.group(1); zmm += 'zmm' in q.group(1)
        rows.append([code(n), c, len(mn)] + [mn[x] for x in ('syscall', 'cpuid', 'xgetbv', 'rdtsc')] + [ymm, zmm])
        for l in run('readelf', '--dyn-syms', '-W', path).split('\n'):
            w = l.split()
            if len(w) >= 8 and w[3] == 'IFUNC' and w[6] != 'UND' and '@@' in w[7] and w[7].split('@')[0] in im: ifn.append(w[7].replace('@@', '@'))
    P(table(['library', 'instructions', 'mnemonics', '`syscall`', '`cpuid`', '`xgetbv`', '`rdtsc`', 'with `ymm`', 'with `zmm`'], rows))
    v = re.search(r'GNU C Library.*', run('strings', re.search(r'(\S*/libc\.so\.6)', ld).group(1)))
    P('libc: %s. Imports of the binary that this libc defines as IFUNC (the loader picks an implementation by CPU features): %s.' % (v.group().rstrip('.') if v else 'version unknown', ', '.join(map(code, sorted(set(ifn)))) or 'none'))
    ver = lambda d, k: sum(d[c][k] for c in VERIFIED)
    cf = lambda d, k: d['crypto'][k]
    ck = [k for c in COLS for k in kinds[c] if 'computed target' in k]
    topf = lambda n: pct(sum(cnt[f] for f in rank[:n]), sum(cnt.values()))
    fv = [(f, i) for f in fns if f.col in VERIFIED for i in f.ins]
    fsv = sum(any('fs:' in o for o in i.ops) for _, i in fv)
    lockv = sum('lock' in i.pre or i.mn == 'xchg' and bool(i.shapes) for _, i in fv)
    repv = sum('rep' in i.pre for _, i in fv)
    scanv = sum(i.mn in ('bsf', 'bsr', 'tzcnt') for _, i in fv)
    divv = C(f.col for f, i in fv if i.mn in ('div', 'idiv'))
    lst = lambda c: ', '.join('%s %d' % (k, c[k]) for k in COLS if c[k]) or 'none'
    out[mark:mark] = ['## 0. Summary\n',
        '- `crypto` in the binary: %d instructions, %d mnemonics, %d forms. The 20 most common forms cover %s, 50 cover %s, 100 cover %s (section 2). The nine verified crates: %d instructions, %d mnemonics, %d forms.' % (
            sum(cnt.values()), len(mns['crypto']), len(rank), topf(20), topf(50), topf(100), sum(va.values()), len({m for c in VERIFIED for m in mns[c]}), len(va)),
        '- SIMD: SSE and SSE2 only. `crypto` has %d such instructions, the verified crates %d. No AES, SHA or carry-less multiply instruction in the binary (section 3).' % (
            cf(exts, 'SSE') + cf(exts, 'SSE2'), ver(exts, 'SSE') + ver(exts, 'SSE2')),
        '- Indirect branches in the verified crates, other than `ret`: %d through a GOT slot, %d through a register that only fixed addresses reach, %d jump tables (crypto: %d), %d with a computed target (section 4).' % (
            ver(kinds, 'call m64: through the GOT') + ver(kinds, 'jmp m64: through the GOT'), sum(ver(kinds, '%s r64: only fixed addresses reach it (GOT or lea)' % m) for m in ('call', 'jmp')),
            ver(kinds, 'jmp r64: jump table'), cf(kinds, 'jmp r64: jump table'), sum(ver(kinds, k) for k in set(ck))),
        '- In the verified crates: %d locked instructions, %d `rep` strings, %d bit scans, %d accesses through `fs`. Division: %s. Shifts by `cl`: %s (sections 7, 8).' % (
            lockv, repv, scanv, fsv, lst(divv), lst(C(f.col for f, i in fv if i.mn in SHIFT and i.ops[-1] == 'cl'))),
        '- No `syscall` and no fence instruction in the binary. libc.so.6 and libgcc_s.so.1 are loaded at run time and are not part of it; the verified crates call %s in them (sections 5, 6, 10).\n' % (
            ', '.join(code(n) for c, n in g if c == 'libc/libgcc_s'))]
    print('\n'.join(x.rstrip() if x == '' else x for x in out))


if len(sys.argv) != 4: die('usage: x86_inventory.py BINARY MAP CRYPTO_DIR')
main(*sys.argv[1:])
