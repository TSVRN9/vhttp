//! The exec side of `elf::read_elf` (docs/x86/design.md §6): phase ctasm's verified reader (18ce0032), which proves
//! `elf::elf_image` of what it returns. Any file it does not fully understand is `None`.
#[cfg(verus_keep_ghost)]
use crate::elf::*;
use crate::elf::{Image, Rel, RelKind, Seg, Sym};
use vstd::prelude::*;

verus! {

pub fn rd2(b: &[u8], o: usize) -> (v: u16)
    requires o + 2 <= b.len(),
    ensures v as int == le2(b@, o as int),
{
    b[o] as u16 + 0x100u16 * (b[o + 1] as u16)
}

pub fn rd4(b: &[u8], o: usize) -> (v: u32)
    requires o + 4 <= b.len(),
    ensures v as int == le4(b@, o as int),
{
    rd2(b, o) as u32 + 0x1_0000u32 * (rd2(b, o + 2) as u32)
}

pub fn rd8(b: &[u8], o: usize) -> (v: u64)
    requires o + 8 <= b.len(),
    ensures v as int == le8(b@, o as int),
{
    rd4(b, o) as u64 + 0x1_0000_0000u64 * (rd4(b, o + 4) as u64)
}

/// `x` as a `usize`, for an `x` inside the file.
fn us(x: u64, len: usize) -> (r: usize)
    requires x <= len as u64,
    ensures r as int == x as int, r <= len,
{
    x as usize
}

/// Section header field readers.
fn sh4(b: &[u8], i: usize, o: usize) -> (v: u32)
    requires hdr_ok(b@), i < shnum(b@), o <= 60,
    ensures v as int == le4(b@, sh_at(b@, i as int) + o as int),
{
    rd4(b, shoff_x(b) + 64 * i + o)
}

fn sh8(b: &[u8], i: usize, o: usize) -> (v: u64)
    requires hdr_ok(b@), i < shnum(b@), o <= 56,
    ensures v as int == le8(b@, sh_at(b@, i as int) + o as int),
{
    rd8(b, shoff_x(b) + 64 * i + o)
}

fn shoff_x(b: &[u8]) -> (v: usize)
    requires hdr_ok(b@),
    ensures v as int == shoff(b@), v + 64 * shnum(b@) <= b.len(),
{
    us(rd8(b, 40), b.len())
}

fn shnum_x(b: &[u8]) -> (v: usize)
    requires hdr_ok(b@),
    ensures v as int == shnum(b@),
{
    rd2(b, 60) as usize
}

fn check_hdr(b: &[u8]) -> (ok: bool)
    ensures ok ==> hdr_ok(b@),
{
    if b.len() < 64 { return false; }
    if b[0] != 0x7f || b[1] != 0x45 || b[2] != 0x4c || b[3] != 0x46 || b[4] != 2 || b[5] != 1 || b[6] != 1 { return false; }
    if (rd2(b, 16) != 3 && rd2(b, 16) != 2) || rd2(b, 18) != 62 || rd4(b, 20) != 1 { return false; }
    if rd2(b, 52) != 64 || rd2(b, 54) != 56 || rd2(b, 58) != 64 { return false; }
    let phoff = rd8(b, 32);
    let shoff = rd8(b, 40);
    let phnum = rd2(b, 56) as u64;
    let shnum = rd2(b, 60) as u64;
    let len = b.len() as u64;
    phoff <= len && 56 * phnum <= len - phoff && shoff <= len && 64 * shnum <= len - shoff
}

/// The first NUL in `[p, hi)`.
fn find_nul(b: &[u8], p: usize, hi: usize) -> (r: Option<usize>)
    requires hi <= b.len(),
    ensures r matches Some(e) ==> nul_pos(b@, p as int, hi as int) == Some(e as int) && p <= e < hi,
{
    let mut i = p;
    while i < hi
        invariant hi <= b.len(), p <= i || p > hi, nul_pos(b@, p as int, hi as int) == nul_pos(b@, i as int, hi as int),
        decreases hi - i,
    {
        if b[i] == 0 { return Some(i); }
        i += 1;
    }
    None
}

proof fn lemma_segs_push(v: Seq<Seg>, x: Seg)
    ensures segs_v(v.push(x)) == segs_v(v).push(seg_v(x)),
{
    assert(segs_v(v.push(x)) =~= segs_v(v).push(seg_v(x)));
}

proof fn lemma_syms_push(v: Seq<Sym>, x: Sym)
    ensures syms_v(v.push(x)) == syms_v(v).push(sym_v(x)),
{
    assert(syms_v(v.push(x)) =~= syms_v(v).push(sym_v(x)));
}

proof fn lemma_rels_push(v: Seq<Rel>, x: Rel)
    ensures rels_v(v.push(x)) == rels_v(v).push(rel_v(x)),
{
    assert(rels_v(v.push(x)) =~= rels_v(v).push(rel_v(x)));
}

/// The fields of program header `i`, which lies at `pos`.
fn ph_x(b: &[u8], pos: usize, Ghost(i): Ghost<int>) -> (r: (u32, u32, u64, u64, u64, u64))
    requires pos + 56 <= b@.len(), ph_at(b@, i) == pos,
    ensures
        r.0 == ph_type(b@, i), r.1 == ph_flags(b@, i), r.2 as int == ph_off(b@, i), r.3 as int == ph_vaddr(b@, i), r.4 as int == ph_filesz(b@, i), r.5 as int == ph_memsz(b@, i),
{
    let len = b.len();
    assert(pos + 56 <= len);
    (rd4(b, pos), rd4(b, pos + 4), rd8(b, pos + 8), rd8(b, pos + 16), rd8(b, pos + 32), rd8(b, pos + 40))
}

/// The `PT_LOAD` segments and the RELRO range.
fn read_segs(b: &[u8]) -> (r: Option<(Vec<Seg>, u64, u64)>)
    requires hdr_ok(b@),
    ensures r matches Some((segs, lo, hi)) ==> {
        &&& forall|i: int| 0 <= i < phnum(b@) ==> #[trigger] ph_ok(b@, i)
        &&& relro_cnt(b@, phnum(b@) as nat) <= 1
        &&& lo as int == relro_lo(b@, phnum(b@) as nat) && hi as int == relro_hi(b@, phnum(b@) as nat)
        &&& segs_v(segs@) == load_segs(b@, phnum(b@) as nat)
    },
{
    let pho = us(rd8(b, 32), b.len());
    let phn = rd2(b, 56) as usize;
    let len = b.len();
    let mut segs: Vec<Seg> = Vec::new();
    let mut cnt: u64 = 0;
    let mut lo: u64 = 0;
    let mut hi: u64 = 0;
    let mut i: usize = 0;
    let mut pos: usize = pho;
    while i < phn
        invariant
            hdr_ok(b@), len == b@.len(), pho as int == phoff(b@), phn as int == phnum(b@), i <= phn,
            pos as int == phoff(b@) + 56 * i,
            forall|j: int| 0 <= j < i ==> #[trigger] ph_ok(b@, j),
            segs_v(segs@) == load_segs(b@, i as nat),
            cnt as int == relro_cnt(b@, i as nat), cnt <= 1,
            lo as int == relro_lo(b@, i as nat), hi as int == relro_hi(b@, i as nat),
        decreases phn - i,
    {
        proof { assert(ph_at(b@, i as int) == pos as int); }
        let (ty, flags, off, va, fsz, msz) = ph_x(b, pos, Ghost(i as int));
        if ty == 1 {
            if off > len as u64 || fsz > len as u64 - off || fsz > msz || msz > u64::MAX - va { return None; }
            let ghost old = segs@;
            let sl = vstd::slice::slice_subrange(b, us(off, len), us(off + fsz, len));
            let data = vstd::slice::slice_to_vec(sl);
            let s = Seg { vaddr: va, data, memsz: msz, r: flags & 4 != 0, w: flags & 2 != 0, x: flags & 1 != 0 };
            proof {
                assert(seg_v(s) == seg_of(b@, i as int));
                lemma_segs_push(old, s);
            }
            segs.push(s);
        } else if ty == 0x6474e552 {
            if msz > u64::MAX - va || cnt >= 1 { return None; }
            cnt = 1;
            lo = va;
            hi = va + msz;
        }
        proof { assert(ph_ok(b@, i as int)); }
        i += 1;
        pos += 56;
    }
    Some((segs, lo, hi))
}

/// The unique `SHT_SYMTAB` section, with `symtab_ok`.
fn find_symtab(b: &[u8]) -> (r: Option<usize>)
    requires hdr_ok(b@),
    ensures r matches Some(sy) ==> {
        &&& symtab_ok(b@, sy as int)
        &&& forall|j: int| 0 <= j < shnum(b@) && j != sy ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB
    },
{
    let n = shnum_x(b);
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            hdr_ok(b@), n as int == shnum(b@), i <= n,
            match found {
                Some(sy) => sy < i && sh_type(b@, sy as int) == SHT_SYMTAB
                    && forall|j: int| 0 <= j < i && j != sy ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB,
                None => forall|j: int| 0 <= j < i ==> #[trigger] sh_type(b@, j) != SHT_SYMTAB,
            },
        decreases n - i,
    {
        if sh4(b, i, 4) == 2 {
            if found.is_some() { return None; }
            found = Some(i);
        }
        i += 1;
    }
    let sy = found?;
    // symtab_ok
    let len = b.len() as u64;
    if sh8(b, sy, 56) != 24 { return None; }
    let sz = sh8(b, sy, 32);
    let off = sh8(b, sy, 24);
    if sz % 24 != 0 || off > len || sz > len - off { return None; }
    let l = sh4(b, sy, 40) as usize;
    if l >= n || sh4(b, l, 4) != 3 { return None; }
    let loff = sh8(b, l, 24);
    let lsz = sh8(b, l, 32);
    if loff > len || lsz > len - loff { return None; }
    Some(sy)
}

fn read_syms(b: &[u8], sy: usize) -> (r: Option<Vec<Sym>>)
    requires hdr_ok(b@), symtab_ok(b@, sy as int),
    ensures r matches Some(v) ==> {
        &&& forall|j: int| 0 <= j < sh_size(b@, sy as int) / 24 ==> #[trigger] sym_valid(b@, sy as int, j)
        &&& syms_v(v@) == sym_seq(b@, sy as int, (sh_size(b@, sy as int) / 24) as nat)
    },
{
    let len = b.len();
    let off = us(sh8(b, sy, 24), len);
    let size = us(sh8(b, sy, 32), len);
    let l = sh4(b, sy, 40) as usize;
    let stroff = us(sh8(b, l, 24), len);
    let strsz = us(sh8(b, l, 32), len);
    let cnt = size / 24;
    let mut v: Vec<Sym> = Vec::new();
    let mut j: usize = 0;
    let mut pos: usize = off;
    while j < cnt
        invariant
            hdr_ok(b@), symtab_ok(b@, sy as int), off as int == sh_off(b@, sy as int), size as int == sh_size(b@, sy as int),
            l as int == sh_link(b@, sy as int), stroff as int == sh_off(b@, l as int), strsz as int == sh_size(b@, l as int),
            strtab_ok(b@, l as int),
            cnt == size / 24, size % 24 == 0, off + size <= b.len(), stroff + strsz <= b.len(), j <= cnt,
            pos as int == off + 24 * j,
            forall|k: int| 0 <= k < j ==> #[trigger] sym_valid(b@, sy as int, k),
            syms_v(v@) == sym_seq(b@, sy as int, j as nat),
        decreases cnt - j,
    {
        let nm = rd4(b, pos) as usize;
        let info = b[pos + 4];
        let other = b[pos + 5];
        let shndx = rd2(b, pos + 6);
        let val = rd8(b, pos + 8);
        let sz = rd8(b, pos + 16);
        proof { assert(pos as int == sy_at(b@, sy as int, j as int)); }
        if (info & 0xf) == 2 && shndx != 0 {
            if nm >= strsz { return None; }
            let e = match find_nul(b, stroff + nm, stroff + strsz) { Some(e) => e, None => { return None; } };
            let ghost old = v@;
            let name = vstd::slice::slice_to_vec(vstd::slice::slice_subrange(b, stroff + nm, e));
            let s = Sym { name, value: val, size: sz, global: (info >> 4) == 1, default_vis: (other & 3) == 0 };
            proof {
                assert(sym_v(s) == sym_of(b@, sy as int, j as int));
                lemma_syms_push(old, s);
            }
            v.push(s);
        }
        proof { assert(sym_valid(b@, sy as int, j as int)); }
        j += 1;
        pos += 24;
    }
    Some(v)
}

/// The rela section `i`, if `is_rela`: checks `rela_ok` (a bool for the caller to act on).
fn check_rela(b: &[u8], i: usize) -> (ok: bool)
    requires hdr_ok(b@), i < shnum(b@),
    ensures ok ==> rela_ok(b@, i as int),
{
    let n = shnum_x(b);
    let len = b.len() as u64;
    if sh8(b, i, 56) != 24 { return false; }
    let sz = sh8(b, i, 32);
    let off = sh8(b, i, 24);
    if sz % 24 != 0 || off > len || sz > len - off { return false; }
    let d = sh4(b, i, 40) as usize;
    if d >= n || sh4(b, d, 4) != 11 || sh8(b, d, 56) != 24 { return false; }
    let dsz = sh8(b, d, 32);
    let doff = sh8(b, d, 24);
    if dsz % 24 != 0 || doff > len || dsz > len - doff { return false; }
    let l = sh4(b, d, 40) as usize;
    if l >= n || sh4(b, l, 4) != 3 { return false; }
    let loff = sh8(b, l, 24);
    let lsz = sh8(b, l, 32);
    loff <= len && lsz <= len - loff
}

/// Append the entries of relocation section `i` (`is_rela`, `rela_ok`).
fn read_sec(b: &[u8], i: usize, v: &mut Vec<Rel>) -> (ok: bool)
    requires hdr_ok(b@), i < shnum(b@), is_rela(b@, i as int), rela_ok(b@, i as int),
    ensures
        ok ==> {
            &&& forall|e: int| 0 <= e < sh_size(b@, i as int) / 24 ==> #[trigger] rel_ent_ok(b@, i as int, e)
            &&& rels_v(final(v)@) == rels_v(old(v)@) + sec_rels(b@, i as int, (sh_size(b@, i as int) / 24) as nat)
        },
{
    let len = b.len();
    let off = us(sh8(b, i, 24), len);
    let size = us(sh8(b, i, 32), len);
    let d = sh4(b, i, 40) as usize;
    let doff = us(sh8(b, d, 24), len);
    let dcnt = us(sh8(b, d, 32), len) / 24;
    let l = sh4(b, d, 40) as usize;
    let stroff = us(sh8(b, l, 24), len);
    let strsz = us(sh8(b, l, 32), len);
    let cnt = size / 24;
    let ghost base = rels_v(old(v)@);
    let mut e: usize = 0;
    let mut pos: usize = off;
    while e < cnt
        invariant
            hdr_ok(b@), i < shnum(b@), rela_ok(b@, i as int), len == b@.len(),
            off as int == sh_off(b@, i as int), size as int == sh_size(b@, i as int),
            d as int == sh_link(b@, i as int), doff as int == sh_off(b@, d as int),
            dcnt as int == sh_size(b@, d as int) / 24, doff + 24 * dcnt <= len,
            l as int == sh_link(b@, d as int), stroff as int == sh_off(b@, l as int),
            strsz as int == sh_size(b@, l as int), stroff + strsz <= len,
            cnt == size / 24, size % 24 == 0, off + size <= len, e <= cnt, pos as int == off + 24 * e,
            forall|k: int| 0 <= k < e ==> #[trigger] rel_ent_ok(b@, i as int, k),
            rels_v(v@) == base + sec_rels(b@, i as int, e as nat),
        decreases cnt - e,
    {
        let ro = rd8(b, pos);
        let info = rd8(b, pos + 8);
        let ad = rd8(b, pos + 16);
        let typ = info & 0xffff_ffff;
        let sym = info >> 32;
        proof {
            assert(pos as int == re_at(b@, i as int, e as int));
            assert(typ == r_type(b@, i as int, e as int) && sym == r_sym(b@, i as int, e as int));
        }
        let kind = if typ == 8 { RelKind::Relative } else if typ == 6 { RelKind::GlobDat }
            else if typ == 7 { RelKind::JumpSlot } else if typ == 37 { RelKind::Irelative } else { return false; };
        proof { assert(rkind(typ) is Some && kind == rkind_of(b@, i as int, e as int)); }
        let named = !matches!(kind, RelKind::Relative) && sym != 0;
        proof { assert(named == rel_named(b@, i as int, e as int)); }
        let name: Vec<u8> = if named {
            if sym >= dcnt as u64 { return false; }
            let dpos = doff + 24 * (sym as usize);
            let nm = rd4(b, dpos) as usize;
            if nm >= strsz { return false; }
            let en = match find_nul(b, stroff + nm, stroff + strsz) { Some(x) => x, None => { return false; } };
            proof {
                assert(dpos as int == dent_at(b@, i as int, e as int));
                assert(nm as int == le4(b@, dent_at(b@, i as int, e as int)));
                assert(stroff as int + nm as int == rname_lo(b@, i as int, e as int));
                assert(stroff as int + strsz as int == rname_hi(b@, i as int));
            }
            vstd::slice::slice_to_vec(vstd::slice::slice_subrange(b, stroff + nm, en))
        } else { Vec::new() };
        let ghost old_v = v@;
        let r = Rel { off: ro, kind, sym: name, addend: ad as i64 };
        proof {
            assert(rel_ent_ok(b@, i as int, e as int));
            assert(rel_v(r) == rel_of(b@, i as int, e as int));
            lemma_rels_push(old_v, r);
            assert(base + sec_rels(b@, i as int, (e + 1) as nat)
                =~= (base + sec_rels(b@, i as int, e as nat)).push(rel_of(b@, i as int, e as int)));
        }
        v.push(r);
        e += 1;
        pos += 24;
    }
    true
}

fn read_rels(b: &[u8]) -> (r: Option<Vec<Rel>>)
    requires hdr_ok(b@),
    ensures r matches Some(v) ==> {
        &&& forall|i: int| 0 <= i < shnum(b@) && #[trigger] is_rela(b@, i) ==> {
            &&& rela_ok(b@, i)
            &&& forall|e: int| 0 <= e < sh_size(b@, i) / 24 ==> #[trigger] rel_ent_ok(b@, i, e)
        }
        &&& forall|i: int| 0 <= i < shnum(b@) ==> !#[trigger] unread_rel(b@, i)
        &&& rels_v(v@) == all_rels(b@, shnum(b@) as nat)
    },
{
    let n = shnum_x(b);
    let mut v: Vec<Rel> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            hdr_ok(b@), n as int == shnum(b@), i <= n,
            forall|k: int| 0 <= k < i ==> !#[trigger] unread_rel(b@, k),
            forall|k: int| 0 <= k < i && #[trigger] is_rela(b@, k) ==> {
                &&& rela_ok(b@, k)
                &&& forall|e: int| 0 <= e < sh_size(b@, k) / 24 ==> #[trigger] rel_ent_ok(b@, k, e)
            },
            rels_v(v@) == all_rels(b@, i as nat),
        decreases n - i,
    {
        let ty = sh4(b, i, 4);
        let fl = sh8(b, i, 8);
        proof { assert(ty == sh_type(b@, i as int) && fl == sh_flags(b@, i as int)); }
        if (ty == 9 || ty == 19) && (fl & 2) != 0 { return None; }
        proof { assert(!unread_rel(b@, i as int)); }
        if ty == 4 && (fl & 2) != 0 {
            if !check_rela(b, i) { return None; }
            if !read_sec(b, i, &mut v) { return None; }
        }
        i += 1;
    }
    Some(v)
}

/// Every RELATIVE slot is inside a segment's memory.
fn rels_in_segs(segs: &Vec<Seg>, rels: &Vec<Rel>) -> (ok: bool)
    ensures ok ==> forall|k: int| 0 <= k < rels@.len() ==> #[trigger] rel_in_segs(segs@, rels@[k]),
{
    let mut k: usize = 0;
    while k < rels.len()
        invariant forall|q: int| 0 <= q < k ==> #[trigger] rel_in_segs(segs@, rels@[q]), k <= rels@.len(),
        decreases rels@.len() - k,
    {
        if matches!(rels[k].kind, RelKind::Relative) {
            let mut found = false;
            let mut s: usize = 0;
            while s < segs.len()
                invariant
                    s <= segs@.len(), k < rels@.len(),
                    found ==> exists|q: int| 0 <= q < segs@.len() && #[trigger] segs@[q].vaddr <= rels@[k as int].off
                        && rels@[k as int].off as int + 8 <= segs@[q].vaddr as int + segs@[q].memsz as int,
                decreases segs@.len() - s,
            {
                let sg = &segs[s];
                if sg.vaddr <= rels[k].off && (rels[k].off - sg.vaddr) as u128 + 8 <= sg.memsz as u128 {
                    found = true;
                    proof { assert(segs@[s as int].vaddr <= rels@[k as int].off); }
                }
                s += 1;
            }
            if !found { return false; }
        }
        proof { assert(rel_in_segs(segs@, rels@[k as int])); }
        k += 1;
    }
    true
}

/// The image, from the file's bytes.
pub fn read_image(b: &[u8]) -> (r: Option<Image>)
    ensures r matches Some(img) ==> elf_image(b@, img),
{    if !check_hdr(b) { return None; }
    let (segs, lo, hi) = read_segs(b)?;
    let sy = find_symtab(b)?;
    let syms = read_syms(b, sy)?;
    let rels = read_rels(b)?;
    if !rels_in_segs(&segs, &rels) { return None; }
    let img = Image { fixed: rd2(b, 16) == 2, segs, syms, rels, relro_lo: lo, relro_hi: hi };
    proof {
        assert(symtab_ok(b@, sy as int));
    }
    Some(img)
}

} // verus!
