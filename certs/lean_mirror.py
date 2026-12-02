"""Exact Python mirror of the Lean typed-certificate checker (`ThomsonN5/CertT.lean`, `Cert.lean`, `CertF.lean`,
`SlabHead.lean`) and a parser for certificate data modules in the N = 7 / N = 5 Lean format.

Everything is exact integer arithmetic.  Polynomials in (u, v, t) are dicts {(a, b, c): int}.
`nring` is the ring size: 5 reproduces the N = 7 checker (used to validate this mirror against the shipped N = 7
certificates), 3 is the N = 5 checker of `ThomsonN5/CertT.lean`.

usage (self-test on the frozen N = 7 slab s98_96):
    uv run python lean_mirror.py n7
usage (check an emitted N = 5 module):
    uv run python lean_mirror.py <path/to/Module.lean>
"""
import re, sys, os
from math import comb

# ---------------------------------------------------------------- polynomials
def padd(p, q):
    r = dict(p)
    for k, v in q.items():
        w = r.get(k, 0) + v
        if w: r[k] = w
        else: r.pop(k, None)
    return r

def pscale(a, p):
    return {k: a * v for k, v in p.items()} if a else {}

def psub(p, q): return padd(p, pscale(-1, q))

def pmul(p, q):
    r = {}
    for (a, b, c), v in p.items():
        for (d, e, f), w in q.items():
            k = (a + d, b + e, c + f); r[k] = r.get(k, 0) + v * w
    return {k: v for k, v in r.items() if v}

def pconst(n): return {(0, 0, 0): n} if n else {}
def pmon(a, b, c): return {(a, b, c): 1}
U, V, T = pmon(1, 0, 0), pmon(0, 1, 0), pmon(0, 0, 1)

def sbst(i, j, k, p):
    """Lean `sbst i j k`: substitute variables with codes (i, j, k) (0,1,2 = u,v,t; else 1) for (u, v, t)."""
    r = {}
    for (a, b, d), v in p.items():
        e = [0, 0, 0]
        for code, ex in ((i, a), (j, b), (k, d)):
            if code < 3: e[code] += ex
        key = tuple(e); r[key] = r.get(key, 0) + v
    return {k: v for k, v in r.items() if v}

_q3 = {}
def q3(k):
    """Lean `q3E`: Q_0 = 1, Q_1 = t - uv, Q_{k+2} = 2 (t - uv) Q_{k+1} - (1 - u^2)(1 - v^2) Q_k."""
    if k not in _q3:
        if k == 0: _q3[k] = pconst(1)
        elif k == 1: _q3[k] = psub(T, pmul(U, V))
        else:
            w = pmul(psub(pconst(1), pmul(U, U)), psub(pconst(1), pmul(V, V)))
            _q3[k] = psub(pmul(pscale(2, q3(1)), q3(k - 1)), pmul(w, q3(k - 2)))
    return _q3[k]

# ---------------------------------------------------------------- blocks
def unpackI(B, n, x):
    mask = (1 << B) - 1; off = 1 << (B - 1)
    return [((x >> (B * i)) & mask) - off for i in range(n)]

def unpackM(B, cols, rows, x):
    mask = (1 << (B * cols)) - 1
    return [unpackI(B, cols, (x >> (B * cols * i)) & mask) for i in range(rows)]

def packI(B, vals):
    off = 1 << (B - 1); x = 0
    for i, v in enumerate(vals):
        f = v + off
        assert 0 <= f < (1 << B), ('field overflow', B, v)
        x |= f << (B * i)
    return x

def packM(B, rows):
    cols = len(rows[0]) if rows else 0; x = 0
    for i, row in enumerate(rows):
        assert len(row) == cols
        x |= packI(B, row) << (B * cols * i)
    return x

class Blk:
    def __init__(s, d, l, D): s.d, s.l, s.D = d, l, D
    def dq(s, q): return s.d[q] if q < len(s.d) else 0
    def lq(s, q, a): return s.l[q][a] if q < len(s.l) and a < len(s.l[q]) else 0
    def del_(s, a, c): return s.D[a][c] if a < len(s.D) and c < len(s.D[a]) else 0
    def ent(s, r, a, c): return sum(s.dq(q) * s.lq(q, a) * s.lq(q, c) for q in range(r)) + s.del_(a, c)
    def mat(s, r): return [[s.ent(r, a, c) for c in range(r)] for a in range(r)]
    def ok(s, r):
        """Lean `Blk.ok r`: pivots >= 0, Delta symmetric and diagonally dominant (indices < r)."""
        for i in range(r):
            if s.dq(i) < 0: return False
            if any(s.del_(i, j) != s.del_(j, i) for j in range(r)): return False
            if sum(abs(s.del_(i, j)) for j in range(r) if j != i) > s.del_(i, i): return False
        return True
    def okF(s, r):
        """Lean `okF r b` (list-traversal form).  Stricter on shapes than `ok`; equal for well-formed data."""
        if any(x < 0 for x in s.d): return False
        if [row[:r] for row in s.D] != [[(row[i] if i < len(row) else 0) for row in s.D] for i in range(r)]: return False
        for k, row in enumerate(s.D):
            if sum(abs(x) for j, x in enumerate(row) if j != k) > (row[k] if k < len(row) else 0): return False
        return True

EMPTY = Blk([], [], [])

def mkBlk(r, Bd, Bl, BD, xd, xl, xD):
    return Blk(unpackI(Bd, r, xd), unpackM(Bl, r, r, xl), unpackM(BD, r, r, xD))

class TBlk:
    def __init__(s, g, z, r, Bd, Bl, BD, xd, xl, xD):
        s.g, s.z, s.r, s.Bd, s.Bl, s.BD, s.xd, s.xl, s.xD = g, z, r, Bd, Bl, BD, xd, xl, xD
        s.B = mkBlk(r, Bd, Bl, BD, xd, xl, xD)
    def wf(s): return s.Bd > 0 and s.Bl > 0 and s.BD > 0 and len(s.z) == s.r
    def l1B(s):
        n = len(s.z)
        return n * (2 ** (s.Bd - 1) * (n * 2 ** (s.Bl - 1)) ** 2) + n * (n * 2 ** (s.BD - 1))

def fpE(r, b):
    return {(a, c, 0): e for a in range(r) for c in range(r) if (e := b.ent(r, a, c))}

def SE(K, m, bl):
    """Lean `SE`: Lam * sum_k <F_k, Y_k> = sum_k fpE(m k, bl k) * Q_k."""
    out = {}
    for k in range(K): out = padd(out, pmul(fpE(m(k), bl(k)), q3(k)))
    return out

def sqf(b, zs):
    """Lean `sqfF b zs` (= `sqfE`): sum_q d_q (l_q . z)^2 + z^T Delta z, all indices < len(zs)."""
    n = len(zs); M = b.mat(n); out = {}
    for a in range(n):
        za = zs[a]
        for c in range(n):
            if M[a][c]:
                k = (za[0] + zs[c][0], za[1] + zs[c][1], za[2] + zs[c][2]); out[k] = out.get(k, 0) + M[a][c]
    return {k: v for k, v in out.items() if v}

def codeT(an, ad, bn, bd, j):
    one = pconst(1)
    if j == 13: return psub(pconst(bn), pscale(bd, U))
    if j == 0: return psub(one, pmul(U, U))
    if j == 1: return psub(one, pmul(V, V))
    if j == 2: return psub(one, pmul(T, T))
    if j == 3: return psub(padd(one, pscale(2, pmul(U, pmul(V, T)))), padd(pmul(U, U), padd(pmul(V, V), pmul(T, T))))
    if j == 4: return psub(one, U)
    if j == 5: return padd(one, U)
    if j == 6: return psub(one, V)
    if j == 7: return padd(one, V)
    if j == 8: return psub(one, T)
    if j == 9: return padd(one, T)
    if j == 10: return psub(pscale(ad, U), pconst(an))
    if j == 11: return psub(pscale(ad, V), pconst(an))
    if j == 12: return psub(pscale(ad, T), pconst(an))
    return one

def gT(an, ad, bn, bd, g):
    out = pconst(1)
    for code in reversed(g): out = pmul(codeT(an, ad, bn, bd, code), out)
    return out

def hv(h, i):
    out = {}
    for j, c in enumerate(h):
        if c:
            e = [0, 0, 0]
            if i < 3: e[i] = j
            k = tuple(e); out[k] = out.get(k, 0) + c
    return out

def gm(S, i): return padd(padd(sbst(3, i, i, S), sbst(i, 3, i, S)), sbst(i, i, 3, S))

def lamAE(nring, HA, psiBa, cal, SP, SR):
    """nring * Lam * lamA."""
    n = nring
    return psub(padd(padd(psub(hv(HA, 0), pscale(2, gm(SP, 0))), pscale(n, hv(psiBa, 1))), pscale(n, hv(psiBa, 2))),
                padd(pconst(n * cal), pscale(2 * n, padd(padd(sbst(0, 1, 2, SP), sbst(0, 2, 1, SP)), sbst(1, 2, 0, SR)))))

def lamBE(nring, HB, psiBa, psiCb, cbe, SP, SR):
    """(nring - 1) * Lam * lamB."""
    n1 = nring - 1
    f = lambda i: psub(psub(psub(hv(HB, i), gm(SP, i)), gm(SR, i)), hv(psiBa, i))
    return psub(padd(padd(f(0), f(1)), pscale(n1, hv(psiCb, 2))),
                padd(pconst(n1 * cbe), pscale(2 * n1, padd(padd(sbst(0, 1, 2, SP), sbst(0, 2, 1, SR)), sbst(1, 2, 0, SR)))))

def lamGE(nring, HC, psiCb, e, cal, cbe, SP, SR):
    """(nring - 2) * C(nring, 3) * Lam * lamG   (N = 7: 30 Lam; N = 5: Lam)."""
    n = nring; c3 = comb(n, 3)
    tg = lambda i: psub(psub(hv(HC, i), pscale(2, gm(SR, i))), pscale(2, hv(psiCb, i)))
    const = padd(padd(padd(pconst(e), pscale(2, sbst(3, 3, 3, SP))), pscale(n, sbst(3, 3, 3, SR))),
                 pconst(-n * cal - n * (n - 1) * cbe))
    return psub(pscale(c3, padd(padd(tg(0), tg(1)), tg(2))),
                padd(pscale(n - 2, const),
                     pscale(2 * (n - 2) * c3, padd(padd(sbst(0, 1, 2, SR), sbst(0, 2, 1, SR)), sbst(1, 2, 0, SR)))))

class TCert:
    FIELDS = 'dd Lam an ad bn bd e cal cbe HA HB HC psiBa psiCb FP FR mA mB mG SA SB SG'.split()
    def __init__(s, **kw):
        for f in s.FIELDS: setattr(s, f, kw[f])
    K = property(lambda s: s.dd + 1)
    def m(s, k): return s.dd + 1 - k
    def blkP(s, k): return s.FP[k] if k < len(s.FP) else EMPTY
    def blkR(s, k): return s.FR[k] if k < len(s.FR) else EMPTY
    def SPE(s): return SE(s.K, s.m, s.blkP)
    def SRE(s): return SE(s.K, s.m, s.blkR)
    def lhs(s, nring):
        SP, SR = s.SPE(), s.SRE()
        return (pscale(s.mA, lamAE(nring, s.HA, s.psiBa, s.cal, SP, SR)),
                pscale(s.mB, lamBE(nring, s.HB, s.psiBa, s.psiCb, s.cbe, SP, SR)),
                pscale(s.mG, lamGE(nring, s.HC, s.psiCb, s.e, s.cal, s.cbe, SP, SR)))
    def checkMeta(s):
        return (s.Lam > 0 and s.ad > 0 and s.bd > 0 and s.mA > 0 and s.mB > 0 and s.mG > 0
                and all(s.blkP(k).ok(s.m(k)) for k in range(s.K)) and all(s.blkR(k).ok(s.m(k)) for k in range(s.K))
                and all(b.B.okF(len(b.z)) for b in s.SA + s.SB + s.SG))
    def identities(s, nring):
        """The three residual polynomials idA, idB, idG (all must be {})."""
        FA, FB, FG = s.lhs(nring); out = []
        for F, S, (bn, bd) in ((FA, s.SA, (s.bn, s.bd)), (FB, s.SB, (1, 1)), (FG, s.SG, (1, 1))):
            r = F
            for b in S: r = psub(r, pmul(gT(s.an, s.ad, bn, bd, b.g), sqf(b.B, b.z)))
            out.append(r)
        return out
    def check(s, nring, verbose=True):
        meta = s.checkMeta(); wf = all(b.wf() for b in s.SA + s.SB + s.SG); ids = s.identities(nring)
        if verbose: print('  checkMeta', meta, '| wf', wf, '| residual terms idA/idB/idG', [len(r) for r in ids])
        return meta and wf and all(len(r) == 0 for r in ids)

# ---------------------------------------------------------------- one-dimensional certificates (SlabHead)
def p1add(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def p1scale(c, p): return [c * x for x in p]
def p1mul(p, q):
    if not p or not q: return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i + j] += a * b
    return r
def compQ(Q):
    """Q(1 - 2 y^2)."""
    out = []
    for c in reversed(Q): out = p1add([c], p1mul([1, 0, -2], out))
    return out
def sqSum(L):
    out = []
    for d, r in L: out = p1add(out, p1scale(d, p1mul(r, r)))
    return out
def term_mult(P, T):
    mu2, nu2, mu1, nu1 = P; fy, f2, f1, _ = T
    return p1mul([0, 1] if fy else [1], p1mul([mu2, 0, -nu2] if f2 else [1], [-mu1, 0, nu1] if f1 else [1]))
def cert1_diff(P, c):
    """Lean `SlabOneD.Cert.diff`: m (Lam - 2 y Q(1 - 2y^2)) - sum_T mult_T * sqSum_T."""
    s = []
    for T in c['terms']: s = p1add(s, p1mul(term_mult(P, T), sqSum(T[3])))
    return p1add(p1scale(c['m'], p1add([c['Lam']], p1scale(-1, p1mul([0, 2], compQ(c['Q']))))), p1scale(-1, s))
def cert1_check(P, c):
    return (c['m'] > 0 and c['Lam'] > 0 and all(x == 0 for x in cert1_diff(P, c))
            and all(d >= 0 for T in c['terms'] for d, _ in T[3]))

# ---------------------------------------------------------------- parser of Lean data modules
def _int(tok): return int(tok, 0)

def _lean_int_list(txt):
    txt = re.sub(r'Int\.ofNat \(nat_lit (\d+)\)', r'\1', txt)
    txt = re.sub(r'Int\.negSucc \(nat_lit (\d+)\)', r'(-\1-1)', txt)
    return txt.replace('nat_lit ', '')

def parse_module(text, pref):
    """Parse the `<pref>_*` Blk/TBlk defs, the TCert `<pref>`, and (if present) the 1-D Par/Term/Cert defs."""
    blks = {}
    for m in re.finditer(r'def (%s_\w+) : Blk := mkBlk (\d+) (\d+) (\d+) (\d+)\s+(0x[0-9a-f]+)\s+(0x[0-9a-f]+)\s+(0x[0-9a-f]+)' % pref, text):
        blks[m.group(1)] = mkBlk(*[_int(m.group(i)) for i in range(2, 9)])
    tblks = {}
    for m in re.finditer(r'def (%s_\w+) : TBlk :=\s+⟨\[([\d, ]*)\], \[([^\]]*)\], (\d+), (\d+), (\d+), (\d+),\s+(0x[0-9a-f]+),\s+(0x[0-9a-f]+),\s+(0x[0-9a-f]+)⟩' % pref, text):
        g = [int(x) for x in m.group(2).split(',') if x.strip()]
        z = [tuple(int(y) for y in t.split(',')) for t in re.findall(r'\(([^)]*)\)', m.group(3))]
        tblks[m.group(1)] = TBlk(g, z, *[_int(m.group(i)) for i in range(4, 11)])
    m = re.search(r'def %s : TCert where\n((?:  .*\n)+)' % pref, text)
    kw = {}
    for line in m.group(1).splitlines():
        k, v = line.strip().split(' := ', 1)
        k = {'ψBa': 'psiBa', 'ψCb': 'psiCb'}.get(k, k)
        if k in ('FP', 'FR'): kw[k] = [blks[n.strip()] for n in v.strip('[]').split(',') if n.strip()]
        elif k in ('SA', 'SB', 'SG'): kw[k] = [tblks[n.strip()] for n in v.strip('[]').split(',') if n.strip()]
        elif v.startswith('['): kw[k] = [int(x) for x in v.strip('[]').split(',') if x.strip()]
        else: kw[k] = int(v)
    cert = TCert(**kw)
    oned = {}
    for nm in ('HA', 'HB', 'HC'):
        mp = re.search(r'def par%s : Par := ⟨(-?\d+), (-?\d+), (-?\d+), (-?\d+)⟩' % nm, text)
        if not mp: continue
        P = tuple(int(mp.group(i)) for i in range(1, 5)); terms = {}
        for mt in re.finditer(r'def term%s_(\d+) : Term :=\s+(⟨.*⟩)' % nm, text):
            t = _lean_int_list(mt.group(2)).replace('⟨', '(').replace('⟩', ')').replace('false', 'False').replace('true', 'True')
            terms[int(mt.group(1))] = eval(t)
        mc = re.search(r'def cert%s : Cert where\n  m := (?:nat_lit )?(\d+)\n  Lam := (?:nat_lit )?(\d+)\n  Q := (\[.*\])\n  terms := \[(.*)\]' % nm, text)
        Q = eval(_lean_int_list(mc.group(3)))
        names = [x.strip() for x in mc.group(4).split(',')]
        assert names == ['term%s_%d' % (nm, i) for i in range(len(names))]
        oned[nm] = (P, dict(m=int(mc.group(1)), Lam=int(mc.group(2)), Q=Q, terms=[terms[i] for i in range(len(names))]))
    return cert, oned

def check_text(text, pref, nring, verbose=True):
    cert, oned = parse_module(text, pref)
    ok = cert.check(nring, verbose)
    for nm, (P, c) in oned.items():
        H = {'HA': cert.HA, 'HB': cert.HB, 'HC': cert.HC}[nm]
        o = cert1_check(P, c) and c['Q'] == H and c['Lam'] == cert.Lam
        if verbose: print('  1-D', nm, 'par', P, 'm', c['m'], 'terms', len(c['terms']), 'ok (identity, weights, Q = H, Lam):', o)
        ok = ok and o
    return ok, cert, oned

if __name__ == '__main__':
    if sys.argv[1] == 'n7':
        src = os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')
        L = open(src).read().split('\n'); text = '\n'.join(L[16528 - 1:16833]) + '\n'
        ok, cert, oned = check_text(text, 'tc_s98_96', 5)
        print('N = 7 slab s98_96 with ring size 5:', ok)
        print('negative control (ring size 3 on the same data):', cert.check(3))
    else:
        text = open(sys.argv[1]).read()
        pref = re.search(r'def (\w+) : TCert where', text).group(1)
        ok, cert, oned = check_text(text, pref, 3)
        print(pref, 'ring size 3:', ok)
        sys.exit(0 if ok else 1)
