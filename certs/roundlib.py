"""Rounding, exact repair and Lean emission for typed certificates (`TCert`) and their 1-D minorant certificates.

Conventions are those of `lean_mirror.py` (which mirrors the Lean checker exactly).  A PSD block is stored as
M = sum_q d_q l_q l_q^T + Delta with d_q >= 0, Delta symmetric and diagonally dominant.
"""
import mpmath as mp
from lean_mirror import Blk, TBlk, packI, packM, pmul, psub, sqf, gT, p1add, p1mul, p1scale, compQ, term_mult, sqSum

mp.mp.prec = 400

def ldl_mp(A):
    """Unit-lower LDL^T (no pivoting) of a symmetric matrix given as a list of lists (mp numbers / ints).
    Returns (L, D) with L[i][q] (i >= q) and D[q]; pivots that are not positive are replaced by 0."""
    r = len(A); A = [[mp.mpf(x) for x in row] for row in A]; L = [[mp.mpf(0)] * r for _ in range(r)]; D = [mp.mpf(0)] * r
    for q in range(r):
        D[q] = A[q][q]; L[q][q] = mp.mpf(1)
        if D[q] <= 0:
            D[q] = mp.mpf(0); continue
        for i in range(q + 1, r): L[i][q] = A[i][q] / D[q]
        for i in range(q + 1, r):
            for j in range(q + 1, i + 1):
                A[i][j] -= D[q] * L[i][q] * L[j][q]; A[j][i] = A[i][j]
    return L, D

def factor_round(A, s, even):
    """Integer factors (d, l) with sum_q d_q l_q l_q^T ~ A, where l_q = round(2^s L[:, q]), d_q = round(D_q / 4^s)
    (rounded to an even number if `even`)."""
    r = len(A); L, D = ldl_mp(A); d = []; l = []
    for q in range(r):
        x = D[q] / mp.mpf(4) ** s
        dq = 2 * int(mp.nint(x / 2)) if even else int(mp.nint(x))
        d.append(max(dq, 0)); l.append([int(mp.nint(L[i][q] * mp.mpf(2) ** s)) for i in range(r)])
    return d, l

def gram_of(d, l):
    r = len(d)
    return [[sum(d[q] * l[q][a] * l[q][c] for q in range(r)) for c in range(r)] for a in range(r)]

def bits_signed(vals):
    """Smallest field width B (multiple of 4, >= 4) with -2^(B-1) <= v < 2^(B-1) for all v."""
    B = 4
    while any(not (-(1 << (B - 1)) <= v < (1 << (B - 1))) for v in vals): B += 4
    return B

class PBlk:
    """A packed block: integer data + field widths."""
    def __init__(s, d, l, D):
        s.r = len(d); s.d, s.l, s.D = d, l, D
        s.Bd = bits_signed(d); s.Bl = bits_signed([x for row in l for x in row]); s.BD = bits_signed([x for row in D for x in row])
        s.xd = packI(s.Bd, d); s.xl = packM(s.Bl, l) if s.r else 0; s.xD = packM(s.BD, D) if s.r else 0
    def blk(s): return Blk(s.d, s.l, s.D)
    def mat(s): return s.blk().mat(s.r)

def free_block(A, s, even=False):
    """A block defined by its rounded factors (Delta = 0): any PSD matrix near A."""
    d, l = factor_round(A, s, even); r = len(d)
    return PBlk(d, l, [[0] * r for _ in range(r)])

def exact_block(M, s, delta):
    """A block whose Gram matrix is exactly the integer matrix M: factor M - delta I, Delta = exact remainder.
    Returns (PBlk, ok) where ok says Delta is symmetric and diagonally dominant."""
    r = len(M); A = [[M[i][j] - (delta if i == j else 0) for j in range(r)] for i in range(r)]
    d, l = factor_round(A, s, False); G = gram_of(d, l)
    D = [[M[i][j] - G[i][j] for j in range(r)] for i in range(r)]
    b = PBlk(d, l, D)
    return b, b.blk().ok(r) and b.blk().okF(r)

def absorb(R, zs, M0):
    """Integer symmetric matrix M with z^T M z = R exactly, starting from the integer symmetric matrix M0.
    R: polynomial dict.  Every monomial of R must be a product z_a z_c; at monomials that are not a square z_a^2 the
    difference must be even.  Returns (M, max |correction|)."""
    n = len(zs); M = [row[:] for row in M0]
    pairs = {}
    for a in range(n):
        for c in range(a, n):
            k = (zs[a][0] + zs[c][0], zs[a][1] + zs[c][1], zs[a][2] + zs[c][2]); pairs.setdefault(k, []).append((a, c))
    cur = {}
    for k, pl in pairs.items():
        v = sum((M[a][c] if a == c else 2 * M[a][c]) for a, c in pl)
        if v: cur[k] = v
    worst = 0
    for k in set(R) | set(cur):
        diff = R.get(k, 0) - cur.get(k, 0)
        if diff == 0: continue
        assert k in pairs, ('monomial not in z z^T', k)
        pl = pairs[k]; diag = [p for p in pl if p[0] == p[1]]; off = [p for p in pl if p[0] != p[1]]
        # spread over the off-diagonal pairs (keeps the perturbation small), parity remainder on the diagonal
        if off:
            q = (diff + len(off)) // (2 * len(off)); rem = diff - 2 * len(off) * q
            if rem % 2 == 1:
                assert diag, ('odd residual at a non-square monomial', k, diff)
            for (a, c) in off: M[a][c] += q; M[c][a] += q
            if rem:
                if diag: M[diag[0][0]][diag[0][0]] += rem
                else:
                    a, c = off[0]; M[a][c] += rem // 2; M[c][a] += rem // 2
            worst = max(worst, abs(q) + abs(rem))
        else:
            M[diag[0][0]][diag[0][0]] += diff; worst = max(worst, abs(diff))
    return M, worst

def to_tblk(g, z, pb):
    return TBlk(g, z, pb.r, pb.Bd, pb.Bl, pb.BD, pb.xd, pb.xl, pb.xD)

# ---------------------------------------------------------------- Lean emission
def lean_blk(name, pb):
    return 'def %s : Blk := mkBlk %d %d %d %d\n  0x%x\n  0x%x\n  0x%x\n' % (name, pb.r, pb.Bd, pb.Bl, pb.BD, pb.xd, pb.xl, pb.xD)

def lean_tblk(name, g, z, pb):
    zs = ', '.join('(%d, %d, %d)' % t for t in z)
    return 'def %s : TBlk :=\n  ⟨[%s], [%s], %d, %d, %d, %d,\n  0x%x,\n  0x%x,\n  0x%x⟩\n' % (
        name, ', '.join(map(str, g)), zs, pb.r, pb.Bd, pb.Bl, pb.BD, pb.xd, pb.xl, pb.xD)

def lean_tcert(pref, c):
    """c: dict with the TCert fields; FP/FR lists of PBlk; SA/SB/SG lists of (g, z, PBlk)."""
    out = []
    for nm in ('FP', 'FR'):
        for k, pb in enumerate(c[nm]): out.append(lean_blk('%s_%s%d' % (pref, nm, k), pb))
    for nm in ('SA', 'SB', 'SG'):
        for k, (g, z, pb) in enumerate(c[nm]): out.append(lean_tblk('%s_%s%d' % (pref, nm, k), g, z, pb))
    il = lambda L: '[' + ', '.join(map(str, L)) + ']'
    nl = lambda nm: '[' + ', '.join('%s_%s%d' % (pref, nm, k) for k in range(len(c[nm]))) + ']'
    out.append('def %s : TCert where\n' % pref + ''.join('  %s := %s\n' % kv for kv in [
        ('dd', c['dd']), ('Lam', c['Lam']), ('an', c['an']), ('ad', c['ad']), ('bn', c['bn']), ('bd', c['bd']),
        ('e', c['e']), ('cal', c['cal']), ('cbe', c['cbe']), ('HA', il(c['HA'])), ('HB', il(c['HB'])), ('HC', il(c['HC'])),
        ('ψBa', il(c['psiBa'])), ('ψCb', il(c['psiCb'])), ('FP', nl('FP')), ('FR', nl('FR')),
        ('mA', c['mA']), ('mB', c['mB']), ('mG', c['mG']), ('SA', nl('SA')), ('SB', nl('SB')), ('SG', nl('SG'))]))
    for suf, chk in (('meta', 'checkMeta'), ('A', 'chkA'), ('B', 'chkB'), ('G', 'chkG')):
        out.append('theorem %s_%s : %s.%s = true := by decide +kernel\n' % (pref, suf, pref, chk))
    return '\n'.join(out)

def lean_int(x): return 'Int.ofNat (nat_lit %d)' % x if x >= 0 else 'Int.negSucc (nat_lit %d)' % (-x - 1)

def lean_term(name, T):
    fy, f2, f1, sq = T; b = lambda x: 'true' if x else 'false'
    body = ', '.join('(nat_lit %d, [%s])' % (d, ', '.join(lean_int(x) for x in r)) for d, r in sq)
    return 'def %s : Term :=\n  ⟨%s, %s, %s, [%s]⟩\n' % (name, b(fy), b(f2), b(f1), body)

def lean_cert1(nm, P, c):
    out = ['def par%s : Par := ⟨%d, %d, %d, %d⟩\n' % ((nm,) + tuple(P))]
    for i, T in enumerate(c['terms']): out.append(lean_term('term%s_%d' % (nm, i), T))
    out.append('def cert%s : Cert where\n  m := nat_lit %d\n  Lam := nat_lit %d\n  Q := [%s]\n  terms := [%s]\n' % (
        nm, c['m'], c['Lam'], ', '.join(lean_int(x) for x in c['Q']), ', '.join('term%s_%d' % (nm, i) for i in range(len(c['terms'])))))
    out.append('theorem cert%s_ok : cert%s.check par%s = true := by decide +kernel\n' % (nm, nm, nm))
    return '\n'.join(out)

def frac(n, d): return '(%d / %d : ℝ)' % (n, d)

def lean_module(pref, slab, c, oned, e_lb=None, doc=''):
    """The whole data module.  `slab` is the name used for the 1-D namespace (`Slab_<slab>`)."""
    an, ad, bn, bd = c['an'], c['ad'], c['bn'], c['bd']
    lo, hi = frac(an, ad), frac(bn, bd)
    s = 'import ThomsonN5.CertT\nimport ThomsonN5.SlabHead\n\n/-! %s -/\n\nopen Real\n\n' % doc
    s += 'namespace ThomsonN5\nopen Kron Kron.Ex\nnamespace Cert\nopen ThreePoint\nopen scoped RealInnerProductSpace\n\n' + lean_tcert(pref, c) + '\n'
    s += 'theorem %s_alo : %s.alo = %s := by\n  norm_num [TCert.alo, %s]\n\n' % (pref, pref, lo, pref)
    s += 'theorem %s_ahi : %s.ahi = %s := by\n  norm_num [TCert.ahi, %s]\n\n' % (pref, pref, hi, pref)
    if e_lb is not None:
        s += 'theorem %s_ef : %s < %s.ef := by\n  norm_num [TCert.ef, %s]\n\n' % (pref, frac(*e_lb), pref, pref)
    s += ('/-- The typed bound of this cell: unit vectors `x 0, …, x 4` whose inner products are all `≥ lo` and with\n'
          '`lo ≤ ⟪x 0, x 1⟫ ≤ hi` satisfy `e ≤ ∑_{i<j} H_cls(i,j) ⟪x i, x j⟫` (poles `0, 1`, ring `2, 3, 4`). -/\n'
          'theorem %s_bound (x : Fin 5 → R3) (hx : ∀ i, ‖x i‖ = 1)\n'
          '    (hmin : ∀ i j, i ≠ j → %s ≤ ⟪x i, x j⟫)\n'
          '    (hcut : %s ≤ ⟪x 0, x 1⟫ ∧ ⟪x 0, x 1⟫ ≤ %s) :\n'
          '    %s.ef ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H5 %s.HAf %s.HBf %s.HCf i j ⟪x i, x j⟫ := by\n'
          '  refine %s.sound_lo %s_meta %s_A %s_B %s_G x hx ?_ ?_\n'
          '  · rw [%s_alo]; exact hmin\n'
          '  · rw [%s_alo, %s_ahi]; exact hcut\n\n') % ((pref, lo, lo, hi) + (pref,) * 12)
    s += 'end Cert\nend ThomsonN5\n\n'
    if oned:
        s += 'namespace ThomsonN5\nnamespace SlabOneD\n\nnamespace Slab_%s\n\n' % slab
        for nm in ('HA', 'HB', 'HC'):
            P, c1 = oned[nm]; s += lean_cert1(nm, P, c1) + '\n'
            if nm == 'HA':
                s += ('theorem HA_le_phi {t : ℝ} (hlo : %s ≤ t) (hhi : t ≤ %s) :\n'
                      '    peval certHA.Q t / certHA.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹ :=\n'
                      '  Cert.sound parHA certHA certHA_ok (by simp only [parHA]; push_cast; linarith)\n'
                      '    (by simp only [parHA]; push_cast; linarith) (by linarith)\n\n') % (lo, hi)
            else:
                s += ('theorem %s_le_phi {t : ℝ} (hlo : %s ≤ t) (ht : t < 1) :\n'
                      '    peval cert%s.Q t / cert%s.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹ :=\n'
                      '  Cert.sound par%s cert%s cert%s_ok (by simp only [par%s]; push_cast; linarith)\n'
                      '    (by simp only [par%s]; push_cast; linarith) ht\n\n') % (nm, lo, nm, nm, nm, nm, nm, nm, nm)
        s += 'end Slab_%s\n\nend SlabOneD\nend ThomsonN5\n' % slab
    return s
