"""Generator for formal/lean/ThomsonN5/LocalMinData.lean: the penalised-Hessian certificate at the
triangular bipyramid.

The quadratic form  F(x) = Qhess(h) + K * Pen(h)  (K = 2, h_i = (x_{3i}, x_{3i+1}, x_{3i+2}), see
LocalMin.lean) is expanded as a polynomial in the 15 coordinates and three free atoms
    s = sqrt(3)/2,   p = phi(-1/2) = 1/sqrt(3),   r = phi(0) = 1/sqrt(2)
(no reduction by s^2 = 3/4 etc., so that Lean's `ring` proves the expansion literally).  The certificate
for  CLOW * sum x_i^2 <= F(x):
  1. every coefficient polynomial CP_k(s, p, r) is enclosed in a rational interval over a box for the atoms;
  2. each off-diagonal term is bounded below by  mid * x_i x_j - rad/2 * (x_i^2 + x_j^2),  each diagonal one by
     lo * x_i^2;
  3. the resulting rational form minus CLOW * sum x_i^2 is written exactly as
       sum_k d_k (x_k + sum_{j>k} l_kj x_j)^2 + sum_{i<j} |e_ij|/2 (x_i +- x_j)^2 + sum_i t_i x_i^2
     with all d_k, t_i >= 0 (rounded LDL^T, remainder absorbed by diagonal dominance).
All arithmetic here is exact (fractions); Lean rechecks every step.

Run:  cd ~/repos/thomson-research/threepoint && uv run python ~/repos/thomson-n5-lean/tools/gen_localmin.py
"""
import os
from fractions import Fraction as Fr
from math import isqrt
import sympy as sp

OUT = os.path.expanduser('~/repos/thomson-n5-lean/formal/lean/ThomsonN5/LocalMinData.lean')
N = 5
NV = 3 * N
K = 2                      # penalty weight
CLOW = Fr(1, 20)           # certified constant
ETA = Fr(1, 10**6)         # slack left for the LDL rounding
DIG = 10**10               # enclosure denominators
LD = 10**8                 # LDL rounding denominator

s, p, r = sp.symbols('s p r')
xs = sp.symbols('x0:%d' % NV)
half = sp.Rational(1, 2)
P = [(1, 0, 0), (-half, s, 0), (-half, -s, 0), (0, 0, 1), (0, 0, -1)]
h = [xs[3 * i:3 * i + 3] for i in range(N)]


def kind(i, j):
    if i < 3 and j < 3:
        return 'rr'
    if i >= 3 and j >= 3:
        return 'pp'
    return 'rp'


PHI = {'rr': p, 'rp': r, 'pp': half}          # phi of the Gram value
GV = {'rr': -half, 'rp': 0, 'pp': -1}         # Gram value
dot = lambda u, v: sum(a * b for a, b in zip(u, v))
W = lambda i, j: 0 if i == j else PHI[kind(i, j)] ** 3
mu = [sum(W(i, j) * GV[kind(i, j)] for j in range(N) if j != i) for i in range(N)]

Qhess = (half * sum(W(i, j) * dot(h[i], h[j]) for i in range(N) for j in range(N))
         - half * sum(mu[i] * dot(h[i], h[i]) for i in range(N))
         + sum(sp.Rational(3, 2) * PHI[kind(i, j)] ** 5 * (dot(P[i], h[j]) + dot(h[i], P[j])) ** 2
               for i in range(N) for j in range(i + 1, N)))
gauge = lambda a, b: sum(P[i][a] * h[i][b] - P[i][b] * h[i][a] for i in range(N))
Pen = sum(dot(P[i], h[i]) ** 2 for i in range(N)) + gauge(0, 1) ** 2 + gauge(0, 2) ** 2 + gauge(1, 2) ** 2
F = sp.expand(Qhess + K * Pen)
polyF = sp.Poly(F, *xs)

# coefficient polynomials in (s, p, r), as dicts {(i, k, m): Fraction}
coef = {}
for mon, c in polyF.terms():
    idx = [i for i, e in enumerate(mon) for _ in range(e)]
    assert len(idx) == 2
    pc = sp.Poly(c, s, p, r)
    coef[(idx[0], idx[1])] = {m: Fr(int(v.p), int(v.q)) for m, v in pc.terms()}


def key(d):
    return tuple(sorted(d.items()))


cps = []          # distinct coefficient polynomials
cpidx = {}
entry = {}        # (i, j) -> index of CP
for ij in sorted(coef):
    k = key(coef[ij])
    if k not in cpidx:
        cpidx[k] = len(cps)
        cps.append(coef[ij])
    entry[ij] = cpidx[k]


# ---- box for the atoms -------------------------------------------------------------------------
def sqrt_lo(n, den):       # floor(sqrt(n) * den) / den
    return Fr(isqrt(n * den * den), den)


BD = 10**12
s_lo, s_hi = sqrt_lo(3, BD) / 2, (sqrt_lo(3, BD) + Fr(1, BD)) / 2
# p = 1/sqrt 3 = sqrt 3 / 3,  r = 1/sqrt 2 = sqrt 2 / 2 ; rounded to BD
fl = lambda q, d=BD: Fr((q.numerator * d) // q.denominator, d)
ce = lambda q, d=BD: Fr(-((-q.numerator * d) // q.denominator), d)
p_lo, p_hi = fl(sqrt_lo(3, 10**15) / 3), ce((sqrt_lo(3, 10**15) + Fr(1, 10**15)) / 3)
r_lo, r_hi = fl(sqrt_lo(2, 10**15) / 2), ce((sqrt_lo(2, 10**15) + Fr(1, 10**15)) / 2)
assert s_lo ** 2 <= Fr(3, 4) <= s_hi ** 2 and 3 * p_lo ** 2 <= 1 <= 3 * p_hi ** 2 and 2 * r_lo ** 2 <= 1 <= 2 * r_hi ** 2
LO = (s_lo, p_lo, r_lo)
HI = (s_hi, p_hi, r_hi)

mons = sorted({m for d in cps for m in d if m != (0, 0, 0)})
mon_lo = {m: fl(LO[0] ** m[0] * LO[1] ** m[1] * LO[2] ** m[2], DIG) for m in mons}
mon_hi = {m: ce(HI[0] ** m[0] * HI[1] ** m[1] * HI[2] ** m[2], DIG) for m in mons}
enc = []
for d in cps:
    lo = hi = Fr(0)
    for m, c in d.items():
        if m == (0, 0, 0):
            lo += c; hi += c
        elif c > 0:
            lo += c * mon_lo[m]; hi += c * mon_hi[m]
        else:
            lo += c * mon_hi[m]; hi += c * mon_lo[m]
    enc.append((fl(lo, DIG), ce(hi, DIG)))

# ---- numerical sanity check of the coefficient table against a direct float evaluation ----------
import random
sv = {s: 3 ** 0.5 / 2, p: 3 ** -0.5, r: 2 ** -0.5}
for _ in range(5):
    xv = [random.uniform(-1, 1) for _ in xs]
    direct = float((Qhess + K * Pen).subs(sv).subs(dict(zip(xs, xv))))
    tab = sum(sum(float(c) * sv[s] ** m[0] * sv[p] ** m[1] * sv[r] ** m[2] for m, c in cps[k].items()) * xv[i] * xv[j]
              for (i, j), k in entry.items())
    assert abs(direct - tab) < 1e-9
for k, d in enumerate(cps):
    v = sum(float(c) * sv[s] ** m[0] * sv[p] ** m[1] * sv[r] ** m[2] for m, c in d.items())
    assert float(enc[k][0]) <= v <= float(enc[k][1]) and enc[k][1] - enc[k][0] < Fr(1, 10**6)

# ---- rational lower form and its decomposition ---------------------------------------------------
A = [[Fr(0)] * NV for _ in range(NV)]
for (i, j), k in entry.items():
    lo, hi = enc[k]
    if i == j:
        A[i][i] += lo
    else:
        A[i][j] += (lo + hi) / 4
        A[j][i] += (lo + hi) / 4
        A[i][i] -= (hi - lo) / 4
        A[j][j] -= (hi - lo) / 4
for i in range(NV):
    A[i][i] -= CLOW

# exact LDL^T of A - ETA*I, rounded
B = [row[:] for row in A]
for i in range(NV):
    B[i][i] -= ETA
Lm = [[Fr(0)] * NV for _ in range(NV)]     # Lm[k][j], j > k : coefficient of x_j in the k-th square
Dv = [Fr(0)] * NV
for k in range(NV):
    d = B[k][k]
    assert d > 0, (k, float(d))
    Dv[k] = fl(d, LD)
    for j in range(k + 1, NV):
        Lm[k][j] = Fr(round(B[k][j] / d * LD), LD)
    for i in range(k + 1, NV):
        for j in range(k + 1, NV):
            B[i][j] -= B[i][k] * B[k][j] / d
E = [row[:] for row in A]
for k in range(NV):
    v = [Fr(0)] * NV
    v[k] = Fr(1)
    for j in range(k + 1, NV):
        v[j] = Lm[k][j]
    for i in range(NV):
        for j in range(NV):
            E[i][j] -= Dv[k] * v[i] * v[j]
T = [E[i][i] - sum(abs(E[i][j]) for j in range(NV) if j != i) for i in range(NV)]
assert all(t >= 0 for t in T), [float(t) for t in T]


# ---- Lean emission --------------------------------------------------------------------------------
def q(x):
    x = Fr(x)
    if x.denominator == 1:
        return '(%d : ℝ)' % x.numerator
    return '(%d / %d : ℝ)' % (x.numerator, x.denominator)


def cp_expr(d):
    parts = []
    for m, c in sorted(d.items()):
        parts.append('%s * s ^ %d * p ^ %d * r ^ %d' % (q(c), m[0], m[1], m[2]) if m != (0, 0, 0) else q(c))
    return ' + '.join(parts)


X = ['x%d' % i for i in range(NV)]
XA = ' '.join(X)
out = []
w = out.append
w('import Mathlib')
w('')
w('/-! Penalised-Hessian certificate at the triangular bipyramid.')
w('GENERATED by `tools/gen_localmin.py`; do not edit by hand.')
w('`Fq s p r x` is the quadratic form `Qhess + %d * Pen` of `LocalMin.lean` in the 15 coordinates, with the' % K)
w('atoms `s = √3/2`, `p = phi (-1/2)`, `r = phi 0` left free; `core` bounds it below by `%s * ∑ xᵢ²` on a box' % CLOW)
w('for the atoms. -/')
w('')
w('namespace ThomsonN5')
w('namespace Reg')
w('')
for k, d in enumerate(cps):
    bind = '_s _p _r' if set(d) <= {(0, 0, 0)} else 's p r'
    w('noncomputable def CP_%d (%s : ℝ) : ℝ := %s' % (k, bind, cp_expr(d)))
w('')
w('noncomputable def Fq (s p r : ℝ) (%s : ℝ) : ℝ :=' % XA)
terms = []
for (i, j), k in sorted(entry.items()):
    mono = '%s ^ 2' % X[i] if i == j else '%s * %s' % (X[i], X[j])
    terms.append('CP_%d s p r * (%s)' % (k, mono))
w('  ' + '\n  + '.join(terms))
w('')
w('/-- The box in which the three atoms live. -/')
w('def InBox (s p r : ℝ) : Prop :=')
w('  %s ≤ s ∧ s ≤ %s ∧ %s ≤ p ∧ p ≤ %s ∧ %s ≤ r ∧ r ≤ %s' % (q(s_lo), q(s_hi), q(p_lo), q(p_hi), q(r_lo), q(r_hi)))
w('')
w('lemma mon_lo (s p r : ℝ) (hb : InBox s p r) (i k m : ℕ) (t : ℝ)')
w('    (ht : t ≤ %s ^ i * %s ^ k * %s ^ m) :' % (q(s_lo), q(p_lo), q(r_lo)))
w('    t ≤ s ^ i * p ^ k * r ^ m := by')
w('  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb')
w('  refine ht.trans ?_')
w('  gcongr')
w('')
w('lemma mon_hi (s p r : ℝ) (hb : InBox s p r) (i k m : ℕ) (t : ℝ)')
w('    (ht : %s ^ i * %s ^ k * %s ^ m ≤ t) :' % (q(s_hi), q(p_hi), q(r_hi)))
w('    s ^ i * p ^ k * r ^ m ≤ t := by')
w('  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb')
w('  have hs : (0 : ℝ) ≤ s := le_trans (by norm_num) h1')
w('  have hp : (0 : ℝ) ≤ p := le_trans (by norm_num) h3')
w('  have hr : (0 : ℝ) ≤ r := le_trans (by norm_num) h5')
w('  refine le_trans ?_ ht')
w('  gcongr')
w('')
mi = {m: n for n, m in enumerate(mons)}
for m in mons:
    n = mi[m]
    w('lemma mlo_%d (s p r : ℝ) (hb : InBox s p r) : %s ≤ s ^ %d * p ^ %d * r ^ %d :=' % (n, q(mon_lo[m]), *m))
    w('  mon_lo s p r hb %d %d %d _ (by norm_num)' % m)
    w('lemma mhi_%d (s p r : ℝ) (hb : InBox s p r) : s ^ %d * p ^ %d * r ^ %d ≤ %s :=' % (n, *m, q(mon_hi[m])))
    w('  mon_hi s p r hb %d %d %d _ (by norm_num)' % m)
w('')
for k, d in enumerate(cps):
    ms = [m for m in sorted(d) if m != (0, 0, 0)]
    w('lemma enc_%d (s p r : ℝ) (%s : InBox s p r) : %s ≤ CP_%d s p r ∧ CP_%d s p r ≤ %s := by' % (k, 'hb' if ms else '_hb', q(enc[k][0]), k, k, q(enc[k][1])))
    for m in ms:
        w('  have l%d := mlo_%d s p r hb' % (mi[m], mi[m]))
        w('  have u%d := mhi_%d s p r hb' % (mi[m], mi[m]))
    w('  unfold CP_%d' % k)
    w('  constructor <;> linarith')
w('')
w('/-- The atoms `√3/2`, `1/√3`, `1/√2` lie in the box. -/')
w('lemma inBox_of {s p r : ℝ} (hs : 0 < s) (hs2 : s ^ 2 * (4 / 3) = 1) (hp : 0 < p) (hp2 : p ^ 2 * 3 = 1)')
w('    (hr : 0 < r) (hr2 : r ^ 2 * 2 = 1) : InBox s p r := by')
w('  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩')
for nm, lo, hi, u in (('s', s_lo, s_hi, Fr(4, 3)), ('p', p_lo, p_hi, Fr(3)), ('r', r_lo, r_hi, Fr(2))):
    assert lo * lo * u <= 1 <= hi * hi * u
    w('  · by_contra hc')
    w('    rw [not_le] at hc')
    w('    have h0 : (0 : ℝ) ≤ %s := by norm_num' % q(lo))
    w('    have h3 : %s ^ 2 < %s ^ 2 := by nlinarith' % (nm, q(lo)))
    w('    have h4 : %s ^ 2 * %s ≤ 1 := by norm_num' % (q(lo), q(u)))
    w('    linarith')
    w('  · by_contra hc')
    w('    rw [not_le] at hc')
    w('    have h0 : (0 : ℝ) ≤ %s := by norm_num' % q(hi))
    w('    have h3 : %s ^ 2 < %s ^ 2 := by nlinarith' % (q(hi), nm))
    w('    have h4 : 1 ≤ %s ^ 2 * %s := by norm_num' % (q(hi), q(u)))
    w('    linarith')
w('')
w('lemma kk_off {C lo hi u v : ℝ} (h1 : lo ≤ C) (h2 : C ≤ hi) :')
w('    (lo + hi) / 2 * (u * v) - (hi - lo) / 4 * (u ^ 2 + v ^ 2) ≤ C * (u * v) := by')
w('  have a := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (u + v))')
w('  have b := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (u - v))')
w('  linear_combination (1 / 4 : ℝ) * a + (1 / 4 : ℝ) * b')
w('')
w('lemma kk_diag {C lo u : ℝ} (h1 : lo ≤ C) : lo * u ^ 2 ≤ C * u ^ 2 :=')
w('  mul_le_mul_of_nonneg_right h1 (sq_nonneg u)')
w('')
names = []
body = []
used = sorted(set(entry.values()))
for k in used:
    body.append('  have e%d := enc_%d s p r hb' % (k, k))
for (i, j), k in sorted(entry.items()):
    nm = 'k_%d_%d' % (i, j)
    names.append(nm)
    if i == j:
        body.append('  have %s := kk_diag (u := %s) e%d.1' % (nm, X[i], k))
    else:
        body.append('  have %s := kk_off (u := %s) (v := %s) e%d.1 e%d.2' % (nm, X[i], X[j], k, k))
for k in range(NV):
    lin = X[k] + ''.join(' + %s * %s' % (q(Lm[k][j]), X[j]) for j in range(k + 1, NV) if Lm[k][j] != 0)
    nm = 'q_%d' % k
    names.append(nm)
    body.append('  have %s : 0 ≤ %s * (%s) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)' % (nm, q(Dv[k]), lin))
for i in range(NV):
    for j in range(i + 1, NV):
        e = E[i][j]
        if e != 0:
            nm = 'r_%d_%d' % (i, j)
            names.append(nm)
            body.append('  have %s : 0 ≤ %s * (%s %s %s) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)'
                        % (nm, q(abs(e)), X[i], '+' if e > 0 else '-', X[j]))
for i in range(NV):
    if T[i] != 0:
        nm = 't_%d' % i
        names.append(nm)
        body.append('  have %s : 0 ≤ %s * %s ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)' % (nm, q(T[i]), X[i]))
w('lemma core (s p r %s : ℝ) (hb : InBox s p r) :' % XA)
w('    %s * (%s) ≤ Fq s p r %s := by' % (q(CLOW), ' + '.join('%s ^ 2' % x for x in X), XA))
out.extend(body)
w('  unfold Fq')
w('  linear_combination ' + ' + '.join(names))
w('')
w('end Reg')
w('end ThomsonN5')
open(OUT, 'w').write('\n'.join(out) + '\n')
print('wrote', OUT, 'lines', len(out), 'CPs', len(cps), 'monomials', len(mons), 'entries', len(entry))
print('box', [str(v) for v in LO + HI])
print('min T', float(min(T)), 'min D', float(min(Dv)))
