"""Float SDP for a typed (pole/ring) three-point certificate with polynomial minorants and true SOS slacks.

Unknowns (real units, i.e. the Lean integers divided by Lam):
  e, cal, cbe; H_A, H_B, H_C (degree <= 10, monomial coefficients); psi_Ba, psi_Cb (degree 1..10; the constant terms
  are a gauge and are fixed to 0); PSD blocks F_P^k, F_R^k (k = 0..dd, size dd+1-k, basis u^a v^b Q_k);
  for each identity X in {A, B, G} PSD Gram matrices G_r with
      n_X * lam_X(u, v, t) = sum_r ghat_r(u, v, t) * z_r^T G_r z_r           (coefficientwise, 286 equations each)
  where n_A = nring, n_B = nring - 1, n_G = (nring-2) C(nring,3), lam_X are the slacks of `Typed3.lean`, and ghat_r
  are the Lean multipliers of `codeT` divided by their leading integer (so their coefficients are O(1)).
The minorant conditions H_X <= phi on [lo, 1) are SOS constraints of the same SDP: with y = sqrt((1 - t)/2),
      1 - 2 y H_X(1 - 2 y^2) = s0 + y s1 + (c2 - y^2)(s2 + y s3),   c2 = (1 - lo)/2,
with Gram matrices of sizes 11, 11, 10, 10 in the monomial basis of y (22 equations per class).  (Solving these 1-D
problems afterwards, for an H found with sampled constraints H <= phi - eps, fails in double precision: the monomial
basis in y is too ill-conditioned unless the margin is built in.)
H_A is only evaluated on the band [lo, hi]; it is restricted to degree <= degA (default 3) and, like H_B and H_C,
required to be a minorant on all of [lo, 1).
All blocks are constrained to be >= tau * I.  Phase 1: tau = 0, maximise e.  Phase 2: e fixed, maximise tau.
"""
import numpy as np, clarabel, scipy.sparse as sp, time
from math import comb
from lean_mirror import (pmul, padd, pscale, pconst, q3, lamAE, lamBE, lamGE, codeT, gT, compQ)

SIZES1 = (11, 11, 10, 10)
from oned import svec_idx, smat

def monos(deg):
    out = []
    for d in range(deg + 1):
        for a in range(d + 1):
            for b in range(d - a + 1): out.append((a, b, d - a - b))
    return out

class Problem:
    def __init__(s, an, ad, bn, bd, nring=3, dd=5, degA=3):
        s.an, s.ad, s.bn, s.bd, s.nring, s.dd, s.degA = an, ad, bn, bd, nring, dd, degA
        s.deg = 2 * dd; s.nH = s.deg + 1
        # scalar variables
        names = ['e', 'cal', 'cbe'] + ['HA%d' % j for j in range(s.nH)] + ['HB%d' % j for j in range(s.nH)] \
            + ['HC%d' % j for j in range(s.nH)] + ['psiBa%d' % j for j in range(1, s.nH)] + ['psiCb%d' % j for j in range(1, s.nH)]
        s.names = names; s.ix = {n: i for i, n in enumerate(names)}; s.ns = len(names)
        s.itau = s.ns
        s.ms = [dd + 1 - k for k in range(dd + 1)]
        # F blocks
        s.Foff = {}; off = s.ns + 1
        for X in 'PR':
            for k, m in enumerate(s.ms): s.Foff[X, k] = off; off += m * (m + 1) // 2
        # SOS blocks: (codes, basis degree, normalisation of the integer multiplier)
        cut = [([10, 4], 4, ad), ([11, 6], 4, ad), ([12, 8], 4, ad)]
        s.spec = {'A': [([], 5, 1)] + cut + [([3], 3, 1), ([13, 10], 4, ad * bd)],
                  'B': [([], 5, 1)] + cut + [([3], 3, 1)], 'G': [([], 5, 1)] + cut + [([3], 3, 1)]}
        s.band = {'A': (bn, bd), 'B': (1, 1), 'G': (1, 1)}
        s.Soff = {}
        for X in 'ABG':
            for r, (g, dz, nrm) in enumerate(s.spec[X]):
                n = len(monos(dz)); s.Soff[X, r] = off; off += n * (n + 1) // 2
        s.Hoff = {}
        for nm in ('HA', 'HB', 'HC'):
            for i, m in enumerate(SIZES1): s.Hoff[nm, i] = off; off += m * (m + 1) // 2
        s.nv = off
        s.mon = monos(s.deg); s.mi = {m: i for i, m in enumerate(s.mon)}
        s._build_eq(); s._build_1d()

    def lin_polys(s):
        """For every linear variable: its contribution to (n_A lamA, n_B lamB, n_G lamG) as integer polynomials."""
        n = s.nring; out = {}
        Z = [0] * s.nH
        def unit(j): v = [0] * s.nH; v[j] = 1; return v
        out[s.ix['e']] = ({}, {}, lamGE(n, [], [], 1, 0, 0, {}, {}))
        out[s.ix['cal']] = (lamAE(n, [], [], 1, {}, {}), {}, lamGE(n, [], [], 0, 1, 0, {}, {}))
        out[s.ix['cbe']] = ({}, lamBE(n, [], [], [], 1, {}, {}), lamGE(n, [], [], 0, 0, 1, {}, {}))
        for j in range(s.nH):
            out[s.ix['HA%d' % j]] = (lamAE(n, unit(j), [], 0, {}, {}), {}, {})
            out[s.ix['HB%d' % j]] = ({}, lamBE(n, unit(j), [], [], 0, {}, {}), {})
            out[s.ix['HC%d' % j]] = ({}, {}, lamGE(n, unit(j), [], 0, 0, 0, {}, {}))
            if j >= 1:
                out[s.ix['psiBa%d' % j]] = (lamAE(n, [], unit(j), 0, {}, {}), lamBE(n, [], unit(j), [], 0, {}, {}), {})
                out[s.ix['psiCb%d' % j]] = ({}, lamBE(n, [], [], unit(j), 0, {}, {}), lamGE(n, [], unit(j), 0, 0, 0, {}, {}))
        for X in 'PR':
            for k, m in enumerate(s.ms):
                I, J, w = svec_idx(m)
                for idx in range(len(I)):
                    a, c = int(I[idx]), int(J[idx])
                    S = pmul({(a, c, 0): 1} if a == c else {(a, c, 0): 1, (c, a, 0): 1}, q3(k))
                    SP, SR = (S, {}) if X == 'P' else ({}, S)
                    out[s.Foff[X, k] + idx] = (lamAE(n, [], [], 0, SP, SR), lamBE(n, [], [], [], 0, SP, SR),
                                               lamGE(n, [], [], 0, 0, 0, SP, SR), w[idx] if a != c else 1.0)
        return out

    def _build_eq(s):
        nm = len(s.mon); rows, cols, vals = [], [], []
        for var, tup in s.lin_polys().items():
            sc = 1.0
            if len(tup) == 4: sc = 1.0 / tup[3] if tup[3] != 1.0 else 1.0     # svec variable = sqrt2 * F_ac off the diagonal
            for xi, p in enumerate(tup[:3]):
                for mono, v in p.items():
                    rows.append(xi * nm + s.mi[mono]); cols.append(var); vals.append(float(v) * sc)
        s.zs = {}
        for xi, X in enumerate('ABG'):
            bn, bd = s.band[X]
            for r, (g, dz, nrm) in enumerate(s.spec[X]):
                z = monos(dz); s.zs[X, r] = z; n = len(z); I, J, w = svec_idx(n)
                gp = {k: v / nrm for k, v in gT(s.an, s.ad, bn, bd, g).items()}
                off = s.Soff[X, r]
                for idx in range(len(I)):
                    a, c = z[I[idx]], z[J[idx]]; base = (a[0] + c[0], a[1] + c[1], a[2] + c[2])
                    f = 1.0 if I[idx] == J[idx] else np.sqrt(2)     # 2 G_ac = sqrt2 * svec
                    for gm_, gv in gp.items():
                        mono = (base[0] + gm_[0], base[1] + gm_[1], base[2] + gm_[2])
                        rows.append(xi * nm + s.mi[mono]); cols.append(off + idx); vals.append(-gv * f)
        s.Aeq = sp.csc_matrix((vals, (rows, cols)), shape=(3 * nm, s.nv))

    def _build_1d(s):
        """Rows:  2 y H(1 - 2y^2) + s0 + y s1 + (c2 - y^2)(s2 + y s3) = 1  (coefficients of y^0..y^21)."""
        nq = 2 * s.deg + 2; c2 = (s.ad - s.an) / (2 * s.ad)
        mults = [[1.0], [0.0, 1.0], [c2, 0.0, -1.0], [0.0, c2, 0.0, -1.0]]
        rows, cols, vals = [], [], []
        for hi, nm in enumerate(('HA', 'HB', 'HC')):
            for j in range(s.nH):
                u = [0] * s.nH; u[j] = 1
                for k, v in enumerate(compQ(u)):
                    if v: rows.append(hi * nq + k + 1); cols.append(s.ix['%s%d' % (nm, j)]); vals.append(2.0 * v)
            for i, m in enumerate(SIZES1):
                I, J, w = svec_idx(m); off = s.Hoff[nm, i]
                for idx in range(len(I)):
                    for e_, cm in enumerate(mults[i]):
                        if cm:
                            rows.append(hi * nq + int(I[idx] + J[idx]) + e_); cols.append(off + idx)
                            vals.append(cm * (1.0 if I[idx] == J[idx] else np.sqrt(2)))
        s.A1d = sp.csc_matrix((vals, (rows, cols)), shape=(3 * nq, s.nv))
        s.b1d = np.zeros(3 * nq); s.b1d[[0, nq, 2 * nq]] = 1.0

    def blocks(s):
        out = [(s.Foff[X, k], m) for X in 'PR' for k, m in enumerate(s.ms)]
        out += [(s.Soff[X, r], len(s.zs[X, r])) for X in 'ABG' for r in range(len(s.spec[X]))]
        out += [(s.Hoff[nm, i], m) for nm in ('HA', 'HB', 'HC') for i, m in enumerate(SIZES1)]
        return out

    def solve(s, e_fixed=None, tau_fixed=0.0, tol=1e-10, verbose=False, max_iter=300):
        nv = s.nv; blocks = [s.Aeq]; rhs = [np.zeros(s.Aeq.shape[0])]; cones = [clarabel.ZeroConeT(s.Aeq.shape[0])]
        nfix = 1 + s.nH - 1 - s.degA; fix = sp.lil_matrix((nfix, nv)); c = np.zeros(nv); b0 = np.zeros(nfix)
        if e_fixed is None:
            fix[0, s.itau] = 1; b0[0] = tau_fixed; c[s.ix['e']] = -1
        else:
            fix[0, s.ix['e']] = 1; b0[0] = e_fixed; c[s.itau] = -1
        # H_A only matters on the narrow band [lo, hi]: keep its degree low (degA), otherwise its coefficients blow up
        for i, j in enumerate(range(s.degA + 1, s.nH)): fix[1 + i, s.ix['HA%d' % j]] = 1
        blocks.append(fix.tocsc()); rhs.append(b0); cones.append(clarabel.ZeroConeT(nfix))
        blocks.append(s.A1d); rhs.append(s.b1d); cones.append(clarabel.ZeroConeT(len(s.b1d)))
        for off, m in s.blocks():
            nf = m * (m + 1) // 2; I, J, w = svec_idx(m)
            r = np.concatenate([np.arange(nf), np.arange(nf)[I == J]]); cc = np.concatenate([off + np.arange(nf), np.full(m, s.itau)])
            vv = np.concatenate([-np.ones(nf), np.ones(m)])
            blocks.append(sp.csc_matrix((vv, (r, cc)), shape=(nf, nv))); rhs.append(np.zeros(nf)); cones.append(clarabel.PSDTriangleConeT(m))
        st = clarabel.DefaultSettings(); st.verbose = verbose; st.max_iter = max_iter
        st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol
        t0 = time.time()
        sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), c, sp.vstack(blocks).tocsc(), np.concatenate(rhs), cones, st).solve()
        s.time = time.time() - t0
        return np.array(sol.x), str(sol.status)

    def unpack(s, x):
        """Solution in real units; SOS Gram matrices are returned for the *integer* multipliers of the Lean checker."""
        g = lambda nm, j0: [0.0] * j0 + [float(x[s.ix['%s%d' % (nm, j)]]) for j in range(j0, s.nH)]
        sol = dict(e=float(x[s.ix['e']]), cal=float(x[s.ix['cal']]), cbe=float(x[s.ix['cbe']]), tau=float(x[s.itau]),
                   HA=g('HA', 0), HB=g('HB', 0), HC=g('HC', 0), psiBa=g('psiBa', 1), psiCb=g('psiCb', 1))
        for X in 'PR':
            sol['F' + X] = [smat(x[s.Foff[X, k]:s.Foff[X, k] + m * (m + 1) // 2], m) for k, m in enumerate(s.ms)]
        for X in 'ABG':
            sol['S' + X] = []
            for r, (g_, dz, nrm) in enumerate(s.spec[X]):
                n = len(s.zs[X, r]); G = smat(x[s.Soff[X, r]:s.Soff[X, r] + n * (n + 1) // 2], n)
                sol['S' + X].append((g_, s.zs[X, r], G / nrm))
        # 1-D Gram matrices, for the multipliers 1, y, (c2 - y^2), y (c2 - y^2)
        sol['G1d'] = {nm: [smat(x[s.Hoff[nm, i]:s.Hoff[nm, i] + m * (m + 1) // 2], m) for i, m in enumerate(SIZES1)]
                      for nm in ('HA', 'HB', 'HC')}
        sol['eq_resid'] = float(max(np.abs(s.Aeq @ x).max(), np.abs(s.A1d @ x - s.b1d).max()))
        return sol
