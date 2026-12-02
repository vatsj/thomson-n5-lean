"""Multiprecision SDP for the near-sharp cap certificate (N = 5, cap -1 <= t01 <= -99/100), solved with SDPA-GMP.

Same unknowns and coefficient-matching identities as `sdp3.py` (typed three-point certificate with SOS slacks), with
these differences, all needed for the cap:
  * e is fixed to a dyadic rational e0 slightly below E* and the common eigenvalue margin lam of all PSD blocks is
    maximised (X_i = Y_i + w_i lam I, Y_i PSD);
  * every coefficient of the problem is a small integer or a dyadic rational, hence exactly representable in the
    float64 input of the SDPA-GMP Python interface: the integer multipliers of the Lean checker are used unnormalised
    and the Gram matrices enter as full symmetric matrices (no svec sqrt 2);
  * class A (pole-pole, boundary node t = -1, y = 1): instead of a strict minorant certificate the contact form
        1 - 2 y H_A(1 - 2 y^2) = (1 - y) (gamma0 + sigma0(y) + y (1 - y) sigma1(y)),     sigma_i SOS,
    which forces H_A(-1) = 1/2 exactly and G_A = F_A / (1 - y) >= gamma0 on [0, 1];
  * classes B, C: 1 - 2 y H(1 - 2 y^2) = s0 + y s1 + (1 - y^2)(s2 + y s3) as in sdp3 (the contact factorisation is
    extracted afterwards, see gen_cap.py).
The solution is read back from the SDPA result file with full precision (the Python interface returns doubles).
"""
import os, re, sys, time
import numpy as np, scipy.sparse as sp, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sdp3 import Problem, SIZES1
from oned import svec_idx
from lean_mirror import gT, compQ, p1mul

SIZESA = (4, 3)

class CapSDP:
    def __init__(s, e0, gamma0=1.0 / 256, an=-1, ad=1, bn=-99, bd=100, degA=3, wband=1.0 / 128):
        P = Problem(an, ad, bn, bd, degA=degA); s.P = P; s.e0 = float(e0); s.gamma0 = gamma0; s.degA = degA
        nH = P.nH
        s.fnames = ['e', 'cal', 'cbe'] + ['HA%d' % j for j in range(degA + 1)] + ['HB%d' % j for j in range(nH)] \
            + ['HC%d' % j for j in range(nH)] + ['psiBa%d' % j for j in range(1, nH)] + ['psiCb%d' % j for j in range(1, nH)] + ['lam']
        s.fi = {n: i for i, n in enumerate(s.fnames)}; s.nf = len(s.fnames)
        # PSD blocks: (key, size, weight of lam)
        s.blocks = [(('F', X, k), m, 1.0) for X in 'PR' for k, m in enumerate(P.ms)]
        for X in 'ABG':
            for r, (g, dz, nrm) in enumerate(P.spec[X]):
                s.blocks.append((('S', X, r), len(P.zs[X, r]), wband if 13 in g else 1.0))
        s.blocks += [(('1', 'HA', i), m, 1.0) for i, m in enumerate(SIZESA)]
        for nm in ('HB', 'HC'): s.blocks += [(('1', nm, i), m, 1.0) for i, m in enumerate(SIZES1)]
        s.boff = {}; off = s.nf
        for key, m, w in s.blocks: s.boff[key] = off; off += m * m
        s.nv = off
        s._build()

    def _build(s):
        P = s.P; nm_ = len(P.mon); R, C, V = [], [], []; lamc = {}
        def add(r, c, v):
            if v: R.append(r); C.append(c); V.append(float(v))
        def addblk(r, key, a, c, v):
            """v * X[a][c] for the symmetric matrix X of block `key` (v is the total coefficient of the entry pair)."""
            m = dict((k, mm) for k, mm, w in s.blocks)[key]; w = dict((k, ww) for k, mm, ww in s.blocks)[key]; off = s.boff[key]
            if a == c:
                add(r, off + a * m + a, v); lamc[r] = lamc.get(r, 0.0) + w * v
            else:
                add(r, off + a * m + c, v / 2.0); add(r, off + c * m + a, v / 2.0)
        s._sz = {k: mm for k, mm, w in s.blocks}; s._w = {k: ww for k, mm, ww in s.blocks}
        def addblk(r, key, a, c, v):
            m = s._sz[key]; off = s.boff[key]
            if a == c:
                add(r, off + a * m + a, v); lamc[r] = lamc.get(r, 0.0) + s._w[key] * v
            else:
                add(r, off + a * m + c, v / 2.0); add(r, off + c * m + a, v / 2.0)
        # ---- the three identities  n_X lam_X = sum_r g_r z^T G_r z  (integer data)
        inv = {v: k for k, v in P.ix.items()}; Fkeys = {}
        for X in 'PR':
            for k, m in enumerate(P.ms):
                I, J, w = svec_idx(m)
                for idx in range(len(I)): Fkeys[P.Foff[X, k] + idx] = (('F', X, k), int(I[idx]), int(J[idx]))
        for var, tup in P.lin_polys().items():
            for xi, p in enumerate(tup[:3]):
                for mono, v in p.items():
                    r = xi * nm_ + P.mi[mono]
                    if var in inv:
                        if inv[var] in s.fi: add(r, s.fi[inv[var]], v)
                    else:
                        key, a, c = Fkeys[var]; addblk(r, key, a, c, v)
        for xi, X in enumerate('ABG'):
            bn, bd = P.band[X]
            for r_, (g, dz, nrm) in enumerate(P.spec[X]):
                z = P.zs[X, r_]; gp = gT(P.an, P.ad, bn, bd, g); key = ('S', X, r_)
                for a in range(len(z)):
                    for c in range(a, len(z)):
                        base = (z[a][0] + z[c][0], z[a][1] + z[c][1], z[a][2] + z[c][2])
                        for gm_, gv in gp.items():
                            mono = (base[0] + gm_[0], base[1] + gm_[1], base[2] + gm_[2])
                            addblk(xi * nm_ + P.mi[mono], key, a, c, -gv * (1 if a == c else 2))
        nrow = 3 * nm_; b = {}
        # ---- class A:  2 y H_A(1 - 2y^2) + (1 - y) sigma0 + y (1 - y)^2 sigma1 = 1 - gamma0 (1 - y)     (y^0 .. y^7)
        r0 = nrow; nA = 2 * s.degA + 2
        for j in range(s.degA + 1):
            u = [0] * (j + 1); u[j] = 1
            for k, v in enumerate(p1mul([0, 2], compQ(u))): add(r0 + k, s.fi['HA%d' % j], v)
        for i, mult in enumerate(([1, -1], [0, 1, -2, 1])):
            m = SIZESA[i]
            for a in range(m):
                for c in range(a, m):
                    for e_, cm in enumerate(mult):
                        if cm: addblk(r0 + a + c + e_, ('1', 'HA', i), a, c, cm * (1 if a == c else 2))
        b[r0] = 1.0 - s.gamma0; b[r0 + 1] = s.gamma0; nrow += nA
        # ---- classes B, C:  2 y H(1 - 2y^2) + s0 + y s1 + (1 - y^2)(s2 + y s3) = 1     (y^0 .. y^21)
        nq = 2 * P.deg + 2; mults = ([1], [0, 1], [1, 0, -1], [0, 1, 0, -1])
        for nm in ('HB', 'HC'):
            r0 = nrow
            for j in range(P.nH):
                u = [0] * (j + 1); u[j] = 1
                for k, v in enumerate(p1mul([0, 2], compQ(u))): add(r0 + k, s.fi['%s%d' % (nm, j)], v)
            for i, mult in enumerate(mults):
                m = SIZES1[i]
                for a in range(m):
                    for c in range(a, m):
                        for e_, cm in enumerate(mult):
                            if cm: addblk(r0 + a + c + e_, ('1', nm, i), a, c, cm * (1 if a == c else 2))
            b[r0] = 1.0; nrow += nq
        # ---- e = e0
        add(nrow, s.fi['e'], 1.0); b[nrow] = s.e0; nrow += 1
        for r, v in lamc.items(): add(r, s.fi['lam'], v)
        s.A = sp.csc_matrix((V, (R, C)), shape=(nrow, s.nv)); s.A.sum_duplicates()
        s.b = np.zeros(nrow)
        for r, v in b.items(): s.b[r] = v
        s.c = np.zeros(s.nv); s.c[s.fi['lam']] = -1.0

    def solve(s, resfile, prec=300, eps=1e-30, maxit=300, digits=90, lambdaStar=1e2, gammaStar=0.8, betaStar=0.1, betaBar=0.3,
              printto='display'):
        import sdpap
        fmt = '%%+%d.%dFe' % (digits + 10, digits)
        opt = {'epsilonStar': eps, 'epsilonDash': eps, 'mpfPrecision': prec, 'maxIteration': maxit, 'print': printto,
               'sdpaResult': resfile, 'xPrint': fmt, 'yPrint': fmt, 'sPrint': fmt,
               'lambdaStar': lambdaStar, 'lowerBound': -1e8, 'upperBound': 1e8, 'betaStar': betaStar, 'betaBar': betaBar,
               'gammaStar': gammaStar, 'numThreads': 1}
        t0 = time.time()
        x, y, info, tinfo, sinfo = sdpap.solve(s.A, sp.csc_matrix(s.b).T, sp.csc_matrix(s.c).T,
                                               sdpap.SymCone(f=s.nf, s=tuple(m for _, m, _ in s.blocks)),
                                               sdpap.SymCone(f=s.A.shape[0]), opt)
        x = np.asarray(x.todense()).ravel() if sp.issparse(x) else np.asarray(x).ravel()
        return x, sinfo, time.time() - t0

    def read_result(s, resfile, xdouble=None):
        """High-precision solution vector (list of mp numbers, the layout of the columns of A) from the result file."""
        txt = open(resfile).read(); i = txt.index('yMat ='); j = txt.find('main loop time', i)
        nums = re.findall(r'[+-]\d\.\d+e[+-]\d+', txt[i:j] if j > 0 else txt[i:])
        tot = 2 * s.nf + sum(m * m for _, m, _ in s.blocks)
        assert len(nums) == tot, (len(nums), tot)
        v = [mp.mpf(t) for t in nums]
        x = [v[k] - v[s.nf + k] for k in range(s.nf)] + v[2 * s.nf:]
        if xdouble is not None:
            err = max(abs(float(a) - float(b_)) for a, b_ in zip(x, xdouble)); assert err < 1e-9, ('layout mismatch', err)
        return x

    def residual(s, x):
        """max |A x - b| in multiprecision (the data of A, b are exact binary fractions)."""
        A = s.A.tocsr(); worst = mp.mpf(0)
        for r in range(A.shape[0]):
            acc = -mp.mpf(float(s.b[r]))
            for k in range(A.indptr[r], A.indptr[r + 1]): acc += mp.mpf(float(A.data[k])) * x[A.indices[k]]
            worst = max(worst, abs(acc))
        return worst

    def unpack(s, x):
        """Solution in real units as mp numbers / mp matrices (X = Y + w lam I).  Layout as `sdp3.Problem.unpack`."""
        P = s.P; lam = x[s.fi['lam']]
        def blk(key):
            m = s._sz[key]; off = s.boff[key]; w = mp.mpf(s._w[key])
            M = [[(x[off + a * m + c] + x[off + c * m + a]) / 2 + (w * lam if a == c else 0) for c in range(m)] for a in range(m)]
            return M
        g = lambda nm, j0, j1: [mp.mpf(0)] * j0 + [x[s.fi['%s%d' % (nm, j)]] for j in range(j0, j1)] + [mp.mpf(0)] * (P.nH - j1)
        sol = dict(e=x[s.fi['e']], cal=x[s.fi['cal']], cbe=x[s.fi['cbe']], lam=lam,
                   HA=g('HA', 0, s.degA + 1), HB=g('HB', 0, P.nH), HC=g('HC', 0, P.nH), psiBa=g('psiBa', 1, P.nH), psiCb=g('psiCb', 1, P.nH))
        for X in 'PR': sol['F' + X] = [blk(('F', X, k)) for k in range(len(P.ms))]
        for X in 'ABG': sol['S' + X] = [(g_, P.zs[X, r], blk(('S', X, r))) for r, (g_, dz, nrm) in enumerate(P.spec[X])]
        sol['G1d'] = {'HA': [blk(('1', 'HA', i)) for i in range(2)], 'HB': [blk(('1', 'HB', i)) for i in range(4)],
                      'HC': [blk(('1', 'HC', i)) for i in range(4)]}
        return sol

def mineigs(sol):
    """Smallest eigenvalue of every block (double precision is enough for a report; mp eigenvalues for tiny ones)."""
    out = {}
    def me(M):
        A = mp.matrix(M); return mp.eigsy(A, eigvals_only=True)[0]
    for X in 'PR':
        for k, F in enumerate(sol['F' + X]): out['F%s%d' % (X, k)] = me(F)
    for X in 'ABG':
        for r, (g, z, G) in enumerate(sol['S' + X]): out['S%s%d' % (X, r)] = me(G)
    for nm in ('HA', 'HB', 'HC'):
        for i, G in enumerate(sol['G1d'][nm]): out['1%s%d' % (nm, i)] = me(G)
    return out

if __name__ == '__main__':
    import argparse, pickle
    ap = argparse.ArgumentParser()
    ap.add_argument('--back', type=float, default=1e-6, help='e0 = float(E*) - back (rounded to a double)')
    ap.add_argument('--prec', type=int, default=300); ap.add_argument('--eps', type=float, default=1e-30)
    ap.add_argument('--maxit', type=int, default=300); ap.add_argument('--gamma', type=float, default=0.8)
    ap.add_argument('--gamma0', type=float, default=1.0 / 256); ap.add_argument('--tag', default='test')
    ap.add_argument('--digits', type=int, default=90)
    a = ap.parse_args()
    mp.mp.prec = 500
    ESTAR = mp.mpf(1) / 2 + 3 * mp.sqrt(2) + mp.sqrt(3)
    e0 = float(ESTAR) - a.back
    wd = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'capwork'); os.makedirs(wd, exist_ok=True)
    res = os.path.join(wd, 'sdpa_%s.res' % a.tag)
    t0 = time.time(); S = CapSDP(e0, gamma0=a.gamma0)
    print('built: %d rows, %d columns (%d free), nnz %d, %.0fs; E* - e0 = %.6e' % (S.A.shape[0], S.nv, S.nf, S.A.nnz, time.time() - t0, float(ESTAR - mp.mpf(e0))), flush=True)
    x, sinfo, t = S.solve(res, prec=a.prec, eps=a.eps, maxit=a.maxit, gammaStar=a.gamma, digits=a.digits)
    print('sdpa: %s, %d iterations, %.0fs' % (sinfo.get('phasevalue'), sinfo.get('iteration'), t), flush=True)
    pickle.dump(dict(x=x, sinfo=sinfo, e0=e0, gamma0=a.gamma0, args=vars(a)), open(os.path.join(wd, 'sdpa_%s.pkl' % a.tag), 'wb'))
    print('lam (double) = %.6e; read the result file with CapSDP.read_result after this process has exited' % x[S.fi['lam']])
