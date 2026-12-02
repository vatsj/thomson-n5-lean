"""Float SDP for the Case 1 certificate, formulated directly in the basis of the Lean checker `Cert3`
(coefficient matching of the polynomial identity `Cert3.idE`, no sampling), jointly with the
one-dimensional minorant certificate `CutOneD.Cert` for H <= phi on the cut.

Unknowns (real units, i.e. integers / Lam):
  e, h_0..h_DH, F_k (k < K, size ms[k]), SOS Gram blocks B_r, 1-D blocks A0..A3.
Identities (n points, C = C(n,2)):
  2(n-1)C sum_j h_j (u^j+v^j+t^j) - 6(n-1) e - C Ftot(F) - 6(n-1)C sum_r sum_{sigma in perms_r} [g_r z_r^T B_r z_r](sigma x) = 0
  1 - 2 y H(1-2y^2) - (A0 + y A1 + (mu - nu y^2) A2 + y (mu - nu y^2) A3) = 0
"""
import numpy as np, scipy.sparse as sp, clarabel
from math import comb
from poly import *


class Spec:
    def __init__(s, n=5, d=5, ms=None, DH=None, an=-9, ad=10, mu=19, nu=20, sos=None):
        s.n, s.d, s.an, s.ad, s.mu, s.nu = n, d, an, ad, mu, nu
        s.ms = ms if ms is not None else [d + 1 - k for k in range(d + 1)]
        s.DH = 2 * d if DH is None else DH
        # SOS blocks: (multiplier codes, list of perm codes sharing the Gram matrix, basis)
        s.sos = sos if sos is not None else [([], [0], monos(d)), ([10], [0, 2, 5], monos(d - 1)),
                                             ([4], [0, 2, 5], monos(d - 1)), ([3], [0], monos(d - 2))]
        m1 = s.DH + 1  # 1-D: degree of Lam - 2yQ(1-2y^2) is 2 DH + 1
        s.one = [m1, m1, m1 - 1, m1 - 1]
        s.C = comb(n, 2)


def tri(m):
    return [(a, c) for c in range(m) for a in range(c + 1)]  # clarabel: upper triangle, column order


def build(s):
    """Return variable layout and the equality system  Aeq x = beq."""
    n, C = s.n, s.C
    lay = {}
    off = 0
    lay['e'] = off; off += 1
    lay['h'] = off; off += s.DH + 1
    lay['F'] = []
    for m in s.ms:
        lay['F'].append(off); off += m * (m + 1) // 2
    lay['S'] = []
    for g, perms, zs in s.sos:
        lay['S'].append(off); off += len(zs) * (len(zs) + 1) // 2
    lay['A'] = []
    for m in s.one:
        lay['A'].append(off); off += m * (m + 1) // 2
    lay['N'] = off
    rows = {}  # monomial -> {var: coeff}
    def put(key, var, c):
        rows.setdefault(key, {})
        rows[key][var] = rows[key].get(var, 0) + c
    r2 = np.sqrt(2.0)
    # e
    put(('3', (0, 0, 0)), lay['e'], -6 * (n - 1))
    # h
    for j in range(s.DH + 1):
        for m in [(j, 0, 0), (0, j, 0), (0, 0, j)]:
            put(('3', m), lay['h'] + j, 2 * (n - 1) * C)
    # F
    Q = Q3(len(s.ms))
    for k, m in enumerate(s.ms):
        for idx, (a, c) in enumerate(tri(m)):
            g = pmul(mono(a, c, 0), Q[k])
            if a != c:
                g = padd(g, pmul(mono(c, a, 0), Q[k]))
            p = ftot_term(n, g)
            w = 1.0 if a == c else 1 / r2
            for mon, co in p.items():
                put(('3', mon), lay['F'][k] + idx, -C * co * w)
    # SOS
    for r, (g, perms, zs) in enumerate(s.sos):
        gp = g_poly(g, s.an, s.ad)
        for idx, (a, c) in enumerate(tri(len(zs))):
            za, zc = zs[a], zs[c]
            base = pmul(gp, mono(za[0] + zc[0], za[1] + zc[1], za[2] + zc[2]))
            p = psum([sbst(base, PERM3[sg]) for sg in perms])
            w = 1.0 if a == c else r2
            for mon, co in p.items():
                put(('3', mon), lay['S'][r] + idx, -6 * (n - 1) * C * co * w)
    rhs = {}
    # 1-D: 1 - 2 y sum_j h_j (1-2y^2)^j - ... = 0
    rhs[('1', 0)] = -1.0
    for j in range(s.DH + 1):
        pj = p1mul([0, -2], compQ([0] * j + [1]))
        for i, co in enumerate(pj):
            if co:
                put(('1', i), lay['h'] + j, co)
    mults = [[1], [0, 1], [s.mu, 0, -s.nu], [0, s.mu, 0, -s.nu]]
    for q, m in enumerate(s.one):
        for idx, (a, c) in enumerate(tri(m)):
            w = 1.0 if a == c else r2
            for i, co in enumerate(mults[q]):
                if co:
                    put(('1', i + a + c), lay['A'][q] + idx, -co * w)
    keys = sorted(rows)
    I, J, X = [], [], []
    for i, key in enumerate(keys):
        for v, c in rows[key].items():
            I.append(i); J.append(v); X.append(c)
    A = sp.csc_matrix((X, (I, J)), shape=(len(keys), lay['N']))
    b = np.array([rhs.get(k, 0.0) for k in keys])
    return lay, A, b, keys


def psd_blocks(s, lay):
    out = [(o, m) for o, m in zip(lay['F'], s.ms)]
    out += [(o, len(z)) for o, (_, _, z) in zip(lay['S'], s.sos)]
    out += list(zip(lay['A'], s.one))
    return out


def svecI(m):
    return np.array([1.0 if a == c else 0.0 for a, c in tri(m)])


def smat(x, m):
    A = np.zeros((m, m))
    for v, (a, c) in zip(x, tri(m)):
        A[a, c] = A[c, a] = v if a == c else v / np.sqrt(2)
    return A


def solve(s, built=None, efix=None, weights=None, tol=1e-11, verbose=False):
    """efix=None: maximise e.  efix=value: fix e and maximise lam with block_b >= lam * weights[b] * I."""
    lay, A, b, keys = built or build(s)
    N = lay['N']
    blocks = psd_blocks(s, lay)
    nv = N + (1 if efix is not None else 0)
    Aeq = sp.hstack([A, sp.csc_matrix((A.shape[0], nv - N))]).tocsc()
    parts, rhs, cones = [Aeq], [b], [clarabel.ZeroConeT(A.shape[0])]
    if efix is not None:
        E = sp.csc_matrix(([1.0], ([0], [lay['e']])), shape=(1, nv))
        parts.append(E); rhs.append(np.array([efix])); cones.append(clarabel.ZeroConeT(1))
    for bi, (o, m) in enumerate(blocks):
        nt = m * (m + 1) // 2
        I = list(range(nt)); J = list(range(o, o + nt)); X = [-1.0] * nt
        if efix is not None:
            w = 1.0 if weights is None else weights[bi]
            sv = svecI(m)
            for i in np.nonzero(sv)[0]:
                I.append(int(i)); J.append(N); X.append(w)
        parts.append(sp.csc_matrix((X, (I, J)), shape=(nt, nv))); rhs.append(np.zeros(nt))
        cones.append(clarabel.PSDTriangleConeT(m))
    Afull = sp.vstack(parts).tocsc(); bfull = np.concatenate(rhs)
    q = np.zeros(nv)
    if efix is None:
        q[lay['e']] = -1
    else:
        q[N] = -1
    st = clarabel.DefaultSettings(); st.verbose = verbose
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol; st.max_iter = 500
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), q, Afull, bfull, cones, st).solve()
    x = np.array(sol.x)
    return x, str(sol.status), (lay, A, b, keys)


def mats(s, lay, x):
    return [smat(x[o:o + m * (m + 1) // 2], m) for o, m in psd_blocks(s, lay)]


ESTAR = 0.5 + 3 * 2 ** 0.5 + 3 ** 0.5

if __name__ == '__main__':
    import sys, time
    for d in [int(a) for a in sys.argv[1:]] or [3, 4, 5]:
        s = Spec(d=d)
        t0 = time.time(); bl = build(s); t1 = time.time()
        x, st, _ = solve(s, bl)
        print(f"d={d} ms={s.ms} DH={s.DH} nvar={bl[0]['N']} neq={bl[1].shape[0]} status={st} e-E*={x[0]-ESTAR:.6e} build={t1-t0:.1f}s solve={time.time()-t1:.1f}s", flush=True)
