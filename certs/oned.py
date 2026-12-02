"""One-dimensional minorant certificates  H = Q / Lam <= phi  on  t >= lo  (format of `ThomsonN5/SlabHead.lean`).

With y = sqrt((1 - t)/2):  H <= phi  iff  q(y) = Lam - 2 y Q(1 - 2 y^2) >= 0 on 0 <= y, nu2 y^2 <= mu2.
Certificate:  m q = s0 + y s1 + (mu2 - nu2 y^2) s2 + y (mu2 - nu2 y^2) s3,  each s_i a weighted sum of squares of
integer polynomials with natural weights.

Float step: the four Gram matrices (monomial basis in y) come from the main SDP (sdp3.py), where they are
constrained to be >= tau I; `solve_1d` is a standalone version (maximise tau for a given H).
Exact step: s2, s3 are defined by rounded LDL factors; the exact integer residual is put on the diagonals of the Gram
matrices of s0 (even powers) and s1 (odd powers); these two are then written as rounded LDL factors plus an exact
diagonally dominant remainder, which is a sum of squares of monomials and of (y^i +- y^j).
"""
import numpy as np, clarabel, scipy.sparse as sp, mpmath as mp
from lean_mirror import p1add, p1mul, p1scale, compQ, cert1_check
from roundlib import factor_round, gram_of

def svec_idx(m):
    I, J = [], []
    for j in range(m):
        for i in range(j + 1): I.append(i); J.append(j)
    I, J = np.array(I), np.array(J); return I, J, np.where(I == J, 1.0, np.sqrt(2))

def smat(x, m):
    I, J, w = svec_idx(m); A = np.zeros((m, m)); A[I, J] = x / w; A[J, I] = x / w; return A

def solve_1d(qc, c2, sizes=(11, 11, 10, 10), verbose=False):
    """qc: float coefficients of q(y)/Lam (degree <= 21).  Returns (tau, [G0, G1, G2, G3]) with
    q = z^T G0 z + y z^T G1 z + (c2 - y^2)(z^T G2 z + y z^T G3 z)."""
    mults = [np.array([1.0]), np.array([0.0, 1.0]), np.array([c2, 0.0, -1.0]), np.array([0.0, c2, 0.0, -1.0])]
    nq = 22; offs = []; nv = 1
    for m in sizes: offs.append(nv); nv += m * (m + 1) // 2
    rows, cols, vals = [], [], []
    for mult, m, off in zip(mults, sizes, offs):
        I, J, w = svec_idx(m)
        for idx in range(len(I)):
            for e, cm in enumerate(mult):
                if cm:
                    rows.append(I[idx] + J[idx] + e); cols.append(off + idx); vals.append(cm * (w[idx] if I[idx] != J[idx] else 1.0))
    Aeq = sp.csc_matrix((vals, (rows, cols)), shape=(nq, nv)); beq = np.zeros(nq); beq[:len(qc)] = qc
    blocks = [Aeq]; rhs = [beq]; cones = [clarabel.ZeroConeT(nq)]
    for m, off in zip(sizes, offs):
        nf = m * (m + 1) // 2; I, J, w = svec_idx(m)
        B = sp.lil_matrix((nf, nv)); B[np.arange(nf), off + np.arange(nf)] = -1.0; B[np.arange(nf)[I == J], 0] = 1.0
        blocks.append(B.tocsc()); rhs.append(np.zeros(nf)); cones.append(clarabel.PSDTriangleConeT(m))
    c = np.zeros(nv); c[0] = -1
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.max_iter = 500
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = 1e-11
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), c, sp.vstack(blocks).tocsc(), np.concatenate(rhs), cones, st).solve()
    x = np.array(sol.x)
    return x[0], [smat(x[off:off + m * (m + 1) // 2], m) for m, off in zip(sizes, offs)], str(sol.status)

def sq_terms_free(A, s):
    """Weighted squares (d_q, rho_q) with sum d_q rho_q^2 ~ z^T A z (A an mp/int matrix), and its exact integer Gram."""
    d, l = factor_round(A, s, False)
    return [(dq, lq) for dq, lq in zip(d, l) if dq > 0], gram_of(d, l)

def sq_terms_exact(M, s, delta):
    """Weighted squares representing z^T M z exactly for the integer matrix M; None if the remainder is not
    diagonally dominant."""
    r = len(M); A = [[M[i][j] - (delta if i == j else 0) for j in range(r)] for i in range(r)]
    d, l = factor_round(A, s, False); G = gram_of(d, l)
    D = [[M[i][j] - G[i][j] for j in range(r)] for i in range(r)]
    terms = [(dq, lq) for dq, lq in zip(d, l) if dq > 0]
    for i in range(r):
        w = D[i][i] - sum(abs(D[i][j]) for j in range(r) if j != i)
        if w < 0 or any(D[i][j] != D[j][i] for j in range(r)): return None
        if w: terms.append((w, [0] * i + [1]))
        for j in range(i + 1, r):
            if D[i][j]:
                rho = [0] * (j + 1); rho[i] = 1; rho[j] = 1 if D[i][j] > 0 else -1; terms.append((abs(D[i][j]), rho))
    return terms

def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p

def poly_of_gram(M):
    r = len(M); out = [0] * (2 * r - 1)
    for a in range(r):
        for c in range(r): out[a + c] += M[a][c]
    return out

def make_cert1(Q, Lam, mu2, nu2, s=32, m=1, verbose=True, tag='', G=None):
    """Exact 1-D certificate for H = Q/Lam <= phi on nu2 (1 - t) <= 2 mu2.  Returns (Par, cert dict, info).
    G: float Gram matrices for the multipliers 1, y, (mu2/nu2 - y^2), y (mu2/nu2 - y^2) (from the main SDP); if None
    they are computed here by `solve_1d`."""
    P = (mu2, nu2, 0, 0)
    qint = p1add([Lam], p1scale(-1, p1mul([0, 2], compQ(Q))))          # Lam - 2 y Q(1 - 2 y^2)
    qc = np.array([float(mp.mpf(x) / Lam) for x in qint])
    if G is None: tau, G, status = solve_1d(qc, mu2 / nu2)
    else: tau, status = min(np.linalg.eigvalsh(g)[0] for g in G), 'from the main SDP'
    scale = m * Lam
    # free terms (multiplier mu2 - nu2 y^2): integer Gram ~ scale / nu2 * G_i
    t2, M2 = sq_terms_free([[mp.mpf(float(x)) * scale / nu2 for x in row] for row in G[2]], s)
    t3, M3 = sq_terms_free([[mp.mpf(float(x)) * scale / nu2 for x in row] for row in G[3]], s)
    R = p1scale(m, qint)
    R = p1add(R, p1scale(-1, p1mul([mu2, 0, -nu2], poly_of_gram(M2))))
    R = p1add(R, p1scale(-1, p1mul([0, mu2, 0, -nu2], poly_of_gram(M3))))
    M0 = [[int(mp.nint(mp.mpf(float(x)) * scale)) for x in row] for row in G[0]]
    M1 = [[int(mp.nint(mp.mpf(float(x)) * scale)) for x in row] for row in G[1]]
    for M in (M0, M1):
        for i in range(len(M)):
            for j in range(i): M[i][j] = M[j][i]
    R = p1add(R, p1scale(-1, p1add(poly_of_gram(M0), [0] + poly_of_gram(M1))))
    R = R + [0] * (22 - len(R)); assert all(x == 0 for x in R[22:])
    worst = max(abs(x) for x in R[:22])
    for j in range(22):
        if j % 2 == 0: M0[j // 2][j // 2] += R[j]
        else: M1[(j - 1) // 2][(j - 1) // 2] += R[j]
    lam0 = min(np.linalg.eigvalsh(np.array(M0, dtype=float) / scale)); lam1 = min(np.linalg.eigvalsh(np.array(M1, dtype=float) / scale))
    t0 = sq_terms_exact(M0, s, int(lam0 * scale / 2)) if lam0 > 0 else None
    t1 = sq_terms_exact(M1, s, int(lam1 * scale / 2)) if lam1 > 0 else None
    info = dict(tau=tau, status=status, residual=worst / scale, lam0=lam0, lam1=lam1)
    if verbose: print('  1-D %s: tau %.3e (%s), absorbed residual %.2e, lambda_min after repair %.3e %.3e' % (tag, tau, status, worst / scale, lam0, lam1))
    if t0 is None or t1 is None: return P, None, info
    tr = lambda ts: [(d, trim(r)) for d, r in ts]
    cert = dict(m=m, Lam=Lam, Q=list(Q), terms=[(False, False, False, tr(t0)), (True, False, False, tr(t1)),
                                                 (False, True, False, tr(t2)), (True, True, False, tr(t3))])
    assert cert1_check(P, cert), '1-D certificate failed the exact check'
    return P, cert, info
