"""Generator of the Case 1 certificate for N = 5 (cut -9/10): float SDP -> integers over Lam ->
exact repair -> exact verification -> case1_cert.json.  Then emit.py writes ThomsonN5/Case1Data.lean.

  cd ~/repos/thomson-research/threepoint
  uv run -q python -W ignore ~/repos/thomson-n5-lean/certs/case1/gen.py      # solve, round, repair, verify
  uv run -q python ~/repos/thomson-n5-lean/certs/case1/emit.py               # write Case1Data.lean

Files: poly.py (exact polynomials, the pieces of `Cert3.idE`), sdp.py (the float SDP), extree.py
(node-for-node port of the Lean expression trees and of `Cert.chk`), gen.py (this file), emit.py.

1. Formulation (sdp.py).  No sampling: the unknowns are e, the coefficients of H, the F-blocks (basis
   u^a v^b Q_k, as `Cert.fkE`), one Gram matrix per SOS multiplier (1; 10x+9 shared by x = u, v, t through
   `SBlk.sigma`; the Gram determinant) and the four Gram matrices of the 1-D certificate of H <= phi
   (`CutOneD.Cert`, multipliers 1, y, 19-20y^2, y(19-20y^2)).  The constraints are the coefficients of
   `Cert3.idE` (2(n-1)C hE - 6(n-1) eps - C Ftot - 6(n-1)C sum SOS = 0, one equation per monomial) and
   of the 1-D identity, all blocks PSD.  Phase 1 maximises e.  Phase 2 fixes e = E* + TARGET below the
   optimum and maximises lam subject to every block >= lam I, so the solution is strictly feasible.
2. Rounding.  A block A is stored as sum_q d_q l_q l_q^T with l_q = round(2^p L_q), d_q = round(Lam D_q / 4^p)
   from the float factorisation A = L D L^T.  Such a block is exactly PSD whatever the rounding error,
   so h, eps, the F-blocks and the SOS blocks with a nontrivial multiplier are rounded freely
   (to multiples of 6, 20, 48 and 2, which makes the residual below divisible by 6(n-1)C = 240 and
   even off the squares).
3. Repair.  The multiplier-1 block B0 is factored after subtracting mu I (mu = lam / 2), and its
   remainder Delta is *defined* from the exact integer residual of the identity: the coefficient of a
   square monomial z_i^2 goes to Delta_ii, any other coefficient is split over one symmetric pair.
   Delta_ii is about mu Lam and the off-diagonal entries are rounding noise, so Delta is diagonally
   dominant, which is what `Blk.ok` checks.  In one variable the same is done with A0 (even powers of
   y) and A1 (odd powers): the residual is a nonnegative combination of the squares y^(2i), y y^(2i).
4. Exact verification (integers / Fractions only): (a) the Lean check re-implemented node for node
   (`Blk.ok`, the Kronecker check `chk` of `Cert3.idE`), (b) an independent expansion of the identity
   without expression trees, (c) the 1-D identity `CutOneD.Cert.diff`, (d) eps / Lam >= E_upper + eta.
"""
import sys, json, os, argparse
from fractions import Fraction
from math import comb, isqrt
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import poly as P
import sdp
import extree as X

ap = argparse.ArgumentParser()
ap.add_argument('--d', type=int, default=3)           # degree of the SOS monomials
ap.add_argument('--target', type=float, default=2.6e-3)  # e = E* + target
ap.add_argument('--eta', type=str, default='1/400')   # margin claimed in Lean
ap.add_argument('--L', type=int, default=112)         # Lam = 2^L
ap.add_argument('--p', type=int, default=32)          # columns scaled by 2^p
ap.add_argument('--out', type=str, default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'case1_cert.json'))
args = ap.parse_args()
n, d, an, ad, mu, nu = 5, args.d, -9, 10, 19, 20
L2, p = args.L, args.p
Lam = 1 << L2
C = comb(n, 2)

# ---------------------------------------------------------------- float SDP
ms = [d + 1 - k for k in range(d)]            # F blocks k = 0 .. d-1 (the 1x1 block k = d is not needed)
sos = [([], [0], P.monos(d)), ([10], [0, 2, 5], P.monos(d - 1)), ([3], [0], P.monos(d - 2))]
spec = sdp.Spec(n=n, d=d, ms=ms, an=an, ad=ad, mu=mu, nu=nu, sos=sos)
built = sdp.build(spec)
x1, st1, _ = sdp.solve(spec, built)
print(f"phase 1: {st1}  e_opt - E* = {x1[0] - sdp.ESTAR:.6e}")
efix = sdp.ESTAR + args.target
assert efix < x1[0]
x2, st2, _ = sdp.solve(spec, built, efix=efix)
lam = x2[-1]
x = x2[:-1]
lay = built[0]
print(f"phase 2: {st2}  e - E* = {args.target:.3e}  lam = {lam:.3e}  eq.residual = {abs(built[1] @ x - built[2]).max():.1e}")
assert lam > 1e-8
M = sdp.mats(spec, lay, x)
Ff, Sf, Af = M[:len(ms)], M[len(ms):len(ms) + len(sos)], M[len(ms) + len(sos):]
hf = x[lay['h']:lay['h'] + spec.DH + 1]

# ---------------------------------------------------------------- rounding
def ldl_int(A, mult=1):
    """Integers d_q (multiples of mult) and columns l_q with Lam A ~ sum_q d_q l_q l_q^T (exactly PSD)."""
    Ch = np.linalg.cholesky(A)
    dg = np.diag(Ch)
    Lf, Df = Ch / dg, dg ** 2
    m = len(A)
    l = [[int(round(float(Lf[a, q]) * 2.0 ** p)) for a in range(m)] for q in range(m)]
    dd = [mult * int(round(float(Df[q]) * 2.0 ** (L2 - 2 * p) / mult)) for q in range(m)]
    assert all(v >= 0 for v in dd)
    return dd, l

def zeros(m):
    return [[0] * m for _ in range(m)]

h = [6 * int(round(float(v) * 2.0 ** L2 / 6)) for v in hf]
eps = 20 * int(round(efix * 2.0 ** L2 / 20))
F = []
for k, m in enumerate(ms):
    dd, l = ldl_int(Ff[k], mult=48)
    F.append(X.Blk(dd, l, zeros(m)))
mu0 = lam / 2
S = []   # SBlk tuples (g, sigma, z, Blk) in Lean order
dd0, l0 = ldl_int(Sf[0] - mu0 * np.eye(len(sos[0][2])))
B0 = X.Blk(dd0, l0, [])
S.append(([], 0, sos[0][2], B0))
for r in range(1, len(sos)):
    g, perms, zs = sos[r]
    dd, l = ldl_int(Sf[r], mult=2)
    B = X.Blk(dd, l, [])
    for sg in perms:
        S.append((g, sg, zs, B))

# ---------------------------------------------------------------- exact repair of the 3-variable identity
res = X.expand(X.idE(n, eps, h, F, S, an, ad))     # = 240 z^T Delta z  must hold
z0 = sos[0][2]
idx = {m_: i for i, m_ in enumerate(z0)}
Delta = zeros(len(z0))
for m_, co in res.items():
    assert co % (6 * (n - 1) * C) == 0, (m_, co)
    co //= 6 * (n - 1) * C
    assert sum(m_) <= 2 * d
    if all(e % 2 == 0 for e in m_):
        i = idx[tuple(e // 2 for e in m_)]
        Delta[i][i] += co
    else:
        assert co % 2 == 0, (m_, co)
        best = None
        for a, za in enumerate(z0):
            zc = tuple(e - f for e, f in zip(m_, za))
            if min(zc) >= 0 and zc in idx and idx[zc] != a:
                key = abs(sum(za) - sum(zc))
                if best is None or key < best[0]:
                    best = (key, a, idx[zc])
        _, a, cc = best
        Delta[a][cc] += co // 2
        Delta[cc][a] += co // 2
B0.D = Delta
ratio = min(Delta[i][i] / max(1, sum(abs(v) for j, v in enumerate(Delta[i]) if j != i)) for i in range(len(z0)))
print(f"S0 remainder: min diag / Lam = {min(Delta[i][i] for i in range(len(z0))) / Lam:.3e} (mu = {mu0:.3e}); "
      f"min dominance ratio = {ratio:.3e}")

# ---------------------------------------------------------------- 1-D certificate (CutOneD.Cert)
def sq_sum(Lst):
    r = []
    for dq, rho in Lst:
        r = P.p1add(P.p1mul([dq], P.p1mul(rho, rho)), r)
    return r

def cut_diff(Lam_, Q, A):
    """Lean `CutOneD.Cert.diff mu nu`."""
    lhs = P.p1add([Lam_], P.p1mul([0, 2], P.compQ(Q)), -1)
    rhs = P.p1add(P.p1add(sq_sum(A[0]), P.p1mul([0, 1], sq_sum(A[1]))),
                  P.p1add(P.p1mul([mu, 0, -nu], sq_sum(A[2])), P.p1mul([0, mu, 0, -nu], sq_sum(A[3]))))
    return P.p1add(lhs, rhs, -1)

A = []
for q in range(4):
    Aq = Af[q] - (mu0 * np.eye(len(Af[q])) if q < 2 else 0)
    dd, l = ldl_int(Aq)
    A.append([(dd[i], l[i]) for i in range(len(dd))])
r1 = cut_diff(Lam, h, A)
m1 = spec.one[0]
assert len(r1) <= 2 * m1
unit = lambda i: [0] * i + [1]
mind = None
for i, co in enumerate(r1):
    assert co >= 0, (i, co)
    A[i % 2].append((co, unit(i // 2)))
    mind = co if mind is None else min(mind, co)
print(f"1-D remainder: min diag / Lam = {mind / Lam:.3e}")

# ---------------------------------------------------------------- exact verification
# (a) Lean-faithful: block checks and the Kronecker check of the full identity expression
tree = X.idE(n, eps, h, F, S, an, ad)
ok, w, D, l1 = X.chk(tree)
assert ok, "Kronecker check failed"
assert all(F[k].ok(len(F[k].D)) for k in range(len(F)))
assert all(s[3].ok(len(s[2])) for s in S)
assert X.expand(tree) == {}
# (b) independent expansion with poly.py (no expression trees)
Q = P.Q3(len(ms))
ent = lambda B, m: [[B.ent(m, a, cc) for cc in range(m)] for a in range(m)]
tot = P.pscale(2 * (n - 1) * C, P.psum([{(j, 0, 0): h[j]} for j in range(len(h))] + [{(0, j, 0): h[j]} for j in range(len(h))]
                                       + [{(0, 0, j): h[j]} for j in range(len(h))]))
tot = P.padd(tot, {(0, 0, 0): 6 * (n - 1) * eps}, -1)
for k, m in enumerate(ms):
    E = ent(F[k], m)
    g = P.pmul(P.psum([P.pscale(E[a][cc], P.mono(a, cc, 0)) for a in range(m) for cc in range(m)]), Q[k])
    tot = P.padd(tot, P.ftot_term(n, g), -C)
for g, sg, zs, B in S:
    pol = P.sbst(P.pmul(P.g_poly(g, an, ad), P.gram_poly(ent(B, len(zs)), zs)), P.PERM3[sg])
    tot = P.padd(tot, pol, -6 * (n - 1) * C)
assert tot == {}, "independent identity check failed"
# (c) 1-D identity, all coefficients zero
assert all(v == 0 for v in cut_diff(Lam, h, A)) and all(dq >= 0 for Aq in A for dq, _ in Aq)
# (d) margin: eps / Lam >= E_upper + eta, with E_upper from integer square roots
eta = Fraction(args.eta)
s2 = Fraction(isqrt(2 * 10 ** 18) + 1, 10 ** 9)
s3 = Fraction(isqrt(3 * 10 ** 18) + 1, 10 ** 9)
Eup = Fraction(1, 2) + 3 * s2 + s3
assert Fraction(eps, Lam) >= Eup + eta
print(f"VERIFIED exactly: identity (tree size {X.size(tree)}, w = {w}, D = {D}), blocks, 1-D identity; "
      f"eps/Lam - E_upper = {float(Fraction(eps, Lam) - Eup):.6e} >= eta = {eta}")

out = dict(n=n, d=d, L=L2, p=p, an=an, ad=ad, mu=mu, nu=nu, eta=args.eta, target=args.target, h=h, eps=eps,
           F=[dict(d=b.d, l=b.l, D=b.D) for b in F],
           S=[dict(g=g, sigma=sg, z=[list(m_) for m_ in zs], d=B.d, l=B.l, D=B.D) for g, sg, zs, B in S],
           A=[[[dq, rho] for dq, rho in Aq] for Aq in A], w=w, D=D, l1=l1)
json.dump(out, open(args.out, 'w'))
print("wrote", args.out, os.path.getsize(args.out), "bytes")
