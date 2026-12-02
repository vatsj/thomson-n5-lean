"""Node-for-node Python port of the Lean expression trees of `Cert3.idE` (Kron.Ex, Cert.lean), with
the statistics the Kronecker check uses: (l1, deg u, deg v, deg t, Kronecker value) and an exact
expansion to a polynomial.  Trees are nested tuples ('c', n) | ('m', a, b, d) | ('+', p, q) | ('*', p, q)."""
import sys
from math import comb
sys.setrecursionlimit(100000)

c = lambda n: ('c', n)
mon = lambda a, b, d: ('m', a, b, d)
add = lambda p, q: ('+', p, q)
mul = lambda p, q: ('*', p, q)
U, V, T = mon(1, 0, 0), mon(0, 1, 0), mon(0, 0, 1)
neg = lambda e: mul(c(-1), e)
sub = lambda e, f: add(e, neg(f))
smul = lambda a, e: mul(c(a), e)
sq = lambda e: mul(e, e)


def sumE(l):
    r = c(0)
    for e in reversed(l):
        r = add(e, r)
    return r


sumRange = lambda r, f: sumE([f(i) for i in range(r)])
smulNZ = lambda a, e: c(0) if a == 0 else smul(a, e)


def getD(l, i, dflt):
    return l[i] if i < len(l) else dflt


class Blk:
    def __init__(s, d, l, D):
        s.d, s.l, s.D = d, l, D
    dq = lambda s, q: getD(s.d, q, 0)
    lq = lambda s, q, a: getD(getD(s.l, q, []), a, 0)
    dl = lambda s, a, cc: getD(getD(s.D, a, []), cc, 0)
    def ent(s, r, a, cc):
        return sum(s.dq(q) * s.lq(q, a) * s.lq(q, cc) for q in range(r)) + s.dl(a, cc)
    def ok(s, r):
        return all(s.dq(i) >= 0 and all(s.dl(i, j) == s.dl(j, i) for j in range(r))
                   and sum(abs(s.dl(i, j)) for j in range(r) if j != i) <= s.dl(i, i) for i in range(r))


def q3E(k):
    if k == 0:
        return c(1)
    if k == 1:
        return sub(T, mul(U, V))
    return sub(mul(smul(2, sub(T, mul(U, V))), q3E(k - 1)),
               mul(mul(sub(c(1), sq(U)), sub(c(1), sq(V))), q3E(k - 2)))


def sbst(i, j, k, e):
    t = e[0]
    if t == 'c':
        return e
    if t == 'm':
        _, a, b, d = e
        f = lambda x: (a if i == x else 0) + (b if j == x else 0) + (d if k == x else 0)
        return mon(f(0), f(1), f(2))
    return (t, sbst(i, j, k, e[1]), sbst(i, j, k, e[2]))


def fpE(r, b):
    return add(sumRange(r, lambda q: smulNZ(b.dq(q), mul(sumRange(r, lambda a: smulNZ(b.lq(q, a), mon(a, 0, 0))),
                                                         sumRange(r, lambda a: smulNZ(b.lq(q, a), mon(0, a, 0)))))),
               sumRange(r, lambda a: sumRange(r, lambda cc: smulNZ(b.dl(a, cc), mon(a, cc, 0)))))


fkE = lambda r, b, k: mul(fpE(r, b), q3E(k))


def sixE(i, j, k, e):
    return add(add(add(add(add(sbst(i, j, k, e), sbst(i, k, j, e)), sbst(j, i, k, e)), sbst(j, k, i, e)),
                   sbst(k, i, j, e)), sbst(k, j, i, e))


def c1FtotK(n, e):
    return add(add(smul((n - 1) * (n - 2), sixE(0, 1, 2, e)),
                   smul(n - 1, add(add(sixE(0, 0, 3, e), sixE(1, 1, 3, e)), sixE(2, 2, 3, e)))),
               sixE(3, 3, 3, e))


ftotE = lambda n, K, fs: sumRange(K, lambda k: c1FtotK(n, fs(k)))


def zt(zs, a):
    return getD(zs, a, (0, 0, 0))


zmon = lambda zs, a: mon(*zt(zs, a))
zzmon = lambda zs, a, cc: mon(*[x + y for x, y in zip(zt(zs, a), zt(zs, cc))])


def sqfE(b, zs):
    n = len(zs)
    return add(sumRange(n, lambda q: smulNZ(b.dq(q), sq(sumRange(n, lambda a: smulNZ(b.lq(q, a), zmon(zs, a)))))),
               sumRange(n, lambda a: sumRange(n, lambda cc: smulNZ(b.dl(a, cc), zzmon(zs, a, cc)))))


def codeE(an, ad, code):
    tab = {0: lambda: sub(c(1), sq(U)), 1: lambda: sub(c(1), sq(V)), 2: lambda: sub(c(1), sq(T)),
           3: lambda: sub(add(c(1), smul(2, mul(U, mul(V, T)))), add(sq(U), add(sq(V), sq(T)))),
           4: lambda: sub(c(1), U), 5: lambda: add(c(1), U), 6: lambda: sub(c(1), V), 7: lambda: add(c(1), V),
           8: lambda: sub(c(1), T), 9: lambda: add(c(1), T),
           10: lambda: sub(smul(ad, U), c(an)), 11: lambda: sub(smul(ad, V), c(an)),
           12: lambda: sub(smul(ad, T), c(an))}
    return tab[code]() if code in tab else c(1)


def gE(an, ad, g):
    r = c(1)
    for code in reversed(g):
        r = mul(codeE(an, ad, code), r)
    return r


PERM3 = {0: (0, 1, 2), 1: (0, 2, 1), 2: (1, 0, 2), 3: (1, 2, 0), 4: (2, 0, 1)}
perm3 = lambda s: PERM3.get(s, (2, 1, 0))


def sblkE(an, ad, s):
    g, sg, z, B = s
    return sbst(*perm3(sg), mul(gE(an, ad, g), sqfE(B, z)))


def hE(h):
    return sumRange(len(h), lambda j: smulNZ(h[j], add(add(mon(j, 0, 0), mon(0, j, 0)), mon(0, 0, j))))


def idE(n, eps, h, F, S, an, ad):
    C = comb(n, 2)
    m = lambda k: len(F[k].D)
    return sub(sub(sub(smul(2 * (n - 1) * C, hE(h)), c(6 * (n - 1) * eps)),
                   smul(C, ftotE(n, len(F), lambda k: fkE(m(k), F[k], k)))),
               smul(6 * (n - 1) * C, sumE([sblkE(an, ad, s) for s in S])))


def stat(e, w=None, D=None):
    """(l1, dx, dy, dz, kev); kev is None when w is None."""
    t = e[0]
    if t == 'c':
        return (abs(e[1]), 0, 0, 0, e[1])
    if t == 'm':
        _, a, b, d = e
        return (1, a, b, d, None if w is None else 1 << (w * (a + D * b + D * D * d)))
    p, q = stat(e[1], w, D), stat(e[2], w, D)
    if t == '+':
        return (p[0] + q[0], max(p[1], q[1]), max(p[2], q[2]), max(p[3], q[3]), None if w is None else p[4] + q[4])
    return (p[0] * q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3], None if w is None else p[4] * q[4])


def chk(e):
    """Lean `Cert.chk`: returns (ok, w, D, l1)."""
    l1, dx, dy, dz, _ = stat(e)
    w = l1.bit_length() - 1 + 1 if l1 else 1  # Nat.log2 l1 + 1  (Nat.log2 0 = 0)
    D = max(dx, dy, dz) + 1
    return stat(e, w, D)[4] == 0, w, D, l1


def expand(e):
    """Exact expansion to {(a,b,d): coeff}."""
    from poly import padd, pmul
    t = e[0]
    if t == 'c':
        return {(0, 0, 0): e[1]} if e[1] else {}
    if t == 'm':
        return {(e[1], e[2], e[3]): 1}
    p, q = expand(e[1]), expand(e[2])
    return padd(p, q) if t == '+' else pmul(p, q)


def size(e):
    return 1 if e[0] in 'cm' else 1 + size(e[1]) + size(e[2])
