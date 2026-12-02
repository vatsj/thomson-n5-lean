"""Exact sparse integer polynomials in (u, v, t), as dicts {(a, b, d): coeff}; and the pieces of the
Cert3 identity (N = 7 Solution.lean `Cert3.idE`) as polynomials.  Pure Python integers / Fractions."""
from itertools import permutations
from math import comb


def padd(p, q, c=1):
    r = dict(p)
    for m, a in q.items():
        v = r.get(m, 0) + c * a
        if v:
            r[m] = v
        else:
            r.pop(m, None)
    return r


def pmul(p, q):
    r = {}
    for (a, b, d), x in p.items():
        for (a2, b2, d2), y in q.items():
            m = (a + a2, b + b2, d + d2)
            r[m] = r.get(m, 0) + x * y
    return {m: v for m, v in r.items() if v}


def pscale(c, p):
    return {m: c * v for m, v in p.items()} if c else {}


def psum(ps):
    r = {}
    for p in ps:
        for m, a in p.items():
            r[m] = r.get(m, 0) + a
    return {m: v for m, v in r.items() if v}


ONE = {(0, 0, 0): 1}
U, V, T = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}


def mono(a, b, d):
    return {(a, b, d): 1}


def sbst(p, codes):
    """p(x_i, x_j, x_k) with codes 0, 1, 2 -> u, v, t and anything else -> 1 (Lean `Cert.sbst`)."""
    r = {}
    for e, c in p.items():
        m = [0, 0, 0]
        for code, ex in zip(codes, e):
            if code < 3:
                m[code] += ex
        m = tuple(m)
        r[m] = r.get(m, 0) + c
    return {m: v for m, v in r.items() if v}


def six(p, i, j, k):
    """Lean `sixE i j k`: the sum over the six orderings of the argument codes."""
    return psum([sbst(p, s) for s in [(i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)]])


def Q3(K):
    """Q_0 .. Q_{K-1}."""
    w = pmul(padd(ONE, pmul(U, U), -1), padd(ONE, pmul(V, V), -1))
    x = padd(T, pmul(U, V), -1)
    Q = [ONE, x]
    while len(Q) < K:
        Q.append(padd(pscale(2, pmul(x, Q[-1])), pmul(w, Q[-2]), -1))
    return Q[:K]


def ftot_term(n, g):
    """Lean `ftotTerm n`: (n-1)(n-2) six g(u,v,t) + (n-1)(six g(u,u,1) + six g(v,v,1) + six g(t,t,1)) + six g(1,1,1)."""
    return psum([pscale((n - 1) * (n - 2), six(g, 0, 1, 2)),
                 pscale(n - 1, psum([six(g, 0, 0, 3), six(g, 1, 1, 3), six(g, 2, 2, 3)])),
                 six(g, 3, 3, 3)])


def code_poly(code, an, ad):
    """Lean `codeE an ad`."""
    sq = lambda x: pmul(x, x)
    tab = {0: padd(ONE, sq(U), -1), 1: padd(ONE, sq(V), -1), 2: padd(ONE, sq(T), -1),
           3: padd(padd(ONE, pscale(2, pmul(U, pmul(V, T)))), psum([sq(U), sq(V), sq(T)]), -1),
           4: padd(ONE, U, -1), 5: padd(ONE, U), 6: padd(ONE, V, -1), 7: padd(ONE, V),
           8: padd(ONE, T, -1), 9: padd(ONE, T),
           10: padd(pscale(ad, U), pscale(an, ONE), -1), 11: padd(pscale(ad, V), pscale(an, ONE), -1),
           12: padd(pscale(ad, T), pscale(an, ONE), -1)}
    return tab.get(code, ONE)


def g_poly(codes, an, ad):
    p = ONE
    for c in reversed(codes):
        p = pmul(code_poly(c, an, ad), p)
    return p


PERM3 = {0: (0, 1, 2), 1: (0, 2, 1), 2: (1, 0, 2), 3: (1, 2, 0), 4: (2, 0, 1), 5: (2, 1, 0)}


def monos(deg):
    """Monomials (a, b, d) of total degree <= deg, graded."""
    out = []
    for s in range(deg + 1):
        for a in range(s + 1):
            for b in range(s - a + 1):
                out.append((a, b, s - a - b))
    return out


def gram_poly(M, zs):
    """z^T M z for an integer matrix M (list of lists) and monomial basis zs."""
    r = {}
    n = len(zs)
    for a in range(n):
        za = zs[a]
        Ma = M[a]
        for c in range(n):
            x = Ma[c]
            if x:
                zc = zs[c]
                m = (za[0] + zc[0], za[1] + zc[1], za[2] + zc[2])
                r[m] = r.get(m, 0) + x
    return {m: v for m, v in r.items() if v}


# one-variable polynomials: lists, low degree first
def p1add(p, q, c=1):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + c * (q[i] if i < len(q) else 0) for i in range(n)]


def p1mul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def compQ(Q):
    """Q(1 - 2 y^2) (Lean `CutOneD.compQ`)."""
    r = []
    for c in reversed(Q):
        r = p1add([c], p1mul([1, 0, -2], r))
    return r
