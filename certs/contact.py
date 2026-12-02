"""Contact certificates for the cap (format of `ThomsonN5/Coerce.lean`): exact Python mirror of the Lean checks
`BPiece.check`, `chainOK`, `ContactA.check`, `Contact1R.check`, generators for the data, a parser and Lean emission.

With y = sqrt((1 - t)/2) and F(y) = Dq - 2 y Q(1 - 2 y^2)  (so  phi(t) - Q(t)/Dq = F(y) / (2 y Dq)):
  ContactA  (node t = -1, y = 1):        F = (1 - y) G,                    G >= g0 on [ya, 1];
  Contact1R (node y ~ p/q in (0, 1)):    s F = (q y - p)^2 G + R,          G >= g0 and R >= 0 on [0, 1].
Positivity on an interval [u1/u2, w1/w2] is certified by Bernstein pieces
      Lam * P = sum_i beta_i (u2 y - u1)^i (w1 - w2 y)^(n - i),      beta_i natural numbers,
and an interval is covered by a chain of such pieces (dyadic bisection).

Polynomials in y are lists of Python ints (index = degree).

self-test on the frozen N = 7 data (`capA`, `capB`):    uv run python contact.py n7
"""
import re, sys, os
from math import gcd, comb
from fractions import Fraction
import mpmath as mp
from lean_mirror import p1add, p1mul, p1scale, compQ

mp.mp.prec = 800

# ---------------------------------------------------------------- mirror of the Lean checks
def pneg(p): return [-x for x in p]
def allzero(p): return all(x == 0 for x in p)
def ppow(p, n):
    out = [1]
    for _ in range(n): out = p1mul(p, out)
    return out
def Fpoly(Q, Dq): return p1add([Dq], pneg(p1mul([0, 2], compQ(Q))))
def lin(p, q): return [-p, q]
def peval(p, y):
    acc = 0
    for c in reversed(p): acc = acc * y + c
    return acc

def bern_sum(u1, u2, w1, w2, beta):
    """sum_i beta_i (u2 y - u1)^i (w1 - w2 y)^(n - i), n = len(beta) - 1."""
    n = len(beta) - 1; a = [-u1, u2]; b = [w1, -w2]; out = []
    pa = [[1]]; pb = [[1]]
    for _ in range(n): pa.append(p1mul(a, pa[-1])); pb.append(p1mul(b, pb[-1]))
    for i, be in enumerate(beta): out = p1add(out, p1scale(be, p1mul(pa[i], pb[n - i])))
    return out

def piece_check(P, c):
    """Lean `BPiece.check P c`; c = dict(u1, u2, w1, w2, Lam, beta)."""
    if not (c['Lam'] > 0 and c['u2'] > 0 and c['w2'] > 0 and all(b >= 0 for b in c['beta'])): return False
    return allzero(p1add(p1scale(c['Lam'], P), pneg(bern_sum(c['u1'], c['u2'], c['w1'], c['w2'], c['beta']))))

def chain_ok(P, cs, l1, l2, r1, r2):
    """Lean `chainOK P cs l1 l2 r1 r2`."""
    if not cs: return False
    c = cs[0]
    return (piece_check(P, c) and c['u1'] * l2 <= l1 * c['u2']
            and (r1 * c['w2'] <= c['w1'] * r2 or chain_ok(P, cs[1:], c['w1'], c['w2'], r1, r2)))

def contactA_check(c):
    return (c['Dq'] > 0 and c['g0n'] > 0 and c['g0d'] > 0 and c['ya2'] > 0
            and allzero(p1add(Fpoly(c['Q'], c['Dq']), pneg(p1mul([1, -1], c['G']))))
            and chain_ok(p1add(p1scale(c['g0d'], c['G']), [-c['g0n']]), c['pieces'], c['ya1'], c['ya2'], 1, 1))

def contact1R_check(c):
    l = lin(c['p'], c['q'])
    return (c['Dq'] > 0 and c['q'] > 0 and c['s'] > 0 and c['g0n'] > 0 and c['g0d'] > 0 and c['p'] >= 0
            and allzero(p1add(p1scale(c['s'], Fpoly(c['Q'], c['Dq'])), pneg(p1add(p1mul(p1mul(l, l), c['G']), c['R']))))
            and chain_ok(p1add(p1scale(c['g0d'], c['G']), [-c['g0n']]), c['pieces'], 0, 1, 1, 1)
            and chain_ok(c['R'], c['piecesR'], 0, 1, 1, 1))

# ---------------------------------------------------------------- generation
def bern_piece(P, u1, u2, w1, w2, n=None):
    """The exact piece of P on [u1/u2, w1/w2] of degree n >= deg P (integers beta, possibly negative) and its scale.
    With X = u2 y - u1, W = w1 - w2 y, D = w1 u2 - w2 u1:   y = (w1 X + u1 W) / D,  1 = (w2 X + u2 W) / D,  hence
    D^n P = sum_k p_k (w1 X + u1 W)^k (w2 X + u2 W)^(n - k)."""
    P = list(P)
    while P and P[-1] == 0: P.pop()
    n = max(len(P) - 1, 0) if n is None else n; D = w1 * u2 - w2 * u1; assert D > 0 and n >= len(P) - 1
    A = [u1, w1]; B = [u2, w2]                       # polynomials in X with W = 1 (homogeneous of the stated degree)
    pa = [[1]]; pb = [[1]]
    for _ in range(n): pa.append(p1mul(A, pa[-1])); pb.append(p1mul(B, pb[-1]))
    beta = [0] * (n + 1)
    for k, pk in enumerate(P):
        if pk:
            t = p1mul(pa[k], pb[n - k])
            for i, v in enumerate(t): beta[i] += pk * v
    Lam = D ** n; g = Lam
    for v in beta: g = gcd(g, v)
    if g > 1: Lam //= g; beta = [v // g for v in beta]
    return dict(u1=u1, u2=u2, w1=w1, w2=w2, Lam=Lam, beta=beta)

def bern_chain(P, l, r, maxdepth=40, elev=0):
    """Chain of Bernstein pieces with natural coefficients proving P >= 0 on [l, r] (Fractions); bisection at the
    midpoint.  Returns the list of pieces or None."""
    out = []
    def rec(a, b, depth):
        c = bern_piece(P, a.numerator, a.denominator, b.numerator, b.denominator, n=max(len(P) - 1, 0) + elev)
        if all(v >= 0 for v in c['beta']): out.append(c); return True
        if depth >= maxdepth: return False
        m = (a + b) / 2
        return rec(a, m, depth + 1) and rec(m, b, depth + 1)
    ok = rec(Fraction(l), Fraction(r), 0)
    return out if ok else None

def poly_min(P, a, b, n=4001):
    """Approximate minimum of the integer polynomial P on [a, b] (mp), by sampling + local refinement."""
    a, b = mp.mpf(a), mp.mpf(b); best = None
    f = lambda y: mp.polyval([mp.mpf(c) for c in reversed(P)], y)
    ys = [a + (b - a) * k / (n - 1) for k in range(n)]; vs = [f(y) for y in ys]
    k = min(range(n), key=lambda i: vs[i]); lo, hi = ys[max(k - 1, 0)], ys[min(k + 1, n - 1)]
    for _ in range(200):                              # ternary search on the bracketing cell
        m1 = lo + (hi - lo) / 3; m2 = hi - (hi - lo) / 3
        if f(m1) < f(m2): hi = m2
        else: lo = m1
    y = (lo + hi) / 2
    return f(y), y

def mp_divmod_sq(F, yn):
    """F = (y - yn)^2 G + (r1 (y - yn) + r0) with mp coefficients: returns (G, r0, r1) (synthetic division twice)."""
    def div1(p):                                       # p = (y - yn) q + rem
        q = [mp.mpf(0)] * (len(p) - 1); acc = mp.mpf(0)
        for k in range(len(p) - 1, 0, -1):
            acc = p[k] + acc * yn; q[k - 1] = acc
        return q, p[0] + acc * yn
    p = [mp.mpf(c) for c in F]
    q1, r0 = div1(p); q2, r1 = div1(q1)
    return q2, r0, r1

def make_contactA(Q, Dq, ya1, ya2, g0frac=Fraction(9, 10), log=print):
    """ContactA data for H = Q / Dq (requires Q(-1) = Dq / 2 exactly)."""
    F = Fpoly(Q, Dq); assert peval(F, 1) == 0, 'F_A(1) != 0'
    G = []; acc = 0                                    # F = (1 - y) G:  G_k = sum_{j <= k} F_j
    for k in range(len(F) - 1): acc += F[k]; G.append(acc)
    while G and G[-1] == 0: G.pop()
    assert allzero(p1add(F, pneg(p1mul([1, -1], G))))
    gmin, yat = poly_min(G, mp.mpf(ya1) / ya2, 1)
    assert gmin > 0, 'G_A is not positive on [ya, 1]'
    g0d = 10 ** 6; g0n = int(mp.floor(gmin * g0frac.numerator / g0frac.denominator * g0d))
    pieces = bern_chain(p1add(p1scale(g0d, G), [-g0n]), Fraction(ya1, ya2), Fraction(1))
    assert pieces is not None, 'no Bernstein chain for G_A'
    c = dict(Dq=Dq, Q=list(Q), G=G, g0n=g0n, g0d=g0d, ya1=ya1, ya2=ya2, pieces=pieces)
    assert contactA_check(c)
    log('  contact A: min G / Dq on [ya, 1] = %s (at y = %s), g0 / Dq = %s, %d piece(s)' % (
        mp.nstr(gmin / Dq, 8), mp.nstr(yat, 8), mp.nstr(mp.mpf(g0n) / g0d / Dq, 8), len(pieces)))
    return c

def make_contact1R(Q, Dq, ynode, qbits=60, sbits=200, g0frac=Fraction(9, 10), log=print, tag=''):
    """Contact1R data for H = Q / Dq near the node y ~ ynode (mp).  p/q is the minimiser of F near the node rounded
    to q = 2^qbits; G = round(s F / (q y - p)^2) with s = 2^sbits; R = s F - (q y - p)^2 G (exact)."""
    F = Fpoly(Q, Dq); f = lambda y: mp.polyval([mp.mpf(c) for c in reversed(F)], y)
    dF = [k * F[k] for k in range(1, len(F))]; d2F = [k * dF[k] for k in range(1, len(dF))]
    df = lambda y: mp.polyval([mp.mpf(c) for c in reversed(dF)], y)
    d2f = lambda y: mp.polyval([mp.mpf(c) for c in reversed(d2F)], y)
    y = mp.mpf(ynode)
    for _ in range(60): y = y - df(y) / d2f(y)          # Newton on F' = 0
    q = 1 << qbits; p = int(mp.nint(y * q)); yn = mp.mpf(p) / q
    assert f(yn) > 0, 'F is not positive at its minimiser: H is not a minorant'
    s = 1 << sbits
    Gm, r0, r1 = mp_divmod_sq(F, yn)                    # F = (y - yn)^2 Gm + r1 (y - yn) + r0
    G = [int(mp.nint(g * s / q ** 2)) for g in Gm]
    l = lin(p, q); R = p1add(p1scale(s, F), pneg(p1mul(p1mul(l, l), G)))
    while R and R[-1] == 0: R.pop()
    gmin, yat = poly_min(G, 0, 1); assert gmin > 0, 'G is not positive on [0, 1]'
    g0d = 1; g0n = int(mp.floor(gmin * g0frac.numerator / g0frac.denominator))
    pieces = bern_chain(p1add(p1scale(g0d, G), [-g0n]), Fraction(0), Fraction(1))
    piecesR = bern_chain(R, Fraction(0), Fraction(1))
    assert pieces is not None, 'no Bernstein chain for G - g0'
    assert piecesR is not None, 'no Bernstein chain for R'
    c = dict(Dq=Dq, Q=list(Q), p=p, q=q, s=s, G=G, R=R, g0n=g0n, g0d=g0d, pieces=pieces, piecesR=piecesR)
    assert contact1R_check(c)
    # real-unit summary: F/Dq >= g0r (y - p/q)^2 on [0, 1] with g0r = g0 q^2 / (s Dq)
    g0r = mp.mpf(g0n) / g0d * q ** 2 / s / Dq
    info = dict(yn=yn, Fmin=f(yn) / Dq, g0r=g0r, curv=d2f(yn) / 2 / Dq, gmin_at=yat, npieces=(len(pieces), len(piecesR)))
    log('  contact %s: argmin F = %s (node %s, diff %s), F_min / Dq = %s, F\'\'/2 = %s, min G = %s at y = %s, g0 = %s; pieces %d + %d' % (
        tag, mp.nstr(yn, 20), mp.nstr(ynode, 20), mp.nstr(yn - ynode, 5), mp.nstr(info['Fmin'], 6), mp.nstr(info['curv'], 8),
        mp.nstr(gmin * q ** 2 / s / Dq, 8), mp.nstr(yat, 6), mp.nstr(g0r, 8), len(pieces), len(piecesR)))
    return c, info

# ---------------------------------------------------------------- Lean emission / parsing
def lean_list(L): return '[' + ', '.join(str(x) for x in L) + ']'

def lean_piece(c):
    return '    { u1 := %d, u2 := %d, w1 := %d, w2 := %d, Lam := %d, β := %s }' % (c['u1'], c['u2'], c['w1'], c['w2'], c['Lam'], lean_list(c['beta']))

def lean_pieces(name, L): return '  %s := [\n%s]\n' % (name, ',\n'.join(lean_piece(c) for c in L))

def lean_contactA(name, c, tc):
    return ('/-- Contact data of the pole--pole minorant (boundary node `y = 1`). -/\n'
            'def %s : Glue.Coerce.ContactA where\n  Dq := Cert.%s.Lam\n  Q := Cert.%s.HA\n  G := %s\n  g0n := %d\n  g0d := %d\n'
            '  ya1 := %d\n  ya2 := %d\n' % (name, tc, tc, lean_list(c['G']), c['g0n'], c['g0d'], c['ya1'], c['ya2'])
            + lean_pieces('pieces', c['pieces']))

def lean_contact1R(name, c, tc, H, doc):
    return ('/-- %s -/\n'
            'def %s : Glue.Coerce.Contact1R where\n  Dq := Cert.%s.Lam\n  Q := Cert.%s.%s\n  p := %d\n  q := %d\n  s := %d\n'
            '  G := %s\n  R := %s\n  g0n := %d\n  g0d := %d\n' % (doc, name, tc, tc, H, c['p'], c['q'], c['s'], lean_list(c['G']),
                                                                   lean_list(c['R']), c['g0n'], c['g0d'])
            + lean_pieces('pieces', c['pieces']) + lean_pieces('piecesR', c['piecesR']))

def _field(body, name, kind=int):
    m = re.search(r'\n  %s := (.*)' % name, body)
    v = m.group(1).strip()
    return [int(x) for x in v.strip('[]').split(',') if x.strip()] if kind is list else int(v)

def _pieces(body, name):
    m = re.search(r'\n  %s := \[\n((?:    \{.*\n?)*)' % name, body); out = []
    for mm in re.finditer(r'\{ u1 := (-?\d+), u2 := (\d+), w1 := (-?\d+), w2 := (\d+), Lam := (\d+), β := \[([^\]]*)\] \}', m.group(1)):
        out.append(dict(u1=int(mm.group(1)), u2=int(mm.group(2)), w1=int(mm.group(3)), w2=int(mm.group(4)), Lam=int(mm.group(5)),
                        beta=[int(x) for x in mm.group(6).split(',') if x.strip()]))
    return out

def parse_contact(text, name, Q, Dq):
    """Parse `def <name> : Glue.Coerce.ContactA / Contact1R where ...` (Dq and Q are references in the text: supply them)."""
    m = re.search(r'def %s : Glue\.Coerce\.(\w+) where\n((?:  .*\n|    .*\n)+)' % name, text)
    kind, body = m.group(1), '\n' + m.group(2)
    c = dict(Dq=Dq, Q=list(Q), G=_field(body, 'G', list), g0n=_field(body, 'g0n'), g0d=_field(body, 'g0d'), pieces=_pieces(body, 'pieces'))
    if kind == 'ContactA': c.update(ya1=_field(body, 'ya1'), ya2=_field(body, 'ya2'))
    else: c.update(p=_field(body, 'p'), q=_field(body, 'q'), s=_field(body, 's'), R=_field(body, 'R', list), piecesR=_pieces(body, 'piecesR'))
    return kind, c

if __name__ == '__main__':
    if sys.argv[1] == 'n7':
        from lean_mirror import parse_module
        src = os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')
        T = open(src).read(); i = T.index('def tc_cap_FP0'); j = T.index('theorem tc_cap_meta')
        tc, _ = parse_module(T[i:j], 'tc_cap')
        k = T.index('def capA : Glue.Coerce.ContactA'); text = T[k:T.index('theorem capA_check')]
        kind, cA = parse_contact(text, 'capA', tc.HA, tc.Lam); print('N = 7 capA (%s): check' % kind, contactA_check(cA), '| pieces', len(cA['pieces']))
        kind, cB = parse_contact(text, 'capB', tc.HB, tc.Lam); print('N = 7 capB (%s): check' % kind, contact1R_check(cB),
              '| deg G', len(cB['G']) - 1, 'deg R', len(cB['R']) - 1, 'pieces', len(cB['pieces']), len(cB['piecesR']), 's bits', cB['s'].bit_length() - 1)
        bad = dict(cB); bad['g0n'] = cB['g0n'] * 2; print('negative control (g0 doubled):', contact1R_check(bad))
        bad = dict(cA); bad['Q'] = [cA['Q'][0] + 1] + cA['Q'][1:]; print('negative control (H_A shifted by 1/Lam):', contactA_check(bad))
        # regenerate N = 7's contact data with this module's generator, as a test of the generator
        cA2 = make_contactA(tc.HA, tc.Lam, 199499, 200000)
        cB2, info = make_contact1R(tc.HB, tc.Lam, mp.sqrt(mp.mpf(1) / 2), tag='B (N = 7)')
