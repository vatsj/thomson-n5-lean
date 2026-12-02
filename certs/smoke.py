"""Smoke test of the emitter and of the n = 3 Lean path: a trivial typed certificate (F = 0, psi = 0, H constant
0.4 < phi, each SOS list a single 1x1 block) pushed through the real emitter.  Writes a Lean file to the given path;
check it with `lake env lean <path>` from formal/lean.   usage: uv run python smoke.py <out.lean>"""
import sys
from lean_mirror import check_text
from roundlib import PBlk, lean_module
from oned import make_cert1

Lam = 2 ** 100; an, ad, bn, bd = -97, 100, -19, 20
h0 = (2 * Lam) // 5                                  # H = 0.4
cal = h0 // 3 - 7; cbe = h0 - 11; e = 3 * h0 + 3 * cal + 6 * cbe - 5
mA = mB = mG = 2
# 3 Lam lamA = h0 - 3 cal ; 2 Lam lamB = 2 h0 - 2 cbe ; Lam lamG = 3 h0 - (e - 3 cal - 6 cbe)
vals = [mA * (h0 - 3 * cal), mB * (2 * h0 - 2 * cbe), mG * (3 * h0 - (e - 3 * cal - 6 * cbe))]
zero = lambda r: PBlk([0] * r, [[0] * r for _ in range(r)], [[0] * r for _ in range(r)])
one = lambda v: [([], [(0, 0, 0)], PBlk([1], [[1]], [[v - 1]]))]
c = dict(dd=5, Lam=Lam, an=an, ad=ad, bn=bn, bd=bd, e=e, cal=cal, cbe=cbe, HA=[h0], HB=[h0], HC=[h0], psiBa=[], psiCb=[],
         FP=[zero(6 - k) for k in range(6)], FR=[zero(6 - k) for k in range(6)], mA=mA, mB=mB, mG=mG,
         SA=one(vals[0]), SB=one(vals[1]), SG=one(vals[2]))
oned = {}
for nm in ('HA', 'HB', 'HC'):
    P, cert, info = make_cert1([h0], Lam, 197, 200, tag=nm); oned[nm] = (P, cert)
text = lean_module('tc_smoke', 'smoke', c, oned, e_lb=(3, 1), doc='Smoke test of the typed checker for n = 5 (trivial certificate).')
ok, _, _ = check_text(text, 'tc_smoke', 3)
print('python mirror:', ok); assert ok
open(sys.argv[1], 'w').write(text); print('wrote', sys.argv[1], len(text), 'bytes')
