"""Generate an exact typed three-point certificate (`TCert`, n = 5: two poles, three ring points) for one slab cell
lo <= t01 <= hi, together with the 1-D minorant certificates H_A, H_B, H_C <= phi, and emit a Lean data module.

    cd ~/repos/thomson-research/threepoint
    uv run -q python -W ignore ~/repos/thomson-n5-lean/certs/gen_slab.py -97 100 -19 20 s97_95 [--back 1e-3]

Pipeline (see the module docstrings of sdp3.py, roundlib.py, oned.py):
 1. float SDP (clarabel): phase 1 maximises e (reported only); phase 2 fixes e = E* + back and maximises the common
    eigenvalue margin tau of all PSD blocks;
 2. round e, cal, cbe, H_*, psi_* to integers over Lam = 2^LB; F blocks and the SOS blocks with a multiplier are
    *defined* by rounded LDL factors (pivots d >= 0, columns l; pivots of SOS blocks even), so they are PSD for free;
 3. for each identity the exact integer residual  m_X n_X Lam lam_X - sum_{r >= 1} g_r z^T B_r z  is written as
    z^T M z with z the 56 monomials of degree <= 5 and M an integer symmetric matrix close to the float Gram matrix of
    the multiplier-1 block (corrections spread over the off-diagonal pairs; all residual coefficients are even because
    m_X and the pivots are even); M = rounded LDL factors of (M - delta I) + exact remainder, which must be
    diagonally dominant;
 4. exact check with the Python mirror of the Lean checker (lean_mirror.py), 1-D certificates on the rounded H
    (oned.py), emission, and a re-parse + re-check of the emitted text.
"""
import sys, os, time, argparse, pickle
import numpy as np, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sdp3 import Problem
from lean_mirror import TCert, pmul, psub, sqf, gT, check_text
from roundlib import free_block, exact_block, absorb, to_tblk, lean_module, PBlk
from oned import make_cert1

mp.mp.prec = 400
ESTAR = mp.mpf(1) / 2 + 3 * mp.sqrt(2) + mp.sqrt(3)          # E(triangular bipyramid)

def mpmat(A, scale): return [[mp.mpf(float(x)) * scale for x in row] for row in A]

def round_tcert(sol, P, e_int, LB=100, sbits=32, m=(2, 2, 2), log=print):
    Lam = 1 << LB; n = P.nring
    ri = lambda x: 0 if abs(x) < 1e-15 else int(mp.nint(mp.mpf(float(x)) * Lam))   # coefficients fixed to 0 in the SDP stay 0
    c = dict(dd=P.dd, Lam=Lam, an=P.an, ad=P.ad, bn=P.bn, bd=P.bd, e=e_int, cal=ri(sol['cal']), cbe=ri(sol['cbe']),
             HA=[ri(v) for v in sol['HA']], HB=[ri(v) for v in sol['HB']], HC=[ri(v) for v in sol['HC']],
             psiBa=[ri(v) for v in sol['psiBa']], psiCb=[ri(v) for v in sol['psiCb']],
             mA=m[0], mB=m[1], mG=m[2], SA=[], SB=[], SG=[])
    c['FP'] = [free_block(mpmat(F, Lam), sbits) for F in sol['FP']]
    c['FR'] = [free_block(mpmat(F, Lam), sbits) for F in sol['FR']]
    mk = lambda cc: TCert(**{**cc, 'FP': [b.blk() for b in cc['FP']], 'FR': [b.blk() for b in cc['FR']],
                             **{k: [to_tblk(g, z, pb) for g, z, pb in cc[k]] for k in ('SA', 'SB', 'SG')}})
    lhs = mk(c).lhs(n)
    stats = {}
    for xi, X in enumerate('ABG'):
        # the float identity is  n_X lam_X = sum_r g_r z^T G_r z,  the integer one  m_X (n_X Lam lam_X) = sum_r g_r z^T B_r z
        scale = m[xi] * Lam; bn, bd = P.band[X]; R = lhs[xi]; blocks = [None]
        for (g, z, G) in sol['S' + X][1:]:
            pb = free_block(mpmat(G, scale), sbits, even=True); blocks.append((g, z, pb))
            R = psub(R, pmul(gT(P.an, P.ad, bn, bd, g), sqf(pb.blk(), z)))
        assert all(sum(k) <= 2 * P.dd for k in R), 'residual degree too large'
        g0, z0, G0 = sol['S' + X][0]; r = len(z0)
        M0 = [[int(mp.nint(mp.mpf(float(G0[min(i, j)][max(i, j)])) * scale)) for j in range(r)] for i in range(r)]
        M, worst = absorb(R, z0, M0)
        lam_min = float(np.linalg.eigvalsh(np.array(M, dtype=float) / scale)[0])
        ok = False; pb = None
        if lam_min > 0:
            pb, ok = exact_block(M, sbits, int(lam_min * scale / 2))
        stats[X] = dict(absorbed=worst / scale, lam_min=lam_min, ok=ok)
        log('  identity %s: absorbed correction (max entry, relative) %.2e; lambda_min of the multiplier-1 block after '
            'repair %.3e; remainder diagonally dominant: %s' % (X, worst / scale, lam_min, ok))
        if not ok: return None, stats
        blocks[0] = (g0, z0, pb); c['S' + X] = blocks
    cert = mk(c)
    assert cert.check(n, verbose=False), 'exact check failed'
    return c, stats

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('an', type=int); ap.add_argument('ad', type=int); ap.add_argument('bn', type=int); ap.add_argument('bd', type=int)
    ap.add_argument('name'); ap.add_argument('--back', type=float, default=1e-3, help='certified e = E* + back')
    ap.add_argument('--LB', type=int, default=100); ap.add_argument('--sbits', type=int, default=32)
    ap.add_argument('--out', default=None)
    ap.add_argument('--skip-phase1', action='store_true'); ap.add_argument('--save-sol', default=None, help='pickle the float solution here')
    a = ap.parse_args()
    out = a.out or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'formal', 'lean', 'ThomsonN5', 'Slab_%s.lean' % a.name)
    t0 = time.time(); Es = float(ESTAR)
    P = Problem(a.an, a.ad, a.bn, a.bd)
    print('cell [%d/%d, %d/%d]: SDP with %d variables, %d equalities' % (a.an, a.ad, a.bn, a.bd, P.nv, P.Aeq.shape[0]), flush=True)
    if not a.skip_phase1:
        x, st = P.solve(); s1 = P.unpack(x)
        print('phase 1 (max e): %s in %.0fs, e - E* = %+.4e, equality residual %.1e' % (st, P.time, s1['e'] - Es, s1['eq_resid']), flush=True)
        if s1['e'] - Es < 1.5 * a.back: print('WARNING: the optimum is not comfortably above the requested back-off')
    Lam = 1 << a.LB
    e_int = int(mp.floor((ESTAR + mp.mpf(a.back)) * Lam)); e_real = float(mp.mpf(e_int) / Lam)
    x, st = P.solve(e_fixed=e_real); sol = P.unpack(x)
    print('phase 2 (e = E* + %g, max tau): %s in %.0fs, tau = %.3e, equality residual %.1e' % (a.back, st, P.time, sol['tau'], sol['eq_resid']), flush=True)
    c, stats = round_tcert(sol, P, e_int, LB=a.LB, sbits=a.sbits)
    if c is None: print('FAILED: rounding/repair did not produce a PSD multiplier-1 block'); sys.exit(1)
    print('typed certificate: exact identities and PSD checks pass in Python (%.0fs)' % (time.time() - t0), flush=True)
    oned = {}
    mu2, nu2 = a.ad - a.an, 2 * a.ad                        # t >= an/ad  <=>  nu2 (1 - t) <= 2 mu2
    for nm in ('HA', 'HB', 'HC'):
        Pp, cert, info = make_cert1(c[nm], Lam, mu2, nu2, s=a.sbits, tag=nm, G=sol['G1d'][nm])
        if cert is None: print('FAILED: 1-D certificate for', nm); sys.exit(1)
        oned[nm] = (Pp, cert)
    elb = int(mp.floor((mp.mpf(e_int) / Lam) * 10 ** 6)); assert mp.mpf(elb) / 10 ** 6 < mp.mpf(e_int) / Lam and mp.mpf(elb) / 10 ** 6 > ESTAR
    doc = ('Typed three-point certificate for the slab %d/%d <= t01 <= %d/%d of the N = 5 problem, with its 1-D minorant\n'
           'certificates.  Machine-generated by `certs/gen_slab.py` (float SDP, exact rounding and repair); the data are\n'
           'checked here by `decide +kernel`.  e = %d / 2^%d = E* + %.6e, where E* = 1/2 + 3 sqrt 2 + sqrt 3.'
           % (a.an, a.ad, a.bn, a.bd, e_int, a.LB, float(mp.mpf(e_int) / Lam - ESTAR)))
    text = lean_module('tc_' + a.name, a.name, c, oned, e_lb=(elb, 10 ** 6), doc=doc)
    ok, cert, _ = check_text(text, 'tc_' + a.name, P.nring)
    assert ok, 'emitted text failed the exact re-check'
    open(out, 'w').write(text)
    widths = {k: [(pb.r, pb.Bd, pb.Bl, pb.BD) for (_, _, pb) in c[k]] for k in ('SA', 'SB', 'SG')}
    print('e - E* = %.6e; Lam = 2^%d; blocks FP/FR %d/%d, SOS A/B/G %d/%d/%d' % (
        float(mp.mpf(e_int) / Lam - ESTAR), a.LB, len(c['FP']), len(c['FR']), len(c['SA']), len(c['SB']), len(c['SG'])))
    print('field widths (r, Bd, Bl, BD):', widths)
    print('wrote %s (%d bytes) in %.0fs total' % (os.path.normpath(out), len(text.encode()), time.time() - t0))
    if a.save_sol: pickle.dump(dict(args=vars(a), sol=sol, stats=stats), open(a.save_sol, 'wb'))

if __name__ == '__main__':
    main()
