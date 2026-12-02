"""Generate the near-sharp cap certificate of the N = 5 problem (cap -1 <= t01 <= -99/100) and emit the Lean modules
`ThomsonN5/Cap_tc.lean` (typed certificate), `Cap_ct.lean` (contact certificates) and `CapSpec.lean`
(`Final.capspec_cap : Glue.CapSpec (-99/100)`).

    cd ~/repos/thomson-research/threepoint
    uv run -q python -W ignore ~/repos/thomson-n5-lean/certs/gen_cap.py solve --back 1e-12 --tag cap     # SDPA-GMP, ~1 h
    uv run -q python -W ignore ~/repos/thomson-n5-lean/certs/gen_cap.py emit  --tag cap                  # exact, minutes

Pipeline:
 1. `solve` (capsdp.py): e0 = double(E*) - back (a dyadic rational); maximise the common eigenvalue margin lam of all
    PSD blocks with SDPA-GMP; the result file `capwork/sdpa_<tag>.res` holds the solution with ~90 digits.
 2. `emit`: read the solution (multiprecision), round e, cal, cbe, H_*, psi_* to integers over Lam = 2^LB (H_A(-1) =
    1/2 kept exact); F blocks and the SOS blocks with a multiplier are defined by rounded LDL factors; the exact
    integer residual of each identity goes into the multiplier-1 block, stored as rounded LDL factors of (M - delta I)
    plus an exact diagonally dominant remainder (roundlib.py; same scheme as the slabs, at higher precision).
 3. contact certificates (contact.py) for the rounded H_A (boundary node y = 1), H_B (node t = 0) and H_C
    (node t = -1/2); choice of delta, eta, tau and exact (Fraction) check of every side condition of
    `Glue.capSpec_of_contactsR`.
 4. exact re-check of the emitted text with the Python mirrors, negative controls, emission.
"""
import sys, os, time, argparse, pickle, re
from fractions import Fraction
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_mirror import TCert, pmul, psub, sqf, gT, parse_module
from roundlib import free_block, exact_block, absorb, to_tblk, lean_tcert
import contact as ct

mp.mp.prec = 800
ESTAR = mp.mpf(1) / 2 + 3 * mp.sqrt(2) + mp.sqrt(3)          # E(triangular bipyramid)
EP_UB = Fraction(64746914946881624399325125141349666026519, 10 ** 40)   # `EPEnc`: E(P) <= EP_UB
HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, 'capwork')
LEAN = os.path.join(HERE, '..', 'formal', 'lean', 'ThomsonN5')
TAU = Fraction(1, 16250)
A0 = Fraction(-99, 100)

def scaled(A, scale): return [[x * scale for x in row] for row in A]

def round_cap(sol, P, e_int, lam, LB, sbits, m=(2, 2, 2), log=print):
    """Exact integer TCert data from the multiprecision solution `sol` (layout of capsdp.CapSDP.unpack)."""
    Lam = 1 << LB; n = P.nring
    ri = lambda x: int(mp.nint(x * Lam))
    HA = [ri(v) for v in sol['HA']]
    HA[0] = Lam // 2 + HA[1] - HA[2] + HA[3]; assert all(v == 0 for v in HA[4:])     # H_A(-1) = 1/2 exactly
    assert abs(HA[0] - sol['HA'][0] * Lam) < 8, 'H_A(-1) = 1/2 is not satisfied by the solution'
    c = dict(dd=P.dd, Lam=Lam, an=P.an, ad=P.ad, bn=P.bn, bd=P.bd, e=e_int, cal=ri(sol['cal']), cbe=ri(sol['cbe']),
             HA=HA, HB=[ri(v) for v in sol['HB']], HC=[ri(v) for v in sol['HC']],
             psiBa=[ri(v) for v in sol['psiBa']], psiCb=[ri(v) for v in sol['psiCb']],
             mA=m[0], mB=m[1], mG=m[2], SA=[], SB=[], SG=[])
    c['FP'] = [free_block(scaled(F, Lam), sbits) for F in sol['FP']]
    c['FR'] = [free_block(scaled(F, Lam), sbits) for F in sol['FR']]
    mk = lambda cc: TCert(**{**cc, 'FP': [b.blk() for b in cc['FP']], 'FR': [b.blk() for b in cc['FR']],
                             **{k: [to_tblk(g, z, pb) for g, z, pb in cc[k]] for k in ('SA', 'SB', 'SG')}})
    lhs = mk(c).lhs(n); stats = {}
    for xi, X in enumerate('ABG'):
        scale = m[xi] * Lam; bn, bd = P.band[X]; R = lhs[xi]; blocks = [None]
        for (g, z, G) in sol['S' + X][1:]:
            pb = free_block(scaled(G, scale), sbits, even=True); blocks.append((g, z, pb))
            R = psub(R, pmul(gT(P.an, P.ad, bn, bd, g), sqf(pb.blk(), z)))
        assert all(sum(k) <= 2 * P.dd for k in R), 'residual degree too large'
        g0, z0, G0 = sol['S' + X][0]; r = len(z0)
        M0 = [[int(mp.nint(G0[min(i, j)][max(i, j)] * scale)) for j in range(r)] for i in range(r)]
        M, worst = absorb(R, z0, M0)
        pb, ok = exact_block(M, sbits, int(mp.floor(lam * scale / 2)))
        stats[X] = dict(absorbed=float(mp.mpf(worst) / scale), ok=ok)
        log('  identity %s: absorbed correction (max entry, relative to the scale) %.2e [margin lam = %.2e]; remainder '
            'diagonally dominant: %s' % (X, stats[X]['absorbed'], float(lam), ok))
        if not ok: return None, stats
        blocks[0] = (g0, z0, pb); c['S' + X] = blocks
    cert = mk(c)
    assert cert.check(n, verbose=False), 'exact check failed'
    return c, stats

# ---------------------------------------------------------------- side conditions of `capSpec_of_contactsR`
def side_conditions(c, cA, cB, cC, delta, eta, tau=TAU, a0=A0):
    """Every rational hypothesis of `Glue.capSpec_of_contactsR`, evaluated exactly.  Returns dict name -> bool."""
    F = Fraction; Lam = c['Lam']; ef = F(c['e'], Lam)
    g = lambda k: F(k['g0n'], k['g0d'])
    out = {}
    out['hτ'] = tau <= F(1, 16250)
    out['hE'] = EP_UB <= ef + delta
    out['hη'] = 0 <= eta
    ya = F(cA['ya1'], cA['ya2'])
    out['hya'] = 0 <= ya
    out['ha0'] = ya ** 2 <= (1 - a0) / 2
    out['ha1'] = a0 < 1
    out['hδA'] = 8 * cA['Dq'] * delta <= g(cA) * tau
    for nm, k, node in (('B', cB, F(0)), ('C', cC, F(-1, 2))):
        yn = F(k['p'], k['q'])
        out['hδ' + nm] = 2 * k['s'] * k['Dq'] * delta <= g(k) * (k['q'] * eta) ** 2
        out['hτ' + nm] = abs(1 - 2 * yn ** 2 - node) + 2 * eta * (2 * yn + eta) <= tau
    out['attach'] = (cA['Q'] == c['HA'] and cB['Q'] == c['HB'] and cC['Q'] == c['HC'] and cA['Dq'] == cB['Dq'] == cC['Dq'] == Lam)
    out['band'] = (F(c['an'], c['ad']) == -1 and F(c['bn'], c['bd']) == a0)
    return out

def choose_params(c, cA, cB, cC, log=print):
    """delta: E(P) upper bound minus e, rounded up to 3 significant digits; eta: the largest 4-digit value allowed by
    the two tube conditions.  Returns (delta, eta, report) with the slack of each coercivity condition."""
    F = Fraction; Lam = c['Lam']; ef = F(c['e'], Lam)
    d0 = EP_UB - ef; assert d0 > 0
    k = 0
    while d0 * 10 ** k < 100: k += 1
    delta = F(int(d0 * 10 ** k) + 1, 10 ** k)
    emax = None
    for kk, node in ((cB, F(0)), (cC, F(-1, 2))):
        yn = F(kk['p'], kk['q']); room = TAU - abs(1 - 2 * yn ** 2 - node); assert room > 0
        # 2 eta (2 yn + eta) <= room   <=>   eta <= sqrt(yn^2 + room/2) - yn
        e_ = mp.sqrt(mp.mpf(yn.numerator) ** 2 / mp.mpf(yn.denominator) ** 2 + mp.mpf(room.numerator) / room.denominator / 2) - mp.mpf(yn.numerator) / yn.denominator
        emax = e_ if emax is None else min(emax, e_)
    j = 0
    while emax * 10 ** j < 1000: j += 1
    eta = F(int(mp.floor(emax * 10 ** j)), 10 ** j)
    rep = {}
    rep['A'] = float(F(cA['g0n'], cA['g0d']) * TAU / (8 * cA['Dq'] * delta))
    for nm, kk in (('B', cB), ('C', cC)):
        rep[nm] = float(F(kk['g0n'], kk['g0d']) * (kk['q'] * eta) ** 2 / (2 * kk['s'] * kk['Dq'] * delta))
    log('  delta = %s = %.6e (E(P)_ub - e = %.6e), eta = %s, tau = %s; coercivity margins (rhs/lhs, must be >= 1): '
        'A %.3g, B %.3g, C %.3g' % (delta, float(delta), float(d0), eta, TAU, rep['A'], rep['B'], rep['C']))
    return delta, eta, rep

# ---------------------------------------------------------------- Lean emission
def frac(q): return '(%d / %d : ℝ)' % (q.numerator, q.denominator)

def lean_tc_module(c, doc):
    s = 'import ThomsonN5.CertT\n\n/-! %s -/\n\nopen Real\n\n' % doc
    s += 'namespace ThomsonN5\nopen Kron Kron.Ex\nnamespace Cert\nopen ThreePoint\nopen scoped RealInnerProductSpace\n\n' + lean_tcert('tc_cap', c) + '\n'
    s += 'end Cert\nend ThomsonN5\n'
    return s

def lean_ct_module(cA, cB, cC, doc):
    s = 'import ThomsonN5.Cap_tc\nimport ThomsonN5.Coerce\n\n/-! %s -/\n\nnamespace ThomsonN5\nnamespace Final\n\n' % doc
    s += ct.lean_contactA('capA', cA, 'tc_cap') + '\n'
    s += ct.lean_contact1R('capB', cB, 'tc_cap', 'HB', 'Relaxed contact data of the pole--ring minorant (node `t = 0`, `y = √(1/2)`).') + '\n'
    s += ct.lean_contact1R('capC', cC, 'tc_cap', 'HC', 'Relaxed contact data of the ring--ring minorant (node `t = -1/2`, `y = √3/2`).') + '\n'
    for nm in 'ABC': s += 'theorem cap%s_check : cap%s.check = true := by decide +kernel\n\n' % (nm, nm)
    s += 'end Final\nend ThomsonN5\n'
    return s

def lean_spec_module(delta, eta, doc):
    return ('import ThomsonN5.Bridge\nimport ThomsonN5.Cap_ct\n\n/-! %s -/\n\nopen Real\n\nnamespace ThomsonN5\nnamespace Final\n\n'
            '/-- The near-sharp cap `⟪y 0, y 1⟫ ≤ -99/100` (certificate `tc_cap`, contact data `capA capB capC`). -/\n'
            'theorem capspec_cap : Glue.CapSpec (-99 / 100 : ℝ) := by\n'
            '  have hbd : Cert.tc_cap.ahi = (-99 / 100 : ℝ) := by norm_num [Cert.TCert.ahi, Cert.tc_cap]\n'
            '  rw [← hbd]\n'
            '  refine Glue.capSpec_of_contactsR Cert.tc_cap Cert.tc_cap_meta Cert.tc_cap_A Cert.tc_cap_B Cert.tc_cap_G\n'
            '    (by norm_num [Cert.TCert.alo, Cert.tc_cap]) capA capB capC capA_check capB_check capC_check\n'
            '    rfl rfl rfl rfl rfl rfl (δ := %s) (η := %s)\n'
            '    (τ := %s) ?hτ ?hE ?hη ?hya ?ha0 ?ha1 ?hδA ?hδB ?hτB ?hδC ?hτC\n'
            '  · norm_num\n'
            '  · norm_num [Cert.TCert.ef, Cert.tc_cap]\n'
            '  · norm_num\n'
            '  · norm_num [capA]\n'
            '  · rw [hbd]; norm_num [capA]\n'
            '  · rw [hbd]; norm_num\n'
            '  · norm_num [capA, Cert.tc_cap]\n'
            '  · norm_num [capB, Cert.tc_cap]\n'
            '  · norm_num [capB]\n'
            '  · norm_num [capC, Cert.tc_cap]\n'
            '  · norm_num [capC]\n\n'
            'end Final\nend ThomsonN5\n') % (doc, frac(delta), frac(eta), frac(TAU))

def parse_all(tc_text, ct_text):
    """Re-parse the emitted modules: (TCert mirror object, cA, cB, cC)."""
    tc, _ = parse_module(tc_text, 'tc_cap')
    _, cA = ct.parse_contact(ct_text, 'capA', tc.HA, tc.Lam)
    _, cB = ct.parse_contact(ct_text, 'capB', tc.HB, tc.Lam)
    _, cC = ct.parse_contact(ct_text, 'capC', tc.HC, tc.Lam)
    return tc, cA, cB, cC

def check_emitted(tc_text, ct_text, spec_text, verbose=True):
    """Exact check of the emitted text: typed certificate, contacts, side conditions (delta, eta read from the text)."""
    tc, cA, cB, cC = parse_all(tc_text, ct_text)
    ok_tc = tc.check(3, verbose)
    oks = dict(A=ct.contactA_check(cA), B=ct.contact1R_check(cB), C=ct.contact1R_check(cC))
    m = re.search(r'\(δ := \((\d+) / (\d+) : ℝ\)\) \(η := \((\d+) / (\d+) : ℝ\)\)', spec_text)
    delta = Fraction(int(m.group(1)), int(m.group(2))); eta = Fraction(int(m.group(3)), int(m.group(4)))
    cdict = dict(Lam=tc.Lam, e=tc.e, an=tc.an, ad=tc.ad, bn=tc.bn, bd=tc.bd, HA=tc.HA, HB=tc.HB, HC=tc.HC)
    sc = side_conditions(cdict, cA, cB, cC, delta, eta)
    if verbose:
        print('  contacts:', oks); print('  side conditions:', sc)
    return ok_tc and all(oks.values()) and all(sc.values()), (tc, cA, cB, cC, delta, eta)

# ---------------------------------------------------------------- driver
def cmd_solve(a):
    from capsdp import CapSDP
    e0 = float(ESTAR) - a.back
    os.makedirs(WORK, exist_ok=True); res = os.path.join(WORK, 'sdpa_%s.res' % a.tag)
    t0 = time.time(); S = CapSDP(e0, gamma0=a.gamma0)
    print('SDP: %d rows, %d columns (%d free), nnz %d; E* - e0 = %.6e' % (S.A.shape[0], S.nv, S.nf, S.A.nnz, float(ESTAR - mp.mpf(e0))), flush=True)
    x, sinfo, t = S.solve(res, prec=a.prec, eps=a.eps, maxit=a.maxit, gammaStar=a.gamma, digits=a.digits)
    print('sdpa: %s, %d iterations, %.0fs' % (sinfo.get('phasevalue'), sinfo.get('iteration'), t), flush=True)
    pickle.dump(dict(x=x, sinfo=sinfo, e0=e0, gamma0=a.gamma0, args=vars(a)), open(os.path.join(WORK, 'sdpa_%s.pkl' % a.tag), 'wb'))
    print('double-precision view of the solution: lam = %.6e (the result file is read by `emit`, after this process has closed it)' % x[S.fi['lam']])

def cmd_emit(a):
    from capsdp import CapSDP, mineigs
    t0 = time.time(); meta = pickle.load(open(os.path.join(WORK, 'sdpa_%s.pkl' % a.tag), 'rb'))
    S = CapSDP(meta['e0'], gamma0=meta['gamma0']); P = S.P
    xm = S.read_result(os.path.join(WORK, 'sdpa_%s.res' % a.tag), meta['x'])
    lam = xm[S.fi['lam']]; resid = S.residual(xm)
    print('solution: sdpa %s (%d iterations); lam = %s; max |Ax - b| = %s; E* - e0 = %.6e' % (
        meta['sinfo'].get('phasevalue'), meta['sinfo'].get('iteration'), mp.nstr(lam, 10), mp.nstr(resid, 5), float(ESTAR - mp.mpf(meta['e0']))), flush=True)
    assert lam > 0 and resid < lam * mp.mpf(a.resid_tol), 'the solution is not accurate enough relative to its margin'
    sol = S.unpack(xm)
    if a.eigs:
        me = mineigs(sol); print('  smallest block eigenvalue / lam: min %.4f (should be >= ~1 up to the weight of the band block)' % float(min(me.values()) / lam))
    Lam = 1 << a.LB
    e_int = int(mp.mpf(meta['e0']) * Lam); assert mp.mpf(e_int) / Lam == mp.mpf(meta['e0']), 'e0 is not an integer over Lam'
    c, stats = round_cap(sol, P, e_int, lam, a.LB, a.sbits)
    if c is None: print('FAILED: rounding/repair did not produce a PSD multiplier-1 block'); sys.exit(1)
    print('typed certificate: exact identities and PSD checks pass in Python (%.0fs)' % (time.time() - t0), flush=True)
    cA = ct.make_contactA(c['HA'], Lam, 199499, 200000)
    cB, iB = ct.make_contact1R(c['HB'], Lam, mp.sqrt(mp.mpf(1) / 2), qbits=a.qbits, sbits=a.cbits, tag='B')
    cC, iC = ct.make_contact1R(c['HC'], Lam, mp.sqrt(mp.mpf(3)) / 2, qbits=a.qbits, sbits=a.cbits, tag='C')
    delta, eta, rep = choose_params(c, cA, cB, cC)
    sc = side_conditions(c, cA, cB, cC, delta, eta)
    print('  side conditions:', sc, flush=True)
    if not all(sc.values()):
        print('FAILED: side conditions of capSpec_of_contactsR do not hold')
        if not a.force: sys.exit(1)
    gap = float(mp.mpf(e_int) / Lam - ESTAR)
    doc_tc = ('Typed three-point certificate for the cap -1 <= t01 <= -99/100 of the N = 5 problem (near-sharp).\n'
              'Machine-generated by `certs/gen_cap.py` (SDPA-GMP solve, exact rounding and repair); the data are checked here\n'
              'by `decide +kernel`.  e = %d / 2^%d = E* %+.6e, where E* = 1/2 + 3 sqrt 2 + sqrt 3.' % (e_int, a.LB, gap))
    doc_ct = ('Contact certificates of the three class minorants of the cap certificate `tc_cap` (pole--pole: simple contact\n'
              'at the boundary node y = 1; pole--ring and ring--ring: relaxed double contact near y = sqrt(1/2), sqrt(3)/2).\n'
              'Machine-generated by `certs/gen_cap.py`; checked by `decide +kernel`.')
    doc_sp = ('The cap specification `Glue.CapSpec (-99/100)` from the cap certificate and its contact data.\n'
              'Generated by `certs/gen_cap.py` (the numbers delta, eta are chosen there and re-checked exactly).')
    tc_text = lean_tc_module(c, doc_tc); ct_text = lean_ct_module(cA, cB, cC, doc_ct); sp_text = lean_spec_module(delta, eta, doc_sp)
    ok, parsed = check_emitted(tc_text, ct_text, sp_text)
    assert ok or a.force, 'emitted text failed the exact re-check'
    # negative controls on the emitted text
    bad = re.sub(r'\n  e := (\d+)\n', lambda m_: '\n  e := %d\n' % (int(m_.group(1)) + 1), tc_text); assert bad != tc_text
    okb, _ = check_emitted(bad, ct_text, sp_text, verbose=False); print('negative control (e + 1): accepted =', okb); assert not okb
    tcb, _ = parse_module(bad, 'tc_cap'); print('   idA/idB/idG residual terms with e + 1:', [len(r) for r in tcb.identities(3)])
    bad = sp_text.replace('(δ := %s)' % frac(delta), '(δ := %s)' % frac(delta * 100)); assert bad != sp_text
    okb, _ = check_emitted(tc_text, ct_text, bad, verbose=False); print('negative control (delta x 100): accepted =', okb); assert not okb
    if a.force and not ok: print('WARNING: --force: writing modules although the side conditions FAIL (format tests only)')
    for nm, text in (('Cap_tc', tc_text), ('Cap_ct', ct_text), ('CapSpec', sp_text)):
        fn = os.path.join(a.out, nm + '.lean'); open(fn, 'w').write(text); print('wrote %s (%d bytes)' % (os.path.normpath(fn), len(text.encode())))
    widths = {k: [(pb.r, pb.Bd, pb.Bl, pb.BD) for (_, _, pb) in c[k]] for k in ('SA', 'SB', 'SG')}
    print('e - E* = %.6e; Lam = 2^%d; sbits %d; blocks FP/FR %d/%d, SOS A/B/G %d/%d/%d' % (gap, a.LB, a.sbits, len(c['FP']), len(c['FR']), len(c['SA']), len(c['SB']), len(c['SG'])))
    print('field widths (r, Bd, Bl, BD):', widths)
    pickle.dump(dict(c={k: v for k, v in c.items() if k not in ('FP', 'FR', 'SA', 'SB', 'SG')}, delta=delta, eta=eta, rep=rep, stats=stats,
                     iB={k: str(v) for k, v in iB.items()}, iC={k: str(v) for k, v in iC.items()}), open(os.path.join(WORK, 'emit_%s.pkl' % a.tag), 'wb'))
    print('done in %.0fs' % (time.time() - t0))

def cmd_check(a):
    rd = lambda nm: open(os.path.join(a.out, nm + '.lean')).read()
    ok, _ = check_emitted(rd('Cap_tc'), rd('Cap_ct'), rd('CapSpec'))
    print('emitted cap modules: exact check', ok); sys.exit(0 if ok else 1)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('solve'); p.add_argument('--back', type=float, default=1e-12); p.add_argument('--tag', default='cap')
    p.add_argument('--prec', type=int, default=320); p.add_argument('--eps', type=float, default=1e-40); p.add_argument('--maxit', type=int, default=400)
    p.add_argument('--gamma', type=float, default=0.8); p.add_argument('--gamma0', type=float, default=1.0 / 256); p.add_argument('--digits', type=int, default=90)
    p = sub.add_parser('emit'); p.add_argument('--tag', default='cap'); p.add_argument('--LB', type=int, default=200); p.add_argument('--sbits', type=int, default=64)
    p.add_argument('--qbits', type=int, default=60); p.add_argument('--cbits', type=int, default=200); p.add_argument('--out', default=LEAN)
    p.add_argument('--eigs', action='store_true'); p.add_argument('--resid-tol', type=float, default=1e-6)
    p.add_argument('--force', action='store_true', help='write the modules even if the side conditions fail (format tests only)')
    p = sub.add_parser('check'); p.add_argument('--out', default=LEAN)
    a = ap.parse_args()
    dict(solve=cmd_solve, emit=cmd_emit, check=cmd_check)[a.cmd](a)
