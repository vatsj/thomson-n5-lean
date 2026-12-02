"""Generate ThomsonN5/Typed3.lean and ThomsonN5/CertT.lean from the frozen N = 7 Solution.lean
(blocks Asm_Typed7, lines 10959-11298, and Asm_CertT, lines 14043-15098), changing ring size 5 -> 3.
Every replacement asserts its expected number of occurrences, so drift fails loudly.
Run:  cd ~/repos/thomson-research/threepoint && uv run python ~/repos/thomson-n5-lean/certs/port_certT.py
"""
import os, re
src = os.path.expanduser('~/repos/thomson-n7-lean/formal/lean/ThomsonN7/Solution.lean')
L = open(src).read().split('\n')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'formal', 'lean', 'ThomsonN5')

def rep(s, old, new, count):
    n = s.count(old)
    assert n == count, (old, n, count)
    return s.replace(old, new)

# ---------------------------------------------------------------- Typed3
t = '\n'.join(L[10959 - 1:11298]).replace('ThomsonN7', 'ThomsonN5')
t = rep(t, 'Fin 7', 'Fin 5', 18)
t = rep(t, '(n := 7)', '(n := 5)', 1)
t = re.sub(r'\b(H|s|W|c|hW|hc|mrg|hpt)7\b', r'\g<1>5', t)
t = rep(t, 'typed7_bound', 'typed5_bound', 4)
t = rep(t, 'H7_eq', 'H5_eq', 1)
t = rep(t, 'Asm_Typed7', 'Asm_Typed3', 2)
t = rep(t, 'Typed7', 'Typed5', 2)
t = rep(t, '# The `n = 7` typed instance: two poles (indices `0, 1`) and five ring points (`2..6`)',
        '# The `n = 5` typed instance: two poles (indices `0, 1`) and three ring points (`2..4`)', 1)
t = rep(t, 'for the `n = 7` colouring', 'for the `n = 5` colouring', 1)
t = rep(t, 'for `n = 7`, with a lower cut** (two poles `0, 1`, five ring points\n`2..6`;',
        'for `n = 5`, with a lower cut** (two poles `0, 1`, three ring points\n`2..4`;', 1)
t = rep(t, 'for `n = 7`** (two poles `0, 1`, five ring points `2..6`)',
        'for `n = 5`** (two poles `0, 1`, three ring points `2..4`)', 1)
# pair shares: a pole-pole pair has 3 third vertices (rings); a pole-ring pair has 1 pole and 2 rings;
# a ring-ring pair has 2 poles and 1 ring.
t = rep(t, '(if isP l then 0 else PsiA / 5)', '(if isP l then 0 else PsiA / 3)', 1)
t = rep(t, '(if isP l then ψBa t else (PsiB - ψBa t) / 4)', '(if isP l then ψBa t else (PsiB - ψBa t) / 2)', 2)
t = rep(t, '(if isP l then ψCb t else (PsiC - 2 * ψCb t) / 3)', '(if isP l then ψCb t else PsiC - 2 * ψCb t)', 1)
# constants: 3 PPR, 6 PRR, 1 RRR unordered triples; sum of kernel constants is 2 sP + 3 sR.
t = rep(t, '(e + 2 * sP + 5 * sR - 5 * cal - 20 * cbe) / 10', 'e + 2 * sP + 3 * sR - 3 * cal - 6 * cbe', 1)
t = rep(t, '(HA u - 2 * gm SP u) / 5 + ψBa v', '(HA u - 2 * gm SP u) / 3 + ψBa v', 1)
t = rep(t, '((HB u - gm SP u - gm SR u) - ψBa u) / 4 + ((HB v - gm SP v - gm SR v) - ψBa v) / 4',
        '((HB u - gm SP u - gm SR u) - ψBa u) / 2 + ((HB v - gm SP v - gm SR v) - ψBa v) / 2', 1)
t = rep(t, '((HC u - 2 * gm SR u) - 2 * ψCb u) / 3 + ((HC v - 2 * gm SR v) - 2 * ψCb v) / 3\n'
           '    + ((HC t - 2 * gm SR t) - 2 * ψCb t) / 3 - cga',
        '((HC u - 2 * gm SR u) - 2 * ψCb u) + ((HC v - 2 * gm SR v) - 2 * ψCb v)\n'
        '    + ((HC t - 2 * gm SR t) - 2 * ψCb t) - cga', 1)
t = rep(t, '((e + 2 * SP 1 1 1 + 5 * SR 1 1 1 - 5 * cal - 20 * cbe) / 10)',
        '(e + 2 * SP 1 1 1 + 3 * SR 1 1 1 - 3 * cal - 6 * cbe)', 1)
t = rep(t, '((e + 2 * Sk K m FP 1 1 1 + 5 * Sk K m FR 1 1 1 - 5 * cal - 20 * cbe) / 10)',
        '(e + 2 * Sk K m FP 1 1 1 + 3 * Sk K m FR 1 1 1 - 3 * cal - 6 * cbe)', 2)
head = ('import ThomsonN5.Typed\n\n/-! The `n = 5` typed instance (two poles, three ring points). Adapted from the N = 7 package\n'
        '(Solution.lean lines 10959-11298, section `Typed7`) by `certs/port_certT.py`: ring size 5 -> 3, i.e.\n'
        'pair shares `/5, /4, /3 -> /3, /2, /1` and the triple constant\n'
        '`(e + 2 sP + 5 sR - 5 cal - 20 cbe)/10 -> e + 2 sP + 3 sR - 3 cal - 6 cbe`. -/\n\nopen Real\n\n')
open(os.path.join(OUT, 'Typed3.lean'), 'w').write(head + t + '\n')

# ---------------------------------------------------------------- CertT
s = '\n'.join(L[14043 - 1:15098]).replace('ThomsonN7', 'ThomsonN5')
s = rep(s, 'Fin 7', 'Fin 5', 1)
s = rep(s, 'H7 cf.HAf', 'H5 cf.HAf', 1)
s = rep(s, 'typed7_bound_lo', 'typed5_bound_lo', 1)
s = rep(s, 'for `n = 7` (poles `0, 1`, ring points `2..6`)', 'for `n = 5` (poles `0, 1`, ring points `2..4`)', 1)
# lamAE: 3 Λ lamA
s = rep(s, '/-- `5 Λ · lamA` as an expression. -/', '/-- `3 Λ · lamA` as an expression. -/', 1)
s = rep(s, '(smul 5 (hvE ψBa 1))) (smul 5 (hvE ψBa 2)))\n    (add (c (5 * cal))\n      (smul 10 (',
        '(smul 3 (hvE ψBa 1))) (smul 3 (hvE ψBa 2)))\n    (add (c (3 * cal))\n      (smul 6 (', 1)
# lamBE: 2 Λ lamB
s = rep(s, '/-- `4 Λ · lamB` as an expression. -/', '/-- `2 Λ · lamB` as an expression. -/', 1)
s = rep(s, '(smul 4 (hvE ψCb 2)))\n    (add (c (4 * cbe))\n      (smul 8 (',
        '(smul 2 (hvE ψCb 2)))\n    (add (c (2 * cbe))\n      (smul 4 (', 1)
# lamGE: Λ lamG  (written `1 * Λ` on the real side so the N = 7 proofs go through unchanged)
s = rep(s, '/-- `30 Λ · lamG` as an expression. -/', '/-- `Λ · lamG` as an expression. -/', 1)
s = rep(s, '''  sub (smul 10 (add (add (tgE HC ψCb SR 0) (tgE HC ψCb SR 1)) (tgE HC ψCb SR 2)))
    (add (smul 3 (add (add (add (c e) (smul 2 (sbst 3 3 3 SP))) (smul 5 (sbst 3 3 3 SR)))
        (c (-5 * cal - 20 * cbe))))
      (smul 60 (''', '''  sub (add (add (tgE HC ψCb SR 0) (tgE HC ψCb SR 1)) (tgE HC ψCb SR 2))
    (add (add (add (add (c e) (smul 2 (sbst 3 3 3 SP))) (smul 3 (sbst 3 3 3 SR)))
        (c (-3 * cal - 6 * cbe)))
      (smul 2 (''', 1)
s = rep(s, '      = 5 * Lam * lamA', '      = 3 * Lam * lamA', 1)
s = rep(s, '      = 4 * Lam * lamB', '      = 2 * Lam * lamB', 1)
s = rep(s, '      = 30 * Lam * lamG', '      = 1 * Lam * lamG', 1)
s = rep(s, '''          (((e : ℝ) / Lam + 2 * Sk K m (fun k => fmat (m k) Lam (blP k)) 1 1 1
            + 5 * Sk K m (fun k => fmat (m k) Lam (blR k)) 1 1 1 - 5 * ((cal : ℝ) / Lam)
            - 20 * ((cbe : ℝ) / Lam)) / 10) u v t''', '''          ((e : ℝ) / Lam + 2 * Sk K m (fun k => fmat (m k) Lam (blP k)) 1 1 1
            + 3 * Sk K m (fun k => fmat (m k) Lam (blR k)) 1 1 1 - 3 * ((cal : ℝ) / Lam)
            - 6 * ((cbe : ℝ) / Lam)) u v t''', 1)
s = rep(s, '(L := cf.mA * 5 * cf.Lam)', '(L := cf.mA * 3 * cf.Lam)', 1)
s = rep(s, '(L := cf.mB * 4 * cf.Lam)', '(L := cf.mB * 2 * cf.Lam)', 1)
s = rep(s, '(L := cf.mG * 30 * cf.Lam)', '(L := cf.mG * 1 * cf.Lam)', 1)
s = rep(s, '''      ((cf.ef + 2 * Sk cf.K cf.m cf.FPm 1 1 1 + 5 * Sk cf.K cf.m cf.FRm 1 1 1 - 5 * cf.calf
        - 20 * cf.cbef) / 10) u v t''', '''      (cf.ef + 2 * Sk cf.K cf.m cf.FPm 1 1 1 + 3 * Sk cf.K cf.m cf.FRm 1 1 1 - 3 * cf.calf
        - 6 * cf.cbef) u v t''', 1)
s = rep(s, '''    (((cf.e : ℝ) / cf.Lam + 2 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkP k)) 1 1 1
      + 5 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k)) 1 1 1
      - 5 * ((cf.cal : ℝ) / cf.Lam) - 20 * ((cf.cbe : ℝ) / cf.Lam)) / 10) u v t''',
        '''    ((cf.e : ℝ) / cf.Lam + 2 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkP k)) 1 1 1
      + 3 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k)) 1 1 1
      - 3 * ((cf.cal : ℝ) / cf.Lam) - 6 * ((cf.cbe : ℝ) / cf.Lam)) u v t''', 1)
head = ('import ThomsonN5.CertF\nimport ThomsonN5.Typed3\n\n/-! Typed certificate checker `TCert` for `n = 5` (ring size 3). Adapted from the N = 7 package\n'
        '(Solution.lean lines 14043-15098) by `certs/port_certT.py`. Changes: `lamAE` is `3 Λ lamA` (was `5 Λ`),\n'
        '`lamBE` is `2 Λ lamB` (was `4 Λ`), `lamGE` is `Λ lamG` (was `30 Λ`), with the `n = 3` slack formulas of\n'
        '`Typed3`; `sound_lo` is for `Fin 5`. Everything else is verbatim. -/\n\nopen Real\n\n')
open(os.path.join(OUT, 'CertT.lean'), 'w').write(head + s + '\n')
print('ok')
