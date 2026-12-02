import ThomsonN5.CertF

/-! Ported verbatim from the N = 7 package (Solution.lean lines 15100-15582); generic in N. -/

open Real

section Asm_SlabHead
/-!
# One-dimensional facts for the typed slab certificates: `H ≤ φ` on an interval

`φ(t) = (√(2 - 2t))⁻¹`.  For `t < 1` put `y = √((1 - t)/2) > 0`, so that `t = 1 - 2 y²` and
`φ(t) = 1/(2y)`.  A polynomial `H(t) = Q(t)/Lam` satisfies `H ≤ φ` iff `q(y) = Lam - 2 y Q(1 - 2y²) ≥ 0`.

A certificate for `q ≥ 0` on `{ν₂ y² ≤ μ₂}` (i.e. `t ≥ lo`) or `{ν₂ y² ≤ μ₂, μ₁ ≤ ν₁ y²}`
(i.e. `lo ≤ t ≤ hi`) is an exact polynomial identity

  `m · Lam · q(y) = Σ_T mult_T(y) · Σ (weight · square)`

where `mult_T` is a product of a subset of the atoms `y`, `μ₂ - ν₂ y²`, `ν₁ y² - μ₁`, and all
weights are natural numbers.  The identity is checked by kernel evaluation of integer polynomials.
-/

namespace ThomsonN5
namespace SlabOneD

/-- Integer polynomial (low degree first) evaluated at a real point. -/
def peval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, y => (a : ℝ) + y * peval as y

/-- Sum of integer polynomials. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: padd as bs

/-- Scalar multiple. -/
def pscale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

/-- Negation. -/
def pneg (p : List ℤ) : List ℤ := p.map (- ·)

/-- Product. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => padd (pscale a q) (0 :: pmul as q)

theorem peval_padd (p q : List ℤ) (y : ℝ) : peval (padd p q) y = peval p y + peval q y := by
  induction p generalizing q with
  | nil => simp [padd, peval]
  | cons a as ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons b bs => simp only [padd, peval, ih]; push_cast; ring

theorem peval_pscale (c : ℤ) (p : List ℤ) (y : ℝ) : peval (pscale c p) y = c * peval p y := by
  induction p with
  | nil => simp [pscale, peval]
  | cons a as ih =>
    simp only [pscale, List.map_cons, peval] at ih ⊢
    rw [ih]; push_cast; ring

theorem peval_pneg (p : List ℤ) (y : ℝ) : peval (pneg p) y = - peval p y := by
  induction p with
  | nil => simp [pneg, peval]
  | cons a as ih =>
    simp only [pneg, List.map_cons, peval] at ih ⊢
    rw [ih]; push_cast; ring

theorem peval_pmul (p q : List ℤ) (y : ℝ) : peval (pmul p q) y = peval p y * peval q y := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a as ih =>
    simp only [pmul, peval_padd, peval_pscale, peval, ih]; ring

/-- `Q(1 - 2 y²)` for `Q` given by its coefficient list. -/
def compQ : List ℤ → List ℤ
  | [] => []
  | c :: cs => padd [c] (pmul [1, 0, -2] (compQ cs))

theorem peval_compQ (Q : List ℤ) (y : ℝ) : peval (compQ Q) y = peval Q (1 - 2 * y ^ 2) := by
  induction Q with
  | nil => simp [compQ, peval]
  | cons c cs ih =>
    simp only [compQ, peval_padd, peval_pmul, ih, peval]; ring

/-- Weighted sum of squares `Σ d ρ²` (integer polynomial). -/
def sqSum : List (ℕ × List ℤ) → List ℤ
  | [] => []
  | (d, r) :: rs => padd (pscale d (pmul r r)) (sqSum rs)

/-- Real-valued weighted sum of squares. -/
def sqEval (L : List (ℕ × List ℤ)) (y : ℝ) : ℝ := (L.map fun x => (x.1 : ℝ) * peval x.2 y ^ 2).sum

theorem peval_sqSum (L : List (ℕ × List ℤ)) (y : ℝ) : peval (sqSum L) y = sqEval L y := by
  induction L with
  | nil => simp [sqSum, peval, sqEval]
  | cons x rs ih =>
    obtain ⟨d, r⟩ := x
    simp only [sqSum, peval_padd, peval_pscale, peval_pmul, ih, sqEval, List.map_cons, List.sum_cons]
    push_cast; ring

theorem sqEval_nonneg (L : List (ℕ × List ℤ)) (y : ℝ) : 0 ≤ sqEval L y := by
  unfold sqEval
  refine List.sum_nonneg ?_
  intro z hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hz
  positivity

theorem peval_eq_zero_of_all (p : List ℤ) (h : p.all (· == 0) = true) (y : ℝ) : peval p y = 0 := by
  induction p with
  | nil => simp [peval]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [peval, h.1, ih h.2]; simp

/-- The interval parameters: `t ≥ lo` reads `ν₂ (1 - t) ≤ 2 μ₂` and `t ≤ hi` reads `2 μ₁ ≤ ν₁ (1 - t)`. -/
structure Par where
  mu2 : ℤ
  nu2 : ℤ
  mu1 : ℤ
  nu1 : ℤ

/-- One multiplier term: the flags say which of the atoms `y`, `μ₂ - ν₂ y²`, `ν₁ y² - μ₁`
occur in the multiplier; `sq` is the weighted sum of squares it multiplies. -/
structure Term where
  fy : Bool
  f2 : Bool
  f1 : Bool
  sq : List (ℕ × List ℤ)

/-- The multiplier polynomial of a term. -/
def Term.mult (P : Par) (T : Term) : List ℤ :=
  pmul (if T.fy then [0, 1] else [1])
    (pmul (if T.f2 then [P.mu2, 0, -P.nu2] else [1]) (if T.f1 then [-P.mu1, 0, P.nu1] else [1]))

/-- Sum over the terms of `mult * sqSum`. -/
def sumTerms (P : Par) : List Term → List ℤ
  | [] => []
  | T :: Ts => padd (pmul (T.mult P) (sqSum T.sq)) (sumTerms P Ts)

/-- Data of a certificate for `H = Q / Lam`. -/
structure Cert where
  m : ℕ
  Lam : ℕ
  Q : List ℤ
  terms : List Term

/-- `m (Lam - 2 y Q(1 - 2y²)) - Σ mult * squares`. -/
def Cert.diff (P : Par) (c : Cert) : List ℤ :=
  padd (pscale c.m (padd [(c.Lam : ℤ)] (pneg (pmul [0, 2] (compQ c.Q)))))
    (pneg (sumTerms P c.terms))


/-! ## Fast check by evaluation at a large integer point (Kronecker substitution)

If an integer polynomial `R` satisfies `R(X) = 0` and all its coefficients have absolute value
`< X`, then `R = 0`.  The coefficient bound is obtained from `ℓ¹`-norm majorants along the same
expression tree as the identity, so the kernel only evaluates a few hundred big-integer operations
instead of expanding all polynomial products. -/

/-- Horner evaluation of an integer polynomial at an integer point. -/
def evalZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: as, x => a + x * evalZ as x

theorem evalZ_padd (p q : List ℤ) (x : ℤ) : evalZ (padd p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [padd, evalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [padd, evalZ]
    | cons b bs => simp only [padd, evalZ, ih]; ring

theorem evalZ_pscale (c : ℤ) (p : List ℤ) (x : ℤ) : evalZ (pscale c p) x = c * evalZ p x := by
  induction p with
  | nil => simp [pscale, evalZ]
  | cons a as ih =>
    simp only [pscale, List.map_cons, evalZ] at ih ⊢
    rw [ih]; ring

theorem evalZ_pneg (p : List ℤ) (x : ℤ) : evalZ (pneg p) x = - evalZ p x := by
  induction p with
  | nil => simp [pneg, evalZ]
  | cons a as ih =>
    simp only [pneg, List.map_cons, evalZ] at ih ⊢
    rw [ih]; ring

theorem evalZ_pmul (p q : List ℤ) (x : ℤ) : evalZ (pmul p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil => simp [pmul, evalZ]
  | cons a as ih =>
    simp only [pmul, evalZ_padd, evalZ_pscale, evalZ, ih]; ring

theorem evalZ_compQ (Q : List ℤ) (x : ℤ) : evalZ (compQ Q) x = evalZ Q (1 - 2 * (x * x)) := by
  induction Q with
  | nil => simp [compQ, evalZ]
  | cons c cs ih =>
    simp only [compQ, evalZ_padd, evalZ_pmul, ih, evalZ]; ring

/-- Evaluation of `Σ d ρ²` at an integer point. -/
def sqSumZ (X : ℤ) : List (ℕ × List ℤ) → ℤ
  | [] => 0
  | (d, r) :: rs => (d : ℤ) * (evalZ r X * evalZ r X) + sqSumZ X rs

theorem evalZ_sqSum (L : List (ℕ × List ℤ)) (X : ℤ) : evalZ (sqSum L) X = sqSumZ X L := by
  induction L with
  | nil => simp [sqSum, sqSumZ, evalZ]
  | cons x rs ih =>
    obtain ⟨d, r⟩ := x
    simp only [sqSum, sqSumZ, evalZ_padd, evalZ_pscale, evalZ_pmul, ih]

/-- Evaluation of the multiplier of a term at an integer point. -/
def multZ (P : Par) (X : ℤ) (T : Term) : ℤ :=
  cond T.fy X 1 * (cond T.f2 (P.mu2 - P.nu2 * (X * X)) 1 * cond T.f1 (P.nu1 * (X * X) - P.mu1) 1)

theorem evalZ_mult (P : Par) (T : Term) (X : ℤ) : evalZ (T.mult P) X = multZ P X T := by
  obtain ⟨fy, f2, f1, sq⟩ := T
  cases fy <;> cases f2 <;> cases f1 <;>
    simp only [Term.mult, multZ, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte,
      evalZ_pmul, evalZ] <;> ring

/-- Evaluation of `Σ mult * squares` at an integer point. -/
def sumTermsZ (P : Par) (X : ℤ) : List Term → ℤ
  | [] => 0
  | T :: Ts => multZ P X T * sqSumZ X T.sq + sumTermsZ P X Ts

theorem evalZ_sumTerms (P : Par) (Ts : List Term) (X : ℤ) :
    evalZ (sumTerms P Ts) X = sumTermsZ P X Ts := by
  induction Ts with
  | nil => simp [sumTerms, sumTermsZ, evalZ]
  | cons T Ts ih =>
    simp only [sumTerms, sumTermsZ, evalZ_padd, evalZ_pmul, evalZ_mult, evalZ_sqSum, ih]

/-- The identity `m (Lam - 2 y Q(1 - 2y²)) - Σ mult * squares` evaluated at `y = X`. -/
def Cert.diffZ (P : Par) (c : Cert) (X : ℤ) : ℤ :=
  (c.m : ℤ) * ((c.Lam : ℤ) - 2 * X * evalZ c.Q (1 - 2 * (X * X))) - sumTermsZ P X c.terms

theorem evalZ_diff (P : Par) (c : Cert) (X : ℤ) : evalZ (c.diff P) X = c.diffZ P X := by
  simp only [Cert.diff, Cert.diffZ, evalZ_padd, evalZ_pscale, evalZ_pneg, evalZ_pmul,
    evalZ_compQ, evalZ_sumTerms, evalZ]
  ring

/-- The `ℓ¹` norm of an integer polynomial. -/
def l1 : List ℤ → ℕ
  | [] => 0
  | a :: as => a.natAbs + l1 as

theorem mem_natAbs_le_l1 {p : List ℤ} {a : ℤ} (h : a ∈ p) : a.natAbs ≤ l1 p := by
  induction p with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [l1]
    · have := ih h
      simp only [l1]
      omega

theorem l1_padd (p q : List ℤ) : l1 (padd p q) ≤ l1 p + l1 q := by
  induction p generalizing q with
  | nil => simp [padd, l1]
  | cons a as ih =>
    cases q with
    | nil => simp [padd, l1]
    | cons b bs =>
      simp only [padd, l1]
      have h1 := ih bs
      have h2 := Int.natAbs_add_le a b
      omega

theorem l1_pscale (c : ℤ) (p : List ℤ) : l1 (pscale c p) = c.natAbs * l1 p := by
  induction p with
  | nil => simp [pscale, l1]
  | cons a as ih =>
    simp only [pscale, List.map_cons, l1] at ih ⊢
    rw [ih, Int.natAbs_mul]; ring

theorem l1_pneg (p : List ℤ) : l1 (pneg p) = l1 p := by
  induction p with
  | nil => simp [pneg, l1]
  | cons a as ih =>
    simp only [pneg, List.map_cons, l1] at ih ⊢
    rw [ih, Int.natAbs_neg]

theorem l1_pmul (p q : List ℤ) : l1 (pmul p q) ≤ l1 p * l1 q := by
  induction p with
  | nil => simp [pmul, l1]
  | cons a as ih =>
    have h1 := l1_padd (pscale a q) (0 :: pmul as q)
    rw [l1_pscale] at h1
    have h2 : l1 (0 :: pmul as q) = l1 (pmul as q) := by simp [l1]
    have h3 : l1 (a :: as) * l1 q = a.natAbs * l1 q + l1 as * l1 q := by
      simp only [l1]; ring
    have h4 : l1 as * l1 q + a.natAbs * l1 q = l1 as * l1 q + a.natAbs * l1 q := rfl
    simp only [pmul]
    rw [h3]
    rw [h2] at h1
    have h5 := Nat.add_le_add_left ih (a.natAbs * l1 q)
    exact h1.trans h5

/-- Majorant of `ℓ¹ (compQ Q)`. -/
def cqB : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + 3 * cqB cs

theorem l1_compQ (Q : List ℤ) : l1 (compQ Q) ≤ cqB Q := by
  induction Q with
  | nil => simp [compQ, cqB, l1]
  | cons c cs ih =>
    simp only [compQ, cqB]
    refine (l1_padd _ _).trans ?_
    have h1 : l1 [c] = c.natAbs := by simp [l1]
    have h2 : l1 (pmul [1, 0, -2] (compQ cs)) ≤ 3 * cqB cs := by
      refine (l1_pmul _ _).trans ?_
      have h3 : l1 [1, 0, -2] = 3 := by simp [l1]
      rw [h3]
      exact Nat.mul_le_mul_left _ ih
    omega

/-- Majorant of `ℓ¹ (sqSum L)`. -/
def sqSumB : List (ℕ × List ℤ) → ℕ
  | [] => 0
  | (d, r) :: rs => d * (l1 r * l1 r) + sqSumB rs

theorem l1_sqSum (L : List (ℕ × List ℤ)) : l1 (sqSum L) ≤ sqSumB L := by
  induction L with
  | nil => simp [sqSum, sqSumB, l1]
  | cons x rs ih =>
    obtain ⟨d, r⟩ := x
    simp only [sqSum, sqSumB]
    refine (l1_padd _ _).trans (Nat.add_le_add ?_ ih)
    rw [l1_pscale, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (l1_pmul r r)

/-- Majorant of `ℓ¹` of the multiplier of a term. -/
def multB (P : Par) (T : Term) : ℕ :=
  cond T.f2 (P.mu2.natAbs + P.nu2.natAbs) 1 * cond T.f1 (P.mu1.natAbs + P.nu1.natAbs) 1

theorem l1_mult (P : Par) (T : Term) : l1 (T.mult P) ≤ multB P T := by
  unfold Term.mult multB
  have hA : l1 (if T.fy then [0, 1] else [1]) = 1 := by
    cases T.fy <;> simp [l1]
  have hB2 : l1 (if T.f2 then [P.mu2, 0, -P.nu2] else [1])
      = cond T.f2 (P.mu2.natAbs + P.nu2.natAbs) 1 := by
    cases T.f2 <;> simp [l1]
  have hB1 : l1 (if T.f1 then [-P.mu1, 0, P.nu1] else [1])
      = cond T.f1 (P.mu1.natAbs + P.nu1.natAbs) 1 := by
    cases T.f1 <;> simp [l1]
  refine (l1_pmul _ _).trans ?_
  rw [hA, one_mul]
  refine (l1_pmul _ _).trans ?_
  rw [hB2, hB1]

/-- Majorant of `ℓ¹ (sumTerms P Ts)`. -/
def sumTermsB (P : Par) : List Term → ℕ
  | [] => 0
  | T :: Ts => multB P T * sqSumB T.sq + sumTermsB P Ts

theorem l1_sumTerms (P : Par) (Ts : List Term) : l1 (sumTerms P Ts) ≤ sumTermsB P Ts := by
  induction Ts with
  | nil => simp [sumTerms, sumTermsB, l1]
  | cons T Ts ih =>
    simp only [sumTerms, sumTermsB]
    refine (l1_padd _ _).trans (Nat.add_le_add ?_ ih)
    exact (l1_pmul _ _).trans (Nat.mul_le_mul (l1_mult P T) (l1_sqSum T.sq))

/-- A bound for the absolute values of all coefficients of the identity polynomial. -/
def Cert.bound (P : Par) (c : Cert) : ℕ := c.m * (c.Lam + 2 * cqB c.Q) + sumTermsB P c.terms

theorem l1_diff (P : Par) (c : Cert) : l1 (c.diff P) ≤ c.bound P := by
  unfold Cert.diff Cert.bound
  refine (l1_padd _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [l1_pscale, Int.natAbs_natCast]
    refine Nat.mul_le_mul_left _ ?_
    refine (l1_padd _ _).trans ?_
    rw [l1_pneg]
    have h1 : l1 [(c.Lam : ℤ)] = c.Lam := by simp [l1]
    have h2 : l1 (pmul [0, 2] (compQ c.Q)) ≤ 2 * cqB c.Q := by
      refine (l1_pmul _ _).trans ?_
      have h3 : l1 [0, 2] = 2 := by simp [l1]
      rw [h3]
      exact Nat.mul_le_mul_left _ (l1_compQ c.Q)
    omega
  · rw [l1_pneg]
    exact l1_sumTerms P c.terms

theorem all_zero_of_evalZ (X : ℤ) (hX : 0 < X) :
    ∀ R : List ℤ, evalZ R X = 0 → (∀ a ∈ R, |a| < X) → R.all (· == 0) = true
  | [], _, _ => by simp
  | a :: as, h, hb => by
    simp only [evalZ] at h
    have hdvd : X ∣ a := ⟨-(evalZ as X), by linarith⟩
    have ha : a = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hb a (List.mem_cons_self ..))
    subst ha
    have h2 : evalZ as X = 0 := by
      have h3 : X * evalZ as X = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hX.ne'
      · exact h4
    have h5 := all_zero_of_evalZ X hX as h2 (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    simpa using h5

/-- The check: positivity of the scales and vanishing of the identity at `y = 2 bound + 2`, a point
larger than twice every coefficient of the identity polynomial. -/
def Cert.check (P : Par) (c : Cert) : Bool :=
  0 < c.m && 0 < c.Lam && c.diffZ P (2 * (c.bound P : ℤ) + 2) == 0

theorem Cert.check_spec (P : Par) (c : Cert) (hc : c.check P = true) :
    0 < c.m ∧ 0 < c.Lam ∧ (c.diff P).all (· == 0) = true := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hm, hL⟩, hz⟩ := hc
  refine ⟨hm, hL, ?_⟩
  have hX : (0 : ℤ) < 2 * (c.bound P : ℤ) + 2 := by positivity
  refine all_zero_of_evalZ _ hX _ ?_ ?_
  · rw [evalZ_diff]
    exact hz
  · intro a ha
    have h1 : a.natAbs ≤ c.bound P := (mem_natAbs_le_l1 ha).trans (l1_diff P c)
    have h2 : (a.natAbs : ℤ) ≤ (c.bound P : ℤ) := by exact_mod_cast h1
    rw [Int.abs_eq_natAbs]
    linarith


theorem Term.nonneg (P : Par) (T : Term) (y : ℝ) (h0 : 0 ≤ y)
    (h2 : (P.nu2 : ℝ) * y ^ 2 ≤ P.mu2) (h1 : (P.mu1 : ℝ) ≤ P.nu1 * y ^ 2) :
    0 ≤ peval (T.mult P) y * sqEval T.sq y := by
  refine mul_nonneg ?_ (sqEval_nonneg _ _)
  unfold Term.mult
  simp only [peval_pmul]
  refine mul_nonneg ?_ (mul_nonneg ?_ ?_)
  · cases T.fy <;> simp [peval, h0]
  · cases T.f2
    · simp [peval]
    · simp only [ite_true, peval]; push_cast; nlinarith
  · cases T.f1
    · simp [peval]
    · simp only [ite_true, peval]; push_cast; nlinarith

theorem sumTerms_nonneg (P : Par) (Ts : List Term) (y : ℝ) (h0 : 0 ≤ y)
    (h2 : (P.nu2 : ℝ) * y ^ 2 ≤ P.mu2) (h1 : (P.mu1 : ℝ) ≤ P.nu1 * y ^ 2) :
    0 ≤ peval (sumTerms P Ts) y := by
  induction Ts with
  | nil => simp [sumTerms, peval]
  | cons T Ts ih =>
    simp only [sumTerms, peval_padd, peval_pmul, peval_sqSum]
    exact add_nonneg (T.nonneg P y h0 h2 h1 |> fun h => by simpa [peval_pmul, peval_sqSum] using h) ih

theorem Cert.nonneg (P : Par) (c : Cert) (hc : c.check P = true) (y : ℝ) (h0 : 0 ≤ y)
    (h2 : (P.nu2 : ℝ) * y ^ 2 ≤ P.mu2) (h1 : (P.mu1 : ℝ) ≤ P.nu1 * y ^ 2) :
    0 ≤ (c.Lam : ℝ) - 2 * y * peval c.Q (1 - 2 * y ^ 2) := by
  obtain ⟨hm, -, hz⟩ := Cert.check_spec P c hc
  have h := peval_eq_zero_of_all _ hz y
  have hs := sumTerms_nonneg P c.terms y h0 h2 h1
  simp only [Cert.diff, peval_padd, peval_pscale, peval_pneg, peval_pmul, peval_compQ, peval] at h
  have hm' : (0 : ℝ) < c.m := by exact_mod_cast hm
  push_cast at h
  have : (c.m : ℝ) * ((c.Lam : ℝ) - 2 * y * peval c.Q (1 - 2 * y ^ 2)) = peval (sumTerms P c.terms) y := by
    linarith
  by_contra hneg
  have hneg' := not_le.1 hneg
  nlinarith [mul_pos hm' (neg_pos.2 hneg')]

/-- **Soundness**: a passing certificate gives `Q(t) / Lam ≤ (√(2 - 2t))⁻¹` for `t < 1` with
`ν₂ (1 - t) ≤ 2 μ₂` and `2 μ₁ ≤ ν₁ (1 - t)`. -/
theorem Cert.sound (P : Par) (c : Cert) (hc : c.check P = true) {t : ℝ}
    (h2 : (P.nu2 : ℝ) * (1 - t) ≤ 2 * P.mu2) (h1 : 2 * (P.mu1 : ℝ) ≤ P.nu1 * (1 - t))
    (ht : t < 1) :
    peval c.Q t / c.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹ := by
  have hD : (0 : ℝ) < c.Lam := by
    have hL := (Cert.check_spec P c hc).2.1
    exact_mod_cast hL
  have hpos : 0 < 2 - 2 * t := by linarith
  set s := Real.sqrt (2 - 2 * t) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hss : s ^ 2 = 2 - 2 * t := Real.sq_sqrt hpos.le
  have hy2 : (s / 2) ^ 2 = (1 - t) / 2 := by rw [div_pow, hss]; ring
  have hy2' : (P.nu2 : ℝ) * (s / 2) ^ 2 ≤ P.mu2 := by rw [hy2]; linarith
  have hy1' : (P.mu1 : ℝ) ≤ P.nu1 * (s / 2) ^ 2 := by rw [hy2]; linarith
  have h0 := c.nonneg P hc (s / 2) (by positivity) hy2' hy1'
  have e1 : 1 - 2 * (s / 2) ^ 2 = t := by nlinarith
  rw [e1] at h0
  rw [div_le_iff₀ hD, ← one_div, div_mul_eq_mul_div, le_div_iff₀ hs0]
  nlinarith

end SlabOneD
end ThomsonN5

end Asm_SlabHead

