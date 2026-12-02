import ThomsonN5.M2

/-! Ported verbatim from the N = 7 package (Solution.lean lines 3989-4099); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN P3ext -/

/-! ## P3: Bregman (Taylor) lower bounds for the Coulomb pair potential (agent7) -/

namespace Base

lemma phi_pos {t : ℝ} (h : t < 1) : 0 < phi t := by
  unfold phi
  have : 0 < 2 - 2 * t := by linarith
  positivity

lemma phi_sq_mul {t : ℝ} (h : t < 1) : phi t ^ 2 * (2 - 2 * t) = 1 := by
  unfold phi
  have h2 : 0 < 2 - 2 * t := by linarith
  rw [inv_pow, Real.sq_sqrt h2.le]
  exact inv_mul_cancel₀ h2.ne'

/-- With `a = phi t0`, `b = phi t` the increment `τ = t - t0` is `(b² - a²) / (2 a² b²)`. -/
lemma phi_tau_eq {t0 t : ℝ} (h0 : t0 < 1) (h : t < 1) :
    t - t0 = (phi t ^ 2 - phi t0 ^ 2) / (2 * phi t0 ^ 2 * phi t ^ 2) := by
  have ha := phi_pos h0
  have hb := phi_pos h
  have ha2 := phi_sq_mul h0
  have hb2 := phi_sq_mul h
  generalize phi t0 = a at *
  generalize phi t = b at *
  rw [eq_div_iff (by positivity)]
  linear_combination b ^ 2 * ha2 - a ^ 2 * hb2

/-- **Bregman cubic bound** for the Coulomb pair potential `phi t = (2 - 2t)^(-1/2)`:
the remainder of the *first-order* Taylor expansion at `t0` dominates the *second and third
order* Taylor terms.  With `phi' = phi^3`, `phi'' = 3 phi^5`, `phi''' = 15 phi^7`, this reads
`phi t ≥ phi t0 + phi' τ + phi'' τ²/2 + phi''' τ³/6`, `τ = t - t0` (any sign of `τ`).
The gap is `(a-b)^4 (5a^3 + 20a^2 b + 29 a b^2 + 16 b^3) / (16 b^6)`, `a = phi t0`, `b = phi t`. -/
lemma phi_bregman_cubic {t0 t : ℝ} (h0 : t0 < 1) (h : t < 1) :
    phi t0 + phi t0 ^ 3 * (t - t0) + 3 / 2 * phi t0 ^ 5 * (t - t0) ^ 2
      + 5 / 2 * phi t0 ^ 7 * (t - t0) ^ 3 ≤ phi t := by
  have ha := phi_pos h0
  have hb := phi_pos h
  have hτ := phi_tau_eq h0 h
  generalize phi t0 = a at *
  generalize phi t = b at *
  have key : b - (a + a ^ 3 * (t - t0) + 3 / 2 * a ^ 5 * (t - t0) ^ 2
      + 5 / 2 * a ^ 7 * (t - t0) ^ 3)
      = (a - b) ^ 4 * (5 * a ^ 3 + 20 * a ^ 2 * b + 29 * a * b ^ 2 + 16 * b ^ 3) / (16 * b ^ 6) := by
    rw [hτ]
    field_simp
    ring
  have : 0 ≤ (a - b) ^ 4 * (5 * a ^ 3 + 20 * a ^ 2 * b + 29 * a * b ^ 2 + 16 * b ^ 3)
      / (16 * b ^ 6) := by
    positivity
  linarith

/-- **Bregman quintic bound**: the order-5 Taylor polynomial of `phi` at `t0` is a lower bound
for `phi t`, for every `t0, t < 1` (either sign of `τ = t - t0`).  The gap is
`(a-b)^6 (63a^5 + 378a^4 b + 938a^3 b^2 + 1218a^2 b^3 + 843 a b^4 + 256 b^5) / (256 b^10)`. -/
lemma phi_bregman_quintic {t0 t : ℝ} (h0 : t0 < 1) (h : t < 1) :
    phi t0 + phi t0 ^ 3 * (t - t0) + 3 / 2 * phi t0 ^ 5 * (t - t0) ^ 2
      + 5 / 2 * phi t0 ^ 7 * (t - t0) ^ 3 + 35 / 8 * phi t0 ^ 9 * (t - t0) ^ 4
      + 63 / 8 * phi t0 ^ 11 * (t - t0) ^ 5 ≤ phi t := by
  have ha := phi_pos h0
  have hb := phi_pos h
  have hτ := phi_tau_eq h0 h
  generalize phi t0 = a at *
  generalize phi t = b at *
  have key : b - (a + a ^ 3 * (t - t0) + 3 / 2 * a ^ 5 * (t - t0) ^ 2
      + 5 / 2 * a ^ 7 * (t - t0) ^ 3 + 35 / 8 * a ^ 9 * (t - t0) ^ 4
      + 63 / 8 * a ^ 11 * (t - t0) ^ 5)
      = (a - b) ^ 6 * (63 * a ^ 5 + 378 * a ^ 4 * b + 938 * a ^ 3 * b ^ 2 + 1218 * a ^ 2 * b ^ 3
          + 843 * a * b ^ 4 + 256 * b ^ 5) / (256 * b ^ 10) := by
    rw [hτ]
    field_simp
    ring
  have : 0 ≤ (a - b) ^ 6 * (63 * a ^ 5 + 378 * a ^ 4 * b + 938 * a ^ 3 * b ^ 2
      + 1218 * a ^ 2 * b ^ 3 + 843 * a * b ^ 4 + 256 * b ^ 5) / (256 * b ^ 10) := by
    positivity
  linarith

/-- **Bregman septic bound**: the order-7 Taylor polynomial of `phi` at `t0` is a lower bound
for `phi t`, for every `t0, t < 1`.  The gap is `(a-b)^8 (429a^7 + 3432a^6 b + 11979a^5 b^2
+ 23760a^4 b^3 + 29115a^3 b^4 + 22248a^2 b^5 + 9949 a b^6 + 2048 b^7) / (2048 b^14)`. -/
lemma phi_bregman_septic {t0 t : ℝ} (h0 : t0 < 1) (h : t < 1) :
    phi t0 + phi t0 ^ 3 * (t - t0) + 3 / 2 * phi t0 ^ 5 * (t - t0) ^ 2
      + 5 / 2 * phi t0 ^ 7 * (t - t0) ^ 3 + 35 / 8 * phi t0 ^ 9 * (t - t0) ^ 4
      + 63 / 8 * phi t0 ^ 11 * (t - t0) ^ 5 + 231 / 16 * phi t0 ^ 13 * (t - t0) ^ 6
      + 429 / 16 * phi t0 ^ 15 * (t - t0) ^ 7 ≤ phi t := by
  have ha := phi_pos h0
  have hb := phi_pos h
  have hτ := phi_tau_eq h0 h
  generalize phi t0 = a at *
  generalize phi t = b at *
  have key : b - (a + a ^ 3 * (t - t0) + 3 / 2 * a ^ 5 * (t - t0) ^ 2
      + 5 / 2 * a ^ 7 * (t - t0) ^ 3 + 35 / 8 * a ^ 9 * (t - t0) ^ 4
      + 63 / 8 * a ^ 11 * (t - t0) ^ 5 + 231 / 16 * a ^ 13 * (t - t0) ^ 6
      + 429 / 16 * a ^ 15 * (t - t0) ^ 7)
      = (a - b) ^ 8 * (429 * a ^ 7 + 3432 * a ^ 6 * b + 11979 * a ^ 5 * b ^ 2
          + 23760 * a ^ 4 * b ^ 3 + 29115 * a ^ 3 * b ^ 4 + 22248 * a ^ 2 * b ^ 5
          + 9949 * a * b ^ 6 + 2048 * b ^ 7) / (2048 * b ^ 14) := by
    rw [hτ]
    field_simp
    ring
  have : 0 ≤ (a - b) ^ 8 * (429 * a ^ 7 + 3432 * a ^ 6 * b + 11979 * a ^ 5 * b ^ 2
      + 23760 * a ^ 4 * b ^ 3 + 29115 * a ^ 3 * b ^ 4 + 22248 * a ^ 2 * b ^ 5
      + 9949 * a * b ^ 6 + 2048 * b ^ 7) / (2048 * b ^ 14) := by
    positivity
  linarith

end Base

/- END P3ext -/


end ThomsonN5
