import ThomsonN5.ThreePoint

/-! Ported verbatim from the N = 7 package (Solution.lean lines 1584-2066); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN CERT3 -/

/-!
# Kronecker-substitution checking of polynomial identities

A polynomial `e : Ex` in three variables `u, v, t` with integer coefficients is given as an
expression tree.  To prove `∀ u v t : ℝ, e(u,v,t) = 0` it suffices to check, with kernel
(GMP) integer arithmetic, that
* every exponent of every variable is `< D`,
* the `ℓ¹`-norm of the (uncollected) coefficients is `< 2^w`,
* the value of `e` at the integers `u = 2^w`, `v = 2^(w D)`, `t = 2^(w D²)` is `0`.
-/

namespace Kron

/-- Polynomial expressions in three variables with integer coefficients. -/
inductive Ex where
  | c : ℤ → Ex
  | mon : ℕ → ℕ → ℕ → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex

namespace Ex

/-- Real value at `(u, v, t)`. -/
noncomputable def ev (u v t : ℝ) : Ex → ℝ
  | c n => (n : ℝ)
  | mon a b d => u ^ a * v ^ b * t ^ d
  | add p q => ev u v t p + ev u v t q
  | mul p q => ev u v t p * ev u v t q

/-- Integer value at the Kronecker point `u = 2^w, v = 2^(w D), t = 2^(w D²)`. -/
def kev (w D : ℕ) : Ex → ℤ
  | c n => n
  | mon a b d => ((2 ^ (w * (a + D * b + D * D * d)) : ℕ) : ℤ)
  | add p q => kev w D p + kev w D q
  | mul p q => kev w D p * kev w D q

/-- The `ℓ¹`-norm of the uncollected coefficients. -/
def l1 : Ex → ℕ
  | c n => n.natAbs
  | mon _ _ _ => 1
  | add p q => l1 p + l1 q
  | mul p q => l1 p * l1 q

/-- Degree in `u`. -/
def dx : Ex → ℕ
  | c _ => 0
  | mon a _ _ => a
  | add p q => max (dx p) (dx q)
  | mul p q => dx p + dx q

/-- Degree in `v`. -/
def dy : Ex → ℕ
  | c _ => 0
  | mon _ b _ => b
  | add p q => max (dy p) (dy q)
  | mul p q => dy p + dy q

/-- Degree in `t`. -/
def dz : Ex → ℕ
  | c _ => 0
  | mon _ _ d => d
  | add p q => max (dz p) (dz q)
  | mul p q => dz p + dz q

/-- A term `(coefficient, exponents)`. -/
abbrev Term := ℤ × ℕ × ℕ × ℕ

/-- The uncollected list of terms of an expression. -/
def toList : Ex → List Term
  | c n => [(n, 0, 0, 0)]
  | mon a b d => [(1, a, b, d)]
  | add p q => toList p ++ toList q
  | mul p q => (toList p).flatMap fun x => (toList q).map fun y =>
      (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

end Ex

/-- The value of a list of terms under a weight function. -/
def sumT {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R) (L : List Ex.Term) : R :=
  (L.map fun x => (x.1 : R) * W x.2.1 x.2.2.1 x.2.2.2).sum

lemma sumT_append {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R) (L M : List Ex.Term) :
    sumT W (L ++ M) = sumT W L + sumT W M := by
  simp [sumT]

lemma sumT_scale {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R)
    (hW : ∀ a b c a' b' c', W (a + a') (b + b') (c + c') = W a b c * W a' b' c')
    (x : Ex.Term) (M : List Ex.Term) :
    sumT W (M.map fun y => (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2))
      = (x.1 : R) * W x.2.1 x.2.2.1 x.2.2.2 * sumT W M := by
  induction M with
  | nil => simp [sumT]
  | cons y M ih =>
    simp only [List.map_cons, sumT, List.sum_cons] at ih ⊢
    rw [ih, hW]
    push_cast
    ring

lemma sumT_flatMap {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R)
    (hW : ∀ a b c a' b' c', W (a + a') (b + b') (c + c') = W a b c * W a' b' c')
    (L M : List Ex.Term) :
    sumT W (L.flatMap fun x => M.map fun y =>
      (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)) = sumT W L * sumT W M := by
  induction L with
  | nil => simp [sumT]
  | cons x L ih =>
    rw [List.flatMap_cons, sumT_append, ih, sumT_scale W hW]
    simp only [sumT, List.map_cons, List.sum_cons]
    ring


namespace Ex

/-- Generic evaluation under a weight function `W` on exponent triples. -/
def evalW {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R) : Ex → R
  | c n => (n : R)
  | mon a b d => W a b d
  | add p q => evalW W p + evalW W q
  | mul p q => evalW W p * evalW W q

lemma evalW_eq_sumT {R : Type*} [CommRing R] (W : ℕ → ℕ → ℕ → R)
    (hW : ∀ a b c a' b' c', W (a + a') (b + b') (c + c') = W a b c * W a' b' c')
    (h0 : W 0 0 0 = 1) (e : Ex) : evalW W e = sumT W e.toList := by
  induction e with
  | c n => simp [evalW, toList, sumT, h0]
  | mon a b d => simp [evalW, toList, sumT]
  | add p q ihp ihq => simp [evalW, toList, sumT_append, ihp, ihq]
  | mul p q ihp ihq => rw [evalW, toList, sumT_flatMap W hW, ihp, ihq]

/-- The real weight `u^a v^b t^d`. -/
noncomputable def Wr (u v t : ℝ) (a b d : ℕ) : ℝ := u ^ a * v ^ b * t ^ d

lemma Wr_add (u v t : ℝ) (a b c a' b' c' : ℕ) :
    Wr u v t (a + a') (b + b') (c + c') = Wr u v t a b c * Wr u v t a' b' c' := by
  simp only [Wr, pow_add]; ring

lemma Wr_zero (u v t : ℝ) : Wr u v t 0 0 0 = 1 := by simp [Wr]

/-- The Kronecker weight `2^(w (a + D b + D² d))`. -/
def Wk (w D a b d : ℕ) : ℤ := ((2 ^ (w * (a + D * b + D * D * d)) : ℕ) : ℤ)

lemma Wk_add (w D a b c a' b' c' : ℕ) :
    Wk w D (a + a') (b + b') (c + c') = Wk w D a b c * Wk w D a' b' c' := by
  simp only [Wk]
  rw [← Nat.cast_mul, ← pow_add]
  congr 2
  ring

lemma Wk_zero (w D : ℕ) : Wk w D 0 0 0 = 1 := by simp [Wk]

lemma ev_eq (u v t : ℝ) (e : Ex) : e.ev u v t = evalW (Wr u v t) e := by
  induction e with
  | c n => rfl
  | mon a b d => rfl
  | add p q ihp ihq => simp only [ev, evalW, ihp, ihq]
  | mul p q ihp ihq => simp only [ev, evalW, ihp, ihq]

lemma kev_eq (w D : ℕ) (e : Ex) : e.kev w D = evalW (Wk w D) e := by
  induction e with
  | c n => rfl
  | mon a b d => rfl
  | add p q ihp ihq => simp only [kev, evalW, ihp, ihq]
  | mul p q ihp ihq => simp only [kev, evalW, ihp, ihq]

/-- Sum of absolute values of coefficients of a term list. -/
def sumAbs (L : List Term) : ℕ := (L.map fun x => x.1.natAbs).sum

lemma sumAbs_scale (x : Term) (M : List Term) :
    sumAbs (M.map fun y => (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2))
      = x.1.natAbs * sumAbs M := by
  induction M with
  | nil => simp [sumAbs]
  | cons y M ih =>
    simp only [List.map_cons, sumAbs, List.sum_cons] at ih ⊢
    rw [ih, Int.natAbs_mul]
    ring

lemma sumAbs_flatMap (L M : List Term) :
    sumAbs (L.flatMap fun x => M.map fun y =>
      (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)) = sumAbs L * sumAbs M := by
  induction L with
  | nil => simp [sumAbs]
  | cons x L ih =>
    rw [List.flatMap_cons]
    simp only [sumAbs, List.map_append, List.sum_append] at ih ⊢
    have := sumAbs_scale x M
    simp only [sumAbs] at this
    rw [this, ih]
    simp only [List.map_cons, List.sum_cons]
    ring

lemma sumAbs_toList (e : Ex) : sumAbs e.toList = e.l1 := by
  induction e with
  | c n => simp [toList, l1, sumAbs]
  | mon a b d => simp [toList, l1, sumAbs]
  | add p q ihp ihq =>
    simp only [toList, l1, ← ihp, ← ihq, sumAbs, List.map_append, List.sum_append]
  | mul p q ihp ihq => rw [toList, sumAbs_flatMap, ihp, ihq, l1]

lemma deg_le (e : Ex) :
    ∀ x ∈ e.toList, x.2.1 ≤ e.dx ∧ x.2.2.1 ≤ e.dy ∧ x.2.2.2 ≤ e.dz := by
  induction e with
  | c n => intro x hx; simp [toList] at hx; subst hx; simp [dx, dy, dz]
  | mon a b d => intro x hx; simp [toList] at hx; subst hx; simp [dx, dy, dz]
  | add p q ihp ihq =>
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨h1, h2, h3⟩ := ihp x h
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := ihq x h
      exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _),
        h3.trans (le_max_right _ _)⟩
  | mul p q ihp ihq =>
    intro x hx
    simp only [toList, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨a1, a2, a3⟩ := ihp y hy
    obtain ⟨b1, b2, b3⟩ := ihq z hz
    exact ⟨by simp only [dx]; omega, by simp only [dy]; omega, by simp only [dz]; omega⟩

end Ex

open Ex

/-- The base-`D` code of the exponent triple of a term. -/
def code (D : ℕ) (x : Term) : ℕ := x.2.1 + D * x.2.2.1 + D * D * x.2.2.2

/-- The collected coefficient of the monomial with code `k`. -/
def coefk (D : ℕ) : List Term → ℕ → ℤ
  | [], _ => 0
  | x :: L, k => (if code D x = k then x.1 else 0) + coefk D L k

lemma regroup {R : Type*} [CommRing R] (D N : ℕ) (F : ℕ → R) (L : List Term)
    (hL : ∀ x ∈ L, code D x < N) :
    (L.map fun x => (x.1 : R) * F (code D x)).sum
      = ∑ k ∈ Finset.range N, (coefk D L k : R) * F k := by
  induction L with
  | nil => simp [coefk]
  | cons x L ih =>
    have hx : code D x < N := hL x (List.mem_cons_self)
    have ih' := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, ih', coefk]
    have h1 : ∀ k ∈ Finset.range N,
        (((if code D x = k then x.1 else 0) + coefk D L k : ℤ) : R) * F k
          = (if code D x = k then (x.1 : R) * F k else 0) + (coefk D L k : R) * F k := by
      intro k _
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hx]

lemma natAbs_coefk_le (D : ℕ) (L : List Term) (k : ℕ) : (coefk D L k).natAbs ≤ sumAbs L := by
  induction L with
  | nil => simp [coefk, sumAbs]
  | cons x L ih =>
    simp only [coefk, sumAbs, List.map_cons, List.sum_cons] at ih ⊢
    refine (Int.natAbs_add_le _ _).trans ?_
    have : (if code D x = k then x.1 else 0).natAbs ≤ x.1.natAbs := by
      split_ifs <;> simp
    omega

/-- Signed-digit uniqueness: a vanishing sum of digits of absolute value `< B` has all digits `0`. -/
lemma digit_unique (B : ℕ) (a : ℕ → ℤ) : ∀ N : ℕ, (∀ k < N, |a k| < B) →
    ∑ k ∈ Finset.range N, a k * (B : ℤ) ^ k = 0 → ∀ k < N, a k = 0 := by
  intro N
  induction N generalizing a with
  | zero => intro _ _ k hk; omega
  | succ N ih =>
    intro hb hs
    rw [Finset.sum_range_succ'] at hs
    have hB : (0 : ℤ) < B := lt_of_le_of_lt (abs_nonneg _) (hb 0 (Nat.succ_pos N))
    have hs' : ∑ k ∈ Finset.range N, a (k + 1) * (B : ℤ) ^ (k + 1) + a 0 * (B : ℤ) ^ 0 = 0 := hs
    have hfac : ∑ k ∈ Finset.range N, a (k + 1) * (B : ℤ) ^ (k + 1)
        = (B : ℤ) * ∑ k ∈ Finset.range N, a (k + 1) * (B : ℤ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfac] at hs'
    have hdvd : (B : ℤ) ∣ a 0 := by
      refine ⟨-∑ k ∈ Finset.range N, a (k + 1) * (B : ℤ) ^ k, ?_⟩
      simp only [pow_zero, mul_one] at hs'
      linarith
    have ha0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hb 0 (Nat.succ_pos N))
    have hsum : ∑ k ∈ Finset.range N, a (k + 1) * (B : ℤ) ^ k = 0 := by
      rw [ha0] at hs'
      simp only [pow_zero, mul_one, add_zero] at hs'
      rcases mul_eq_zero.1 hs' with h | h
      · exact absurd h hB.ne'
      · exact h
    have := ih (fun k => a (k + 1)) (fun k hk => hb (k + 1) (by omega)) hsum
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; exact ha0
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact this j (by omega)

lemma decode_code {D a b d : ℕ} (ha : a < D) (hb : b < D) (hd : d < D) :
    (a + D * b + D * D * d) % D = a ∧ (a + D * b + D * D * d) / D % D = b ∧
      (a + D * b + D * D * d) / D / D = d ∧ a + D * b + D * D * d < D * D * D := by
  have hD : 0 < D := by omega
  have e1 : a + D * b + D * D * d = a + D * (b + D * d) := by ring
  have h1 : (a + D * b + D * D * d) / D = b + D * d := by
    rw [e1, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ha, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [h1, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  · calc a + D * b + D * D * d < D + D * b + D * D * d := by omega
      _ = D * (b + 1) + D * D * d := by ring
      _ ≤ D * D + D * D * d := by
          have : D * (b + 1) ≤ D * D := Nat.mul_le_mul_left D hb
          omega
      _ = D * D * (d + 1) := by ring
      _ ≤ D * D * D := Nat.mul_le_mul_left _ hd

/-- **Soundness of the Kronecker check.** -/
theorem Ex.ev_eq_zero_of_kev (e : Ex) (w D : ℕ) (hx : e.dx < D) (hy : e.dy < D)
    (hz : e.dz < D) (hl : e.l1 < 2 ^ w) (hk : e.kev w D = 0) (u v t : ℝ) :
    e.ev u v t = 0 := by
  have hdeg : ∀ x ∈ e.toList, x.2.1 < D ∧ x.2.2.1 < D ∧ x.2.2.2 < D := by
    intro x hxm
    obtain ⟨h1, h2, h3⟩ := Ex.deg_le e x hxm
    exact ⟨by omega, by omega, by omega⟩
  have hcode : ∀ x ∈ e.toList, code D x < D * D * D := fun x hxm =>
    (decode_code (hdeg x hxm).1 (hdeg x hxm).2.1 (hdeg x hxm).2.2).2.2.2
  -- the Kronecker value, regrouped by monomial
  have h1 : e.kev w D = ∑ k ∈ Finset.range (D * D * D),
      (coefk D e.toList k) * (((2 ^ w : ℕ) : ℤ) ^ k) := by
    rw [Ex.kev_eq, Ex.evalW_eq_sumT _ (Ex.Wk_add w D) (Ex.Wk_zero w D)]
    have := regroup D (D * D * D) (fun k => (((2 ^ (w * k) : ℕ)) : ℤ)) e.toList hcode
    refine Eq.trans this ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul]; push_cast; rfl
  have hbound : ∀ k < D * D * D, |coefk D e.toList k| < ((2 ^ w : ℕ) : ℤ) := by
    intro k _
    have h := natAbs_coefk_le D e.toList k
    rw [Ex.sumAbs_toList] at h
    have : (coefk D e.toList k).natAbs < 2 ^ w := lt_of_le_of_lt h hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast this
  have hzero := digit_unique (2 ^ w) (coefk D e.toList) (D * D * D) hbound (h1 ▸ hk)
  -- the real value, regrouped by monomial
  have h2 : e.ev u v t = ∑ k ∈ Finset.range (D * D * D), (coefk D e.toList k : ℝ) *
      (u ^ (k % D) * v ^ (k / D % D) * t ^ (k / D / D)) := by
    rw [Ex.ev_eq, Ex.evalW_eq_sumT _ (Ex.Wr_add u v t) (Ex.Wr_zero u v t)]
    have := regroup D (D * D * D) (fun k => u ^ (k % D) * v ^ (k / D % D) * t ^ (k / D / D))
      e.toList hcode
    simp only [sumT]
    rw [← this]
    congr 1
    refine List.map_congr_left fun x hxm => ?_
    obtain ⟨p1, p2, p3⟩ := hdeg x hxm
    obtain ⟨q1, q2, q3, -⟩ := decode_code p1 p2 p3
    simp only [code, q1, q2, q3, Ex.Wr]
  rw [h2]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hzero k (Finset.mem_range.1 hk)]
  simp

end Kron

/-! ## Builders for `Ex` with evaluation lemmas -/

namespace Kron
namespace Ex

/-- The constant `1`. -/
def one : Ex := c 1

/-- The variable `u`. -/
def U : Ex := mon 1 0 0

/-- The variable `v`. -/
def V : Ex := mon 0 1 0

/-- The variable `t`. -/
def T : Ex := mon 0 0 1

/-- Negation. -/
def neg (e : Ex) : Ex := mul (c (-1)) e

/-- Subtraction. -/
def sub (e f : Ex) : Ex := add e (neg f)

/-- Scalar multiple by an integer. -/
def smul (a : ℤ) (e : Ex) : Ex := mul (c a) e

/-- Square. -/
def sq (e : Ex) : Ex := mul e e

/-- Sum of a list of expressions (right nested). -/
def sumE (l : List Ex) : Ex := l.foldr add (c 0)

/-- Sum of `f 0, …, f (r-1)`. -/
def sumRange (r : ℕ) (f : ℕ → Ex) : Ex := sumE ((List.range r).map f)

variable (u v t : ℝ)

@[simp] lemma ev_c (n : ℤ) : (c n).ev u v t = n := rfl

@[simp] lemma ev_mon (a b d : ℕ) : (mon a b d).ev u v t = u ^ a * v ^ b * t ^ d := rfl

@[simp] lemma ev_add (p q : Ex) : (add p q).ev u v t = p.ev u v t + q.ev u v t := rfl

@[simp] lemma ev_mul (p q : Ex) : (mul p q).ev u v t = p.ev u v t * q.ev u v t := rfl

@[simp] lemma ev_one : one.ev u v t = 1 := by simp [one]

@[simp] lemma ev_U : U.ev u v t = u := by simp [U]

@[simp] lemma ev_V : V.ev u v t = v := by simp [V]

@[simp] lemma ev_T : T.ev u v t = t := by simp [T]

@[simp] lemma ev_neg (e : Ex) : (neg e).ev u v t = - e.ev u v t := by simp [neg]

@[simp] lemma ev_sub (e f : Ex) : (sub e f).ev u v t = e.ev u v t - f.ev u v t := by
  simp [sub, sub_eq_add_neg]

@[simp] lemma ev_smul (a : ℤ) (e : Ex) : (smul a e).ev u v t = a * e.ev u v t := by simp [smul]

@[simp] lemma ev_sq (e : Ex) : (sq e).ev u v t = e.ev u v t ^ 2 := by simp [sq, pow_two]

lemma ev_sumE (l : List Ex) : (sumE l).ev u v t = (l.map fun e => e.ev u v t).sum := by
  induction l with
  | nil => simp [sumE]
  | cons e l ih => simpa [sumE] using congrArg (fun x => e.ev u v t + x) ih

lemma list_sum_range_map (f : ℕ → ℝ) (r : ℕ) :
    ((List.range r).map f).sum = ∑ i ∈ Finset.range r, f i := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

lemma ev_sumRange (r : ℕ) (f : ℕ → Ex) :
    (sumRange r f).ev u v t = ∑ i ∈ Finset.range r, (f i).ev u v t := by
  rw [sumRange, ev_sumE, List.map_map]
  exact list_sum_range_map (fun i => (f i).ev u v t) r

/-! ### Substitution of variables by variables or `1` -/

/-- The `a`-th power of the variable with code `i` (`0, 1, 2 ↦ u, v, t`; otherwise `1`). -/
def pw (i a : ℕ) : Ex :=
  match i with
  | 0 => mon a 0 0
  | 1 => mon 0 a 0
  | 2 => mon 0 0 a
  | _ => c 1

/-- Value of the variable with code `i`. -/
def varVal : ℕ → ℝ
  | 0 => u
  | 1 => v
  | 2 => t
  | _ => 1

lemma ev_pw (i a : ℕ) : (pw i a).ev u v t = varVal u v t i ^ a := by
  match i with
  | 0 => simp [pw, varVal]
  | 1 => simp [pw, varVal]
  | 2 => simp [pw, varVal]
  | i + 3 => simp [pw, varVal]

/-- Substitute the variables `(u, v, t)` by the variables with codes `(i, j, k)`. -/
def subst (i j k : ℕ) : Ex → Ex
  | c n => c n
  | mon a b d => mul (mul (pw i a) (pw j b)) (pw k d)
  | add p q => add (subst i j k p) (subst i j k q)
  | mul p q => mul (subst i j k p) (subst i j k q)

lemma ev_subst (i j k : ℕ) (e : Ex) :
    (subst i j k e).ev u v t = e.ev (varVal u v t i) (varVal u v t j) (varVal u v t k) := by
  induction e with
  | c n => simp [subst]
  | mon a b d => simp [subst, ev_pw]
  | add p q ihp ihq => simp [subst, ihp, ihq]
  | mul p q ihp ihq => simp [subst, ihp, ihq]

end Ex
end Kron


end ThomsonN5
