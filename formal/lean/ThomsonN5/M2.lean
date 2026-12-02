import ThomsonN5.Cert

/-! Ported verbatim from the N = 7 package (Solution.lean lines 2820-3335); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN M2 -/
namespace M2

/-! ## The number field `ℚ(√2, 2 sin (π/5))` -/

/-- `√2`. -/
noncomputable def ra : ℝ := Real.sqrt 2

/-- `2 sin (π/5)`, the side of the regular pentagon inscribed in the unit circle. -/
noncomputable def rb : ℝ := 2 * Real.sin (π / 5)

lemma ra_sq : ra ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma rb_sq : rb ^ 2 = (5 - Real.sqrt 5) / 2 := by
  have h := Real.sin_sq_add_cos_sq (π / 5)
  rw [Real.cos_pi_div_five] at h
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold rb
  nlinarith [h, h5]

lemma rb_rel : rb ^ 4 = 5 * rb ^ 2 - 5 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have : rb ^ 4 = (rb ^ 2) ^ 2 := by ring
  rw [this, rb_sq]
  nlinarith [h5]

/-- Elements `∑ x_(4i+j) a^i b^j` of `ℚ(a, b)`, `a = √2`, `b = 2 sin (π/5)`. -/
structure K8 where
  x0 : ℚ
  x1 : ℚ
  x2 : ℚ
  x3 : ℚ
  x4 : ℚ
  x5 : ℚ
  x6 : ℚ
  x7 : ℚ
  deriving DecidableEq

namespace K8

/-- The real number represented by an element of `K8`. -/
noncomputable def toReal (x : K8) : ℝ :=
  (x.x0 : ℝ) + x.x1 * rb + x.x2 * rb ^ 2 + x.x3 * rb ^ 3 +
    ra * ((x.x4 : ℝ) + x.x5 * rb + x.x6 * rb ^ 2 + x.x7 * rb ^ 3)

/-- Zero. -/
def zero : K8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- One. -/
def one : K8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Rational constants. -/
def ofRat (c : ℚ) : K8 := ⟨c, 0, 0, 0, 0, 0, 0, 0⟩

/-- Addition. -/
def add (x y : K8) : K8 :=
  ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4, x.x5 + y.x5, x.x6 + y.x6,
    x.x7 + y.x7⟩

/-- Negation. -/
def neg (x : K8) : K8 := ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

lemma toReal_zero : zero.toReal = 0 := by simp [zero, toReal]

lemma toReal_one : one.toReal = 1 := by simp [one, toReal]

lemma toReal_ofRat (c : ℚ) : (ofRat c).toReal = c := by simp [ofRat, toReal]

lemma toReal_add (x y : K8) : (add x y).toReal = x.toReal + y.toReal := by
  simp only [add, toReal]; push_cast; ring

lemma toReal_neg (x : K8) : (neg x).toReal = - x.toReal := by
  simp only [neg, toReal]; push_cast; ring

/-- Multiplication in the basis `a^i b^j`, `x_(4i+j)`, reduced by `a^2 = 2`, `b^4 = 5 b^2 - 5`. -/
def mul (x y : K8) : K8 :=
  ⟨x.x0*y.x0 - 5*x.x1*y.x3 - 5*x.x2*y.x2 - 5*x.x3*y.x1 - 25*x.x3*y.x3 + 2*x.x4*y.x4 - 10*x.x5*y.x7 - 10*x.x6*y.x6 - 10*x.x7*y.x5 - 50*x.x7*y.x7,
    x.x0*y.x1 + x.x1*y.x0 - 5*x.x2*y.x3 - 5*x.x3*y.x2 + 2*x.x4*y.x5 + 2*x.x5*y.x4 - 10*x.x6*y.x7 - 10*x.x7*y.x6,
    x.x0*y.x2 + x.x1*y.x1 + 5*x.x1*y.x3 + x.x2*y.x0 + 5*x.x2*y.x2 + 5*x.x3*y.x1 + 20*x.x3*y.x3 + 2*x.x4*y.x6 + 2*x.x5*y.x5 + 10*x.x5*y.x7 + 2*x.x6*y.x4 + 10*x.x6*y.x6 + 10*x.x7*y.x5 + 40*x.x7*y.x7,
    x.x0*y.x3 + x.x1*y.x2 + x.x2*y.x1 + 5*x.x2*y.x3 + x.x3*y.x0 + 5*x.x3*y.x2 + 2*x.x4*y.x7 + 2*x.x5*y.x6 + 2*x.x6*y.x5 + 10*x.x6*y.x7 + 2*x.x7*y.x4 + 10*x.x7*y.x6,
    x.x0*y.x4 - 5*x.x1*y.x7 - 5*x.x2*y.x6 - 5*x.x3*y.x5 - 25*x.x3*y.x7 + x.x4*y.x0 - 5*x.x5*y.x3 - 5*x.x6*y.x2 - 5*x.x7*y.x1 - 25*x.x7*y.x3,
    x.x0*y.x5 + x.x1*y.x4 - 5*x.x2*y.x7 - 5*x.x3*y.x6 + x.x4*y.x1 + x.x5*y.x0 - 5*x.x6*y.x3 - 5*x.x7*y.x2,
    x.x0*y.x6 + x.x1*y.x5 + 5*x.x1*y.x7 + x.x2*y.x4 + 5*x.x2*y.x6 + 5*x.x3*y.x5 + 20*x.x3*y.x7 + x.x4*y.x2 + x.x5*y.x1 + 5*x.x5*y.x3 + x.x6*y.x0 + 5*x.x6*y.x2 + 5*x.x7*y.x1 + 20*x.x7*y.x3,
    x.x0*y.x7 + x.x1*y.x6 + x.x2*y.x5 + 5*x.x2*y.x7 + x.x3*y.x4 + 5*x.x3*y.x6 + x.x4*y.x3 + x.x5*y.x2 + x.x6*y.x1 + 5*x.x6*y.x3 + x.x7*y.x0 + 5*x.x7*y.x2⟩


lemma mul_core (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    ((a0*c0 - 5*a1*c3 - 5*a2*c2 - 5*a3*c1 - 25*a3*c3 + 2*a4*c4 - 10*a5*c7 - 10*a6*c6 - 10*a7*c5 - 50*a7*c7) + (a0*c1 + a1*c0 - 5*a2*c3 - 5*a3*c2 + 2*a4*c5 + 2*a5*c4 - 10*a6*c7 - 10*a7*c6)*rb + (a0*c2 + a1*c1 + 5*a1*c3 + a2*c0 + 5*a2*c2 + 5*a3*c1 + 20*a3*c3 + 2*a4*c6 + 2*a5*c5 + 10*a5*c7 + 2*a6*c4 + 10*a6*c6 + 10*a7*c5 + 40*a7*c7)*rb^2 + (a0*c3 + a1*c2 + a2*c1 + 5*a2*c3 + a3*c0 + 5*a3*c2 + 2*a4*c7 + 2*a5*c6 + 2*a6*c5 + 10*a6*c7 + 2*a7*c4 + 10*a7*c6)*rb^3 + ra*((a0*c4 - 5*a1*c7 - 5*a2*c6 - 5*a3*c5 - 25*a3*c7 + a4*c0 - 5*a5*c3 - 5*a6*c2 - 5*a7*c1 - 25*a7*c3) + (a0*c5 + a1*c4 - 5*a2*c7 - 5*a3*c6 + a4*c1 + a5*c0 - 5*a6*c3 - 5*a7*c2)*rb + (a0*c6 + a1*c5 + 5*a1*c7 + a2*c4 + 5*a2*c6 + 5*a3*c5 + 20*a3*c7 + a4*c2 + a5*c1 + 5*a5*c3 + a6*c0 + 5*a6*c2 + 5*a7*c1 + 20*a7*c3)*rb^2 + (a0*c7 + a1*c6 + a2*c5 + 5*a2*c7 + a3*c4 + 5*a3*c6 + a4*c3 + a5*c2 + a6*c1 + 5*a6*c3 + a7*c0 + 5*a7*c2)*rb^3)) =
    (a0 + a1*rb + a2*rb^2 + a3*rb^3 + ra*(a4 + a5*rb + a6*rb^2 + a7*rb^3)) * (c0 + c1*rb + c2*rb^2 + c3*rb^3 + ra*(c4 + c5*rb + c6*rb^2 + c7*rb^3)) := by
  linear_combination (-a4*c4 - a4*c5*rb - a4*c6*rb^2 - a4*c7*rb^3 - a5*c4*rb - a5*c5*rb^2 - a5*c6*rb^3 - a5*c7*rb^4 - a6*c4*rb^2 - a6*c5*rb^3 - a6*c6*rb^4 - a6*c7*rb^5 - a7*c4*rb^3 - a7*c5*rb^4 - a7*c6*rb^5 - a7*c7*rb^6) * ra_sq + (-a1*c3 - a1*c7*ra - a2*c2 - a2*c3*rb - a2*c6*ra - a2*c7*ra*rb - a3*c1 - a3*c2*rb - a3*c3*rb^2 - 5*a3*c3 - a3*c5*ra - a3*c6*ra*rb - a3*c7*ra*rb^2 - 5*a3*c7*ra - a5*c3*ra - 2*a5*c7 - a6*c2*ra - a6*c3*ra*rb - 2*a6*c6 - 2*a6*c7*rb - a7*c1*ra - a7*c2*ra*rb - a7*c3*ra*rb^2 - 5*a7*c3*ra - 2*a7*c5 - 2*a7*c6*rb - 2*a7*c7*rb^2 - 10*a7*c7) * rb_rel

lemma toReal_mul (x y : K8) : (mul x y).toReal = x.toReal * y.toReal := by
  have h := mul_core x.x0 x.x1 x.x2 x.x3 x.x4 x.x5 x.x6 x.x7 y.x0 y.x1 y.x2 y.x3 y.x4 y.x5 y.x6 y.x7
  simp only [mul, toReal]
  push_cast
  exact h

/-! ### Rational enclosures and positivity of elements of `K8` -/

/-- Term-wise lower bound of `c * A` for `lo ≤ A ≤ hi`. -/
def tl (c lo hi : ℚ) : ℚ := if 0 ≤ c then c * lo else c * hi

lemma tl_le {c lo hi : ℚ} {A : ℝ} (h1 : (lo : ℝ) ≤ A) (h2 : A ≤ (hi : ℝ)) :
    ((tl c lo hi : ℚ) : ℝ) ≤ c * A := by
  unfold tl
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    push_cast
    exact mul_le_mul_of_nonneg_left h1 hc'
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hc).le
    push_cast
    exact mul_le_mul_of_nonpos_left h2 hc'

end K8

/-- Enclosure of `√2`. -/
def aL : ℚ := 1414213562373095048801688724209 / 10 ^ 30
def aU : ℚ := aL + 1 / 10 ^ 30
/-- Enclosure of `2 sin (π/5)`. -/
def bL : ℚ := 1175570504584946258337411909278 / 10 ^ 30
def bU : ℚ := bL + 1 / 10 ^ 30
/-- Enclosure of `√5`. -/
def r5L : ℚ := 2236067977499789696409173668731276235 / 10 ^ 36
def r5U : ℚ := r5L + 1 / 10 ^ 36

lemma aL_le_ra : (aL : ℝ) ≤ ra := by
  unfold ra
  rw [Real.le_sqrt (by norm_num [aL]) (by norm_num)]
  norm_num [aL]

lemma ra_le_aU : ra ≤ (aU : ℝ) := by
  unfold ra
  rw [Real.sqrt_le_left (by norm_num [aU, aL])]
  norm_num [aU, aL]

lemma r5L_le : (r5L : ℝ) ≤ Real.sqrt 5 := by
  rw [Real.le_sqrt (by norm_num [r5L]) (by norm_num)]
  norm_num [r5L]

lemma le_r5U : Real.sqrt 5 ≤ (r5U : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num [r5U, r5L])]
  norm_num [r5U, r5L]

lemma rb_pos : 0 < rb := by
  unfold rb
  have := Real.sin_pos_of_pos_of_lt_pi (x := π / 5) (by positivity) (by linarith [Real.pi_pos])
  linarith

lemma bL_le_rb : (bL : ℝ) ≤ rb := by
  have h := rb_sq
  have h5 := le_r5U
  have hb : ((bL : ℝ)) ^ 2 ≤ (5 - (r5U : ℝ)) / 2 := by norm_num [bL, r5U, r5L]
  have hbL0 : (0 : ℝ) < bL := by norm_num [bL]
  have := rb_pos
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (add_pos hbL0 this)]

lemma rb_le_bU : rb ≤ (bU : ℝ) := by
  have h := rb_sq
  have h5 := r5L_le
  have hb : (5 - (r5L : ℝ)) / 2 ≤ ((bU : ℝ)) ^ 2 := by norm_num [bU, bL, r5L]
  have hbU0 : (0 : ℝ) < bU := by norm_num [bU, bL]
  have := rb_pos
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (add_pos hbU0 this)]

namespace K8

/-- Rational lower bound for `toReal x`. -/
def lb (x : K8) : ℚ :=
  tl x.x0 1 1 + tl x.x1 bL bU + tl x.x2 (bL ^ 2) (bU ^ 2) + tl x.x3 (bL ^ 3) (bU ^ 3) +
    tl x.x4 aL aU + tl x.x5 (aL * bL) (aU * bU) + tl x.x6 (aL * bL ^ 2) (aU * bU ^ 2) +
    tl x.x7 (aL * bL ^ 3) (aU * bU ^ 3)

lemma lb_le (x : K8) : (lb x : ℝ) ≤ x.toReal := by
  have hb1 := bL_le_rb
  have hb2 := rb_le_bU
  have ha1 := aL_le_ra
  have ha2 := ra_le_aU
  have hbL0 : (0 : ℝ) ≤ bL := by norm_num [bL]
  have haL0 : (0 : ℝ) ≤ aL := by norm_num [aL]
  have hrb0 := rb_pos.le
  have hra0 : (0 : ℝ) ≤ ra := le_trans haL0 ha1
  have e0 := tl_le (c := x.x0) (lo := 1) (hi := 1) (A := 1) (by simp) (by simp)
  have e1 := tl_le (c := x.x1) hb1 hb2
  have e2 := tl_le (c := x.x2) (lo := bL ^ 2) (hi := bU ^ 2) (A := rb ^ 2)
    (by push_cast; exact pow_le_pow_left₀ hbL0 hb1 2) (by push_cast; exact pow_le_pow_left₀ hrb0 hb2 2)
  have e3 := tl_le (c := x.x3) (lo := bL ^ 3) (hi := bU ^ 3) (A := rb ^ 3)
    (by push_cast; exact pow_le_pow_left₀ hbL0 hb1 3) (by push_cast; exact pow_le_pow_left₀ hrb0 hb2 3)
  have e4 := tl_le (c := x.x4) ha1 ha2
  have e5 := tl_le (c := x.x5) (lo := aL * bL) (hi := aU * bU) (A := ra * rb)
    (by push_cast; exact mul_le_mul ha1 hb1 hbL0 hra0)
    (by push_cast; exact mul_le_mul ha2 hb2 hrb0 (le_trans hra0 ha2))
  have e6 := tl_le (c := x.x6) (lo := aL * bL ^ 2) (hi := aU * bU ^ 2) (A := ra * rb ^ 2)
    (by push_cast; exact mul_le_mul ha1 (pow_le_pow_left₀ hbL0 hb1 2) (by positivity) hra0)
    (by push_cast; exact mul_le_mul ha2 (pow_le_pow_left₀ hrb0 hb2 2) (by positivity) (le_trans hra0 ha2))
  have e7 := tl_le (c := x.x7) (lo := aL * bL ^ 3) (hi := aU * bU ^ 3) (A := ra * rb ^ 3)
    (by push_cast; exact mul_le_mul ha1 (pow_le_pow_left₀ hbL0 hb1 3) (by positivity) hra0)
    (by push_cast; exact mul_le_mul ha2 (pow_le_pow_left₀ hrb0 hb2 3) (by positivity) (le_trans hra0 ha2))
  have hsum : (lb x : ℝ) = (tl x.x0 1 1 : ℚ) + (tl x.x1 bL bU : ℚ) + (tl x.x2 (bL ^ 2) (bU ^ 2) : ℚ) +
      (tl x.x3 (bL ^ 3) (bU ^ 3) : ℚ) + (tl x.x4 aL aU : ℚ) + (tl x.x5 (aL * bL) (aU * bU) : ℚ) +
      (tl x.x6 (aL * bL ^ 2) (aU * bU ^ 2) : ℚ) + (tl x.x7 (aL * bL ^ 3) (aU * bU ^ 3) : ℚ) := by
    unfold lb; push_cast; ring
  have htr : x.toReal = x.x0 * 1 + x.x1 * rb + x.x2 * rb ^ 2 + x.x3 * rb ^ 3 + x.x4 * ra +
      x.x5 * (ra * rb) + x.x6 * (ra * rb ^ 2) + x.x7 * (ra * rb ^ 3) := by
    unfold toReal; ring
  rw [hsum, htr]
  linarith

lemma toReal_pos {x : K8} (h : 0 < lb x) : 0 < x.toReal := by
  have := lb_le x
  have h' : (0 : ℝ) < (lb x : ℝ) := by exact_mod_cast h
  linarith

end K8

/-! ### Polynomials with `K8` coefficients: dense lists, lowest degree first -/

namespace Pl

/-- Evaluation (Horner scheme). -/
noncomputable def eval : List K8 → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c.toReal + x * eval cs x

/-- Coefficientwise addition. -/
def add : List K8 → List K8 → List K8
  | [], q => q
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => K8.add p q :: add ps qs

lemma eval_add : ∀ (p q : List K8) (x : ℝ), eval (add p q) x = eval p x + eval q x
  | [], q, x => by simp [add, eval]
  | p :: ps, [], x => by simp [add, eval]
  | p :: ps, q :: qs, x => by
      simp only [add, eval, K8.toReal_add, eval_add ps qs x]; ring

/-- Multiplication by a constant. -/
def scale (c : K8) (p : List K8) : List K8 := p.map (K8.mul c)

lemma eval_scale (c : K8) : ∀ (p : List K8) (x : ℝ), eval (scale c p) x = c.toReal * eval p x
  | [], x => by simp [scale, eval]
  | a :: as, x => by
      have ih := eval_scale c as x
      simp only [scale, List.map_cons, eval, K8.toReal_mul] at ih ⊢
      rw [ih]; ring

/-- Multiplication. -/
def mul : List K8 → List K8 → List K8
  | [], _ => []
  | a :: as, q => add (scale a q) (K8.zero :: mul as q)

lemma eval_mul : ∀ (p q : List K8) (x : ℝ), eval (mul p q) x = eval p x * eval q x
  | [], q, x => by simp [mul, eval]
  | a :: as, q, x => by
      simp only [mul, eval_add, eval_scale, eval, K8.toReal_zero, eval_mul as q x]; ring

/-- Powers. -/
def pow (p : List K8) : ℕ → List K8
  | 0 => [K8.one]
  | n + 1 => mul p (pow p n)

lemma eval_pow (p : List K8) : ∀ (n : ℕ) (x : ℝ), eval (pow p n) x = eval p x ^ n
  | 0, x => by simp [pow, eval, K8.toReal_one]
  | n + 1, x => by simp only [pow, eval_mul, eval_pow p n x]; ring

/-- Composition `p ∘ r`. -/
def comp : List K8 → List K8 → List K8
  | [], _ => []
  | c :: cs, r => add [c] (mul r (comp cs r))

lemma eval_comp : ∀ (p r : List K8) (x : ℝ), eval (comp p r) x = eval p (eval r x)
  | [], r, x => by simp [comp, eval]
  | c :: cs, r, x => by
      simp only [comp, eval_add, eval_mul, eval_comp cs r x, eval]; ring

lemma eval_nonneg (p : List K8) (hp : ∀ c ∈ p, 0 ≤ c.toReal) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ eval p x := by
  induction p with
  | nil => simp [eval]
  | cons c cs ih =>
    simp only [eval]
    exact add_nonneg (hp c (by simp)) (mul_nonneg hx (ih fun d hd => hp d (by simp [hd])))

lemma eval_pos (c : K8) (cs : List K8) (hc : 0 < c.toReal) (hcs : ∀ d ∈ cs, 0 ≤ d.toReal)
    {x : ℝ} (hx : 0 ≤ x) : 0 < eval (c :: cs) x := by
  simp only [eval]
  exact add_pos_of_pos_of_nonneg hc (mul_nonneg hx (eval_nonneg cs hcs hx))

/-- All coefficients are `0`. -/
def allZero (p : List K8) : Bool := p.all fun c => decide (c = K8.zero)

lemma eval_eq_zero_of_allZero : ∀ (p : List K8), allZero p = true → ∀ x : ℝ, eval p x = 0
  | [], _, x => by simp [eval]
  | c :: cs, h, x => by
      simp only [allZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : allZero cs = true := h.2
      simp only [eval, h.1, K8.toReal_zero, eval_eq_zero_of_allZero cs h2 x]; ring

end Pl



open Pl

/-- `√2` as an element of `K8`. -/
def kA : K8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

/-- `b = 2 sin (π/5)` as an element of `K8`. -/
def kB : K8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- `2 sin (2π/5) = 3 b - b³` as an element of `K8`. -/
def kS2 : K8 := ⟨0, 3, 0, -1, 0, 0, 0, 0⟩

/-- `2 sin (2π/5)`, expressed through `rb`. -/
noncomputable def rs2 : ℝ := 3 * rb - rb ^ 3

lemma toReal_kA : kA.toReal = ra := by simp [kA, K8.toReal]

lemma toReal_kB : kB.toReal = rb := by simp [kB, K8.toReal]

lemma toReal_kS2 : kS2.toReal = rs2 := by simp [kS2, K8.toReal, rs2]; ring

/-- Coefficients (low degree first) of the Hermite minorant `H` (multiplicity `3` at `-1`). -/
def Hlist : List K8 :=
  [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(4667 / 64 : ℚ), (-1504 / 25 : ℚ), (0 : ℚ), (128 / 25 : ℚ), (-29 / 4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(-4927 / 32 : ℚ), (992 / 5 : ℚ), (0 : ℚ), (-928 / 25 : ℚ), (-53 / 4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(-49745 / 64 : ℚ), (19552 / 25 : ℚ), (0 : ℚ), (-2592 / 25 : ℚ), (75 / 4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(5675 / 16 : ℚ), (-2912 / 5 : ℚ), (0 : ℚ), (3296 / 25 : ℚ), (82 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(49745 / 16 : ℚ), (-88832 / 25 : ℚ), (0 : ℚ), (2848 / 5 : ℚ), (101 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(12993 / 4 : ℚ), (-3584 : ℚ), (0 : ℚ), (13632 / 25 : ℚ), (56 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(4179 / 4 : ℚ), (-28416 / 25 : ℚ), (0 : ℚ), (4224 / 25 : ℚ), (12 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩]

/-- Coefficients (low degree first) of the cofactor `q`. -/
def qlist : List K8 :=
  [⟨(1 / 80 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(-110351 / 1280 : ℚ), (397 / 4 : ℚ), (0 : ℚ), (-3203 / 200 : ℚ), (-249 / 80 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
   ⟨(767307 / 2560 : ℚ), (-12547 / 64 : ℚ), (-6721 / 50 : ℚ), (254253 / 3200 : ℚ), (-116351 / 1280 : ℚ), (347 / 4 : ℚ), (0 : ℚ), (-2453 / 200 : ℚ)⟩,
   ⟨(209691 / 2560 : ℚ), (-66153 / 3200 : ℚ), (-50929 / 800 : ℚ), (169439 / 6400 : ℚ), (727691 / 2560 : ℚ), (-13747 / 64 : ℚ), (-6471 / 50 : ℚ), (272253 / 3200 : ℚ)⟩,
   ⟨(186889 / 5120 : ℚ), (-45767 / 3200 : ℚ), (-8943 / 320 : ℚ), (89867 / 6400 : ℚ), (134321 / 1280 : ℚ), (-238953 / 3200 : ℚ), (-44929 / 800 : ℚ), (227487 / 6400 : ℚ)⟩,
   ⟨(12003 / 512 : ℚ), (-30249 / 1280 : ℚ), (-14513 / 1600 : ℚ), (116313 / 12800 : ℚ), (-288201 / 2560 : ℚ), (71727 / 800 : ℚ), (62421 / 1600 : ℚ), (-89093 / 3200 : ℚ)⟩,
   ⟨(-261531 / 5120 : ℚ), (54769 / 1600 : ℚ), (66021 / 3200 : ℚ), (-15549 / 1280 : ℚ), (-31703 / 1280 : ℚ), (22827 / 1600 : ℚ), (3477 / 200 : ℚ), (-57387 / 6400 : ℚ)⟩,
   ⟨(-33603 / 2560 : ℚ), (19227 / 3200 : ℚ), (222 / 25 : ℚ), (-53787 / 12800 : ℚ), (4323 / 512 : ℚ), (-1701 / 200 : ℚ), (0 : ℚ), (981 / 800 : ℚ)⟩,
   ⟨(4179 / 1024 : ℚ), (-111 / 25 : ℚ), (0 : ℚ), (33 / 50 : ℚ), (3 / 64 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩]

/-- `H(1 - s²/2)` as a polynomial in `s`. -/
def Hs : List K8 := Pl.comp Hlist [K8.one, K8.zero, K8.ofRat (-1 / 2)]

/-- `1 - s H(1 - s²/2)`. -/
def Qs : List K8 := Pl.add [K8.one] (Pl.scale (K8.ofRat (-1)) (Pl.mul [K8.zero, K8.one] Hs))

/-- `((s - b)(s - s₂)(s - a))² (2 - s)³`. -/
def P0 : List K8 :=
  Pl.mul (Pl.pow (Pl.mul (Pl.mul [K8.neg kB, K8.one] [K8.neg kS2, K8.one]) [K8.neg kA, K8.one]) 2)
    (Pl.pow [K8.ofRat 2, K8.ofRat (-1)] 3)

theorem Qs_eq :
    Pl.allZero (Pl.add Qs (Pl.scale (K8.ofRat (-1)) (Pl.mul P0 qlist))) = true := by
  decide +kernel


lemma qlist_pos : qlist.all (fun c => decide (0 < c.lb)) = true := by decide +kernel

lemma qlist_coeff_pos : ∀ c ∈ qlist, 0 < c.toReal := by
  intro c hc
  have := List.all_eq_true.1 qlist_pos c hc
  exact K8.toReal_pos (of_decide_eq_true this)

lemma eval_qlist_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Pl.eval qlist s := by
  have hne : qlist ≠ [] := by decide
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
  have hp := qlist_coeff_pos
  rw [hcs] at hp ⊢
  exact Pl.eval_pos c cs (hp c (by simp)) (fun d hd => (hp d (by simp [hd])).le) hs

/-- The factorisation, as an identity of real polynomials. -/
lemma Qs_real (s : ℝ) :
    1 - s * Pl.eval Hlist (1 - s ^ 2 / 2) =
      ((s - rb) * (s - rs2) * (s - ra)) ^ 2 * (2 - s) ^ 3 * Pl.eval qlist s := by
  have h := Pl.eval_eq_zero_of_allZero _ Qs_eq s
  simp only [Qs, P0, Hs, Pl.eval_add, Pl.eval_scale, Pl.eval_mul, Pl.eval_pow, Pl.eval_comp,
    Pl.eval, K8.toReal_neg, K8.toReal_one, K8.toReal_zero, K8.toReal_ofRat, toReal_kA,
    toReal_kB, toReal_kS2] at h
  push_cast at h
  have hin : (1 : ℝ) + s * (0 + s * (-1 / 2 + s * 0)) = 1 - s ^ 2 / 2 := by ring
  rw [hin] at h
  linear_combination h


lemma rs2_sq : rs2 ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have e : rs2 ^ 2 = rb ^ 2 * (3 - rb ^ 2) ^ 2 := by unfold rs2; ring
  rw [e, rb_sq]
  linear_combination ((3 - Real.sqrt 5) / 8) * h5

lemma rs2_pos : 0 < rs2 := by
  have e : rs2 = rb * (3 - rb ^ 2) := by unfold rs2; ring
  rw [e]
  refine mul_pos rb_pos ?_
  rw [rb_sq]
  linarith [Real.sqrt_nonneg 5]

/-- The polynomial minorant `H` (multiplicity `3` at `-1`). -/
noncomputable def H (t : ℝ) : ℝ := Pl.eval Hlist t

lemma phi_sub_H_aux {s : ℝ} (hs : 0 < s) :
    s⁻¹ - Pl.eval Hlist (1 - s ^ 2 / 2) =
      ((s - rb) * (s - rs2) * (s - ra)) ^ 2 * (2 - s) ^ 3 * Pl.eval qlist s / s := by
  have h := Qs_real s
  rw [eq_div_iff hs.ne', sub_mul, inv_mul_cancel₀ hs.ne']
  linear_combination h

lemma sqrt_facts {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    0 < Real.sqrt (2 - 2 * t) ∧ Real.sqrt (2 - 2 * t) ≤ 2 ∧
      1 - Real.sqrt (2 - 2 * t) ^ 2 / 2 = t := by
  have hp : 0 < 2 - 2 * t := by linarith
  refine ⟨Real.sqrt_pos.2 hp, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num)]
    linarith
  · rw [Real.sq_sqrt hp.le]
    ring

lemma phi_sub_H {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    (Real.sqrt (2 - 2 * t))⁻¹ - H t =
      ((Real.sqrt (2 - 2 * t) - rb) * (Real.sqrt (2 - 2 * t) - rs2) *
          (Real.sqrt (2 - 2 * t) - ra)) ^ 2 * (2 - Real.sqrt (2 - 2 * t)) ^ 3 *
        Pl.eval qlist (Real.sqrt (2 - 2 * t)) / Real.sqrt (2 - 2 * t) := by
  obtain ⟨hs0, -, hst⟩ := sqrt_facts h1 h2
  have h := phi_sub_H_aux hs0
  rw [hst] at h
  exact h

theorem H_le_phi {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) : H t ≤ (Real.sqrt (2 - 2 * t))⁻¹ := by
  obtain ⟨hs0, hs2, -⟩ := sqrt_facts h1 h2
  have h := phi_sub_H h1 h2
  have hq := eval_qlist_pos hs0.le
  have hnn : 0 ≤ ((Real.sqrt (2 - 2 * t) - rb) * (Real.sqrt (2 - 2 * t) - rs2) *
          (Real.sqrt (2 - 2 * t) - ra)) ^ 2 * (2 - Real.sqrt (2 - 2 * t)) ^ 3 *
        Pl.eval qlist (Real.sqrt (2 - 2 * t)) / Real.sqrt (2 - 2 * t) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.2 hs2) 3)) hq.le)
      hs0.le
  linarith


lemma H_eq_phi_of_factor {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1)
    (hz : Real.sqrt (2 - 2 * t) = rb ∨ Real.sqrt (2 - 2 * t) = rs2 ∨
      Real.sqrt (2 - 2 * t) = ra ∨ Real.sqrt (2 - 2 * t) = 2) :
    H t = (Real.sqrt (2 - 2 * t))⁻¹ := by
  have h := phi_sub_H h1 h2
  have h0 : ((Real.sqrt (2 - 2 * t) - rb) * (Real.sqrt (2 - 2 * t) - rs2) *
          (Real.sqrt (2 - 2 * t) - ra)) ^ 2 * (2 - Real.sqrt (2 - 2 * t)) ^ 3 *
        Pl.eval qlist (Real.sqrt (2 - 2 * t)) / Real.sqrt (2 - 2 * t) = 0 := by
    rcases hz with hz | hz | hz | hz <;> rw [hz] <;> simp
  linarith

theorem H_eq_phi_of_node {t : ℝ}
    (h : t = -1 ∨ t = 0 ∨ t = (Real.sqrt 5 - 1) / 4 ∨ t = -(1 + Real.sqrt 5) / 4) :
    H t = (Real.sqrt (2 - 2 * t))⁻¹ := by
  have h5a : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h5b : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rcases h with rfl | rfl | rfl | rfl
  · refine H_eq_phi_of_factor (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr ?_)))
    rw [show (2 : ℝ) - 2 * (-1) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · refine H_eq_phi_of_factor (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl ?_)))
    simp [ra]
  · refine H_eq_phi_of_factor (by linarith) (by linarith) (Or.inl ?_)
    rw [show (2 : ℝ) - 2 * ((Real.sqrt 5 - 1) / 4) = rb ^ 2 by rw [rb_sq]; ring]
    exact Real.sqrt_sq rb_pos.le
  · refine H_eq_phi_of_factor (by linarith) (by linarith) (Or.inr (Or.inl ?_))
    rw [show (2 : ℝ) - 2 * (-(1 + Real.sqrt 5) / 4) = rs2 ^ 2 by rw [rs2_sq]; ring]
    exact Real.sqrt_sq rs2_pos.le

theorem node_of_H_eq_phi {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1)
    (h : H t = (Real.sqrt (2 - 2 * t))⁻¹) :
    t = -1 ∨ t = 0 ∨ t = (Real.sqrt 5 - 1) / 4 ∨ t = -(1 + Real.sqrt 5) / 4 := by
  obtain ⟨hs0, hs2, hst⟩ := sqrt_facts h1 h2
  have e := phi_sub_H h1 h2
  rw [h, sub_self] at e
  have hq := eval_qlist_pos hs0.le
  generalize Real.sqrt (2 - 2 * t) = s at hs0 hs2 hst e hq
  have hnum : ((s - rb) * (s - rs2) * (s - ra)) ^ 2 * (2 - s) ^ 3 * Pl.eval qlist s = 0 := by
    have := e.symm
    rwa [div_eq_zero_iff, or_iff_left hs0.ne'] at this
  rcases mul_eq_zero.1 hnum with hA | hq0
  · rcases mul_eq_zero.1 hA with hB | hC
    · have hB' := pow_eq_zero_iff (two_ne_zero) |>.1 hB
      rcases mul_eq_zero.1 hB' with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1' | h2'
        · have hs' : s ^ 2 = (5 - Real.sqrt 5) / 2 := by
            rw [show s = rb by linarith, rb_sq]
          right; right; left
          linarith
        · have hs' : s ^ 2 = (5 + Real.sqrt 5) / 2 := by
            rw [show s = rs2 by linarith, rs2_sq]
          right; right; right
          linarith
      · have hs' : s ^ 2 = 2 := by
          rw [show s = ra by linarith, ra_sq]
        right; left
        linarith
    · have hs' : s = 2 := by
        have := pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0) |>.1 hC
        linarith
      left
      rw [hs'] at hst
      linarith
  · exact absurd hq0 hq.ne'

end M2
/- END M2 -/


end ThomsonN5
