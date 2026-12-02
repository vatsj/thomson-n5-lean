import ThomsonN5.CutOneD

/-! Ported verbatim from the N = 7 package (Solution.lean lines 12905-13759); generic in N, except that the ring-ring\nclass has the single node `-1/2`, so its coercivity lemmas `hC` are one-node ones. -/

open Real

section Asm_Coerce
/-!
# One-dimensional facts for the typed cap / slab certificates (CoerceCert)

The typed three-point bound uses class minorants `H_cls ≤ phi` of the pair potential
`phi t = (√(2 - 2t))⁻¹`.  For a polynomial `H = Q / Dq` write `y = √(2 - 2t) / 2 ∈ (0, 1]`, so
`t = 1 - 2 y²`, `phi = 1 / (2 y)` and

  `phi t - H t = F(y) / (2 y Dq)`,   `F(y) = Dq - 2 y Q(1 - 2 y²)`,

a *polynomial* in `y` (no square roots, no sign case split).  Hence

* `H ≤ phi` on a `y`-interval is the polynomial inequality `F ≥ 0` (`PlainCert`);
* exact double contact at a rational node `y = p / q` is the factorisation `F = (q y - p)² G`
  (`Contact1`; two nodes: `Contact2`; simple contact at the boundary `y = 1`: `ContactA`), and
  `G ≥ g0 > 0` gives *coercivity*: `phi - H ≤ δ` forces `y` (hence `t`) close to the node.

Positivity of a polynomial on a rational `y`-interval is certified by exact Bernstein pieces
(`BPiece`), checked by list arithmetic in the kernel (no SDP data, no rounding).
-/

namespace ThomsonN5
namespace Glue
namespace Coerce

open CutOneD Base

/-! ## A. Polynomial helpers and Bernstein pieces -/

/-- Power of an integer polynomial. -/
def ppow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

theorem peval_ppow (p : List ℤ) (n : ℕ) (y : ℝ) : peval (ppow p n) y = peval p y ^ n := by
  induction n with
  | zero => simp [ppow, peval]
  | succ n ih => simp only [ppow, peval_pmul, ih, pow_succ]; ring

/-- The Bernstein sum `Σ_i β_i a^i b^(n-i)` (`i` is the running index). -/
def bernSum (a b : List ℤ) (n : ℕ) : ℕ → List ℕ → List ℤ
  | _, [] => []
  | i, β :: bs =>
    padd (pscale (β : ℤ) (pmul (ppow a i) (ppow b (n - i)))) (bernSum a b n (i + 1) bs)

theorem bernSum_nonneg (a b : List ℤ) (n : ℕ) (y : ℝ) (ha : 0 ≤ peval a y) (hb : 0 ≤ peval b y)
    (bs : List ℕ) : ∀ i : ℕ, 0 ≤ peval (bernSum a b n i bs) y := by
  induction bs with
  | nil => intro i; simp [bernSum, peval]
  | cons β bs ih =>
    intro i
    simp only [bernSum, peval_padd, peval_pscale, peval_pmul, peval_ppow]
    exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)))
      (ih (i + 1))

/-- A Bernstein piece on the rational interval `[u1/u2, w1/w2]`:
`Lam * P = Σ_i β_i (u2 y - u1)^i (w1 - w2 y)^(n-i)` with `β_i ≥ 0` and `n = length β - 1`. -/
structure BPiece where
  u1 : ℤ
  u2 : ℕ
  w1 : ℤ
  w2 : ℕ
  Lam : ℕ
  β : List ℕ

/-- The difference polynomial `Lam * P - Σ β_i (u2 y - u1)^i (w1 - w2 y)^(n-i)`. -/
def BPiece.diff (P : List ℤ) (c : BPiece) : List ℤ :=
  padd (pscale (c.Lam : ℤ) P)
    (pneg (bernSum [-c.u1, (c.u2 : ℤ)] [c.w1, -(c.w2 : ℤ)] (c.β.length - 1) 0 c.β))

/-- The check of one piece: positive scales and vanishing difference. -/
def BPiece.check (P : List ℤ) (c : BPiece) : Bool :=
  0 < c.Lam && 0 < c.u2 && 0 < c.w2 && (c.diff P).all (· == 0)

theorem BPiece.nonneg (P : List ℤ) (c : BPiece) (hc : c.check P = true) {y : ℝ}
    (h0 : (c.u1 : ℝ) ≤ c.u2 * y) (h1 : (c.w2 : ℝ) * y ≤ c.w1) : 0 ≤ peval P y := by
  simp only [BPiece.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hL, -⟩, -⟩, hz⟩ := hc
  have h := peval_eq_zero_of_all _ hz y
  simp only [BPiece.diff, peval_padd, peval_pscale, peval_pneg] at h
  have ha : 0 ≤ peval [-c.u1, (c.u2 : ℤ)] y := by
    simp only [peval]; push_cast; linarith
  have hb : 0 ≤ peval [c.w1, -(c.w2 : ℤ)] y := by
    simp only [peval]; push_cast; linarith
  have hs := bernSum_nonneg _ _ (c.β.length - 1) y ha hb c.β 0
  have hLam : (0 : ℝ) < c.Lam := by exact_mod_cast hL
  have h2 : 0 ≤ (c.Lam : ℝ) * peval P y := by push_cast at h; linarith
  exact nonneg_of_mul_nonneg_right h2 hLam

/-- A chain of Bernstein pieces covering the rational `y`-interval `[l1/l2, r1/r2]`: every piece
passes, the first starts at or before `l`, each next piece starts at or before the end of the
previous one, and the last one ends at or after `r`. -/
def chainOK (P : List ℤ) : List BPiece → ℤ → ℕ → ℤ → ℕ → Bool
  | [], _, _, _, _ => false
  | c :: cs, l1, l2, r1, r2 =>
    c.check P && decide (c.u1 * l2 ≤ l1 * c.u2) &&
      (decide (r1 * c.w2 ≤ c.w1 * r2) || chainOK P cs c.w1 c.w2 r1 r2)

theorem chainOK_nonneg (P : List ℤ) (cs : List BPiece) :
    ∀ (l1 : ℤ) (l2 : ℕ) (r1 : ℤ) (r2 : ℕ), 0 < l2 → 0 < r2 → chainOK P cs l1 l2 r1 r2 = true →
      ∀ y : ℝ, (l1 : ℝ) ≤ l2 * y → (r2 : ℝ) * y ≤ r1 → 0 ≤ peval P y := by
  induction cs with
  | nil => intro l1 l2 r1 r2 _ _ h; simp [chainOK] at h
  | cons c cs ih =>
    intro l1 l2 r1 r2 hl hr h y hy0 hy1
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hc, hleft⟩, hright⟩ := h
    have hu2 : 0 < c.u2 := by
      simp only [BPiece.check, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
    have hw2 : 0 < c.w2 := by
      simp only [BPiece.check, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
    have hlR : (0 : ℝ) < l2 := by exact_mod_cast hl
    have hrR : (0 : ℝ) < r2 := by exact_mod_cast hr
    have hu2R : (0 : ℝ) < c.u2 := by exact_mod_cast hu2
    have hw2R : (0 : ℝ) < c.w2 := by exact_mod_cast hw2
    -- left endpoint of the piece is below `y`
    have hleftR : (c.u1 : ℝ) * l2 ≤ l1 * c.u2 := by exact_mod_cast hleft
    have hpl : (c.u1 : ℝ) ≤ c.u2 * y := by
      have : (c.u1 : ℝ) * l2 ≤ c.u2 * (l2 * y) := by nlinarith
      nlinarith
    by_cases hyc : (c.w2 : ℝ) * y ≤ c.w1
    · exact c.nonneg P hc hpl hyc
    · rcases hright with hr1 | hr2
      · exfalso
        have hr1R : (r1 : ℝ) * c.w2 ≤ c.w1 * r2 := by exact_mod_cast hr1
        apply hyc
        have : (r2 : ℝ) * (c.w2 * y) ≤ r2 * c.w1 := by nlinarith
        nlinarith
      · refine ih c.w1 c.w2 r1 r2 hw2 hr hr2 y ?_ hy1
        exact le_of_lt (not_le.1 hyc)

/-! ## B. The substitution `y = √(2 - 2t) / 2` -/

/-- `y = √(2 - 2t) / 2`, so that `t = 1 - 2 y²` and `phi t = 1 / (2 y)`. -/
noncomputable def yOf (t : ℝ) : ℝ := √(2 - 2 * t) / 2

theorem yOf_pos {t : ℝ} (h : t < 1) : 0 < yOf t := by
  unfold yOf
  have : 0 < 2 - 2 * t := by linarith
  positivity

theorem yOf_sq {t : ℝ} (h : t ≤ 1) : yOf t ^ 2 = (1 - t) / 2 := by
  unfold yOf
  rw [div_pow, Real.sq_sqrt (by linarith)]
  ring

theorem one_sub_two_yOf_sq {t : ℝ} (h : t ≤ 1) : 1 - 2 * yOf t ^ 2 = t := by
  rw [yOf_sq h]; ring

theorem yOf_le_one {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) : yOf t ≤ 1 := by
  have hy := yOf_pos h2
  have := yOf_sq h2.le
  nlinarith

/-- `y ≤ yl` as soon as `t ≥ 1 - 2 yl²`. -/
theorem yOf_le_of_lo {t yl : ℝ} (h2 : t < 1) (hyl : 0 ≤ yl) (h : 1 - 2 * yl ^ 2 ≤ t) :
    yOf t ≤ yl := by
  have hy := yOf_pos h2
  have := yOf_sq h2.le
  nlinarith

/-- `y ≥ yh` as soon as `t ≤ 1 - 2 yh²`. -/
theorem le_yOf_of_hi {t yh : ℝ} (h2 : t < 1) (hyh : 0 ≤ yh) (h : t ≤ 1 - 2 * yh ^ 2) :
    yh ≤ yOf t := by
  have hy := yOf_pos h2
  have := yOf_sq h2.le
  nlinarith

theorem phi_eq_yOf (t : ℝ) : phi t = 1 / (2 * yOf t) := by
  unfold phi yOf
  have : 2 * (√(2 - 2 * t) / 2) = √(2 - 2 * t) := by ring
  rw [this, one_div]

/-- The polynomial `F(y) = Dq - 2 y Q(1 - 2 y²)`. -/
def Fpoly (Q : List ℤ) (Dq : ℕ) : List ℤ := padd [(Dq : ℤ)] (pneg (pmul [0, 2] (compQ Q)))

theorem peval_Fpoly (Q : List ℤ) (Dq : ℕ) (y : ℝ) :
    peval (Fpoly Q Dq) y = Dq - 2 * y * peval Q (1 - 2 * y ^ 2) := by
  simp only [Fpoly, peval_padd, peval_pneg, peval_pmul, peval_compQ, peval]
  push_cast
  ring

/-- **The slack as a polynomial quotient**: `phi t - Q(t)/Dq = F(y) / (2 y Dq)`. -/
theorem phi_sub_H {Q : List ℤ} {Dq : ℕ} (hD : 0 < Dq) {t : ℝ} (h : t < 1) :
    phi t - peval Q t / Dq = peval (Fpoly Q Dq) (yOf t) / (2 * yOf t * Dq) := by
  have hy := yOf_pos h
  have hD' : (0 : ℝ) < Dq := by exact_mod_cast hD
  rw [peval_Fpoly, one_sub_two_yOf_sq h.le, phi_eq_yOf t]
  field_simp

/-- If `F ≥ 0` at `y = yOf t` then `H t ≤ phi t`. -/
theorem H_le_phi_of_F {Q : List ℤ} {Dq : ℕ} (hD : 0 < Dq) {t : ℝ} (h : t < 1)
    (hF : 0 ≤ peval (Fpoly Q Dq) (yOf t)) : peval Q t / Dq ≤ phi t := by
  have hy := yOf_pos h
  have hD' : (0 : ℝ) < Dq := by exact_mod_cast hD
  have := phi_sub_H hD h (Q := Q)
  have h0 : 0 ≤ phi t - peval Q t / Dq := by rw [this]; positivity
  linarith

/-- The slack bound: `phi t - Q(t)/Dq ≤ δ` gives `F(y) ≤ 2 Dq δ` when `y ≤ 1` and `F ≥ 0`. -/
theorem F_le_of_slack {Q : List ℤ} {Dq : ℕ} (hD : 0 < Dq) {t δ : ℝ} (h : t < 1)
    (hy1 : yOf t ≤ 1) (hF : 0 ≤ peval (Fpoly Q Dq) (yOf t))
    (hs : phi t - peval Q t / Dq ≤ δ) : peval (Fpoly Q Dq) (yOf t) ≤ 2 * Dq * δ := by
  have hy := yOf_pos h
  have hD' : (0 : ℝ) < Dq := by exact_mod_cast hD
  rw [phi_sub_H hD h, div_le_iff₀ (by positivity)] at hs
  have hδ : 0 ≤ δ := by
    have h0 : 0 ≤ peval (Fpoly Q Dq) (yOf t) / (2 * yOf t * Dq) := by positivity
    have := phi_sub_H hD h (Q := Q)
    have h1 : peval (Fpoly Q Dq) (yOf t) / (2 * yOf t * Dq) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]; exact hs
    linarith
  nlinarith [mul_nonneg hD'.le hδ, mul_nonneg (mul_nonneg hD'.le hδ) hy.le]

/-! ## C. Plain certificates: `H ≤ phi` on a `y`-interval -/

/-- Certificate for `Q/Dq ≤ phi` on `y ∈ [a1/a2, b1/b2]` (`F ≥ 0` by Bernstein pieces). -/
structure PlainCert where
  Dq : ℕ
  Q : List ℤ
  pieces : List BPiece

/-- The check of a plain certificate on the `y`-interval `[a1/a2, b1/b2]`. -/
def PlainCert.check (c : PlainCert) (a1 : ℤ) (a2 : ℕ) (b1 : ℤ) (b2 : ℕ) : Bool :=
  0 < c.Dq && 0 < a2 && 0 < b2 && chainOK (Fpoly c.Q c.Dq) c.pieces a1 a2 b1 b2

/-- **Plain minorant**: a passing certificate on `[a, b]` gives `H ≤ phi` for all `t < 1` with
`1 - 2 b² ≤ t ≤ 1 - 2 a²` (`0 ≤ a`, `0 ≤ b`). -/
theorem PlainCert.le_phi (c : PlainCert) {a1 : ℤ} {a2 : ℕ} {b1 : ℤ} {b2 : ℕ}
    (hc : c.check a1 a2 b1 b2 = true) {t : ℝ} (h : t < 1)
    (ha : 0 ≤ (a1 : ℝ) / a2) (hb : 0 ≤ (b1 : ℝ) / b2)
    (hlo : 1 - 2 * ((b1 : ℝ) / b2) ^ 2 ≤ t) (hhi : t ≤ 1 - 2 * ((a1 : ℝ) / a2) ^ 2) :
    peval c.Q t / c.Dq ≤ phi t := by
  simp only [PlainCert.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, ha2⟩, hb2⟩, hch⟩ := hc
  have ha2R : (0 : ℝ) < a2 := by exact_mod_cast ha2
  have hb2R : (0 : ℝ) < b2 := by exact_mod_cast hb2
  have hy1 := yOf_le_of_lo h hb hlo
  have hy0 := le_yOf_of_hi h ha hhi
  refine H_le_phi_of_F hD h ?_
  refine chainOK_nonneg _ c.pieces a1 a2 b1 b2 ha2 hb2 hch (yOf t) ?_ ?_
  · rw [div_le_iff₀ ha2R] at hy0; linarith
  · rw [le_div_iff₀ hb2R] at hy1; linarith

/-! ## D. Contact certificates with coercivity -/

/-- From `|y - y_ν| ≤ η` to the `t`-distance of `t = 1 - 2y²` from the node `1 - 2 y_ν²`. -/
theorem abs_t_sub_node_le {y yn η : ℝ} (hy : 0 < y) (hyn : 0 ≤ yn) (h : |y - yn| ≤ η) :
    |(1 - 2 * y ^ 2) - (1 - 2 * yn ^ 2)| ≤ 2 * η * (2 * yn + η) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hη : 0 ≤ η := le_trans (abs_nonneg _) h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hη hy.le, mul_nonneg hη hyn]

/-- The distance bound for `t` from the distance bound for `y`. -/
theorem abs_t_sub_le {y yn η ν τ : ℝ} (hy : 0 < y) (hyn : 0 ≤ yn) (h : |y - yn| ≤ η)
    (hτ : |1 - 2 * yn ^ 2 - ν| + 2 * η * (2 * yn + η) ≤ τ) : |(1 - 2 * y ^ 2) - ν| ≤ τ := by
  have h1 := abs_t_sub_node_le hy hyn h
  have h2 : |(1 - 2 * y ^ 2) - ν| ≤ |(1 - 2 * y ^ 2) - (1 - 2 * yn ^ 2)| + |1 - 2 * yn ^ 2 - ν| := by
    have := abs_add_le ((1 - 2 * y ^ 2) - (1 - 2 * yn ^ 2)) (1 - 2 * yn ^ 2 - ν)
    have e : (1 - 2 * y ^ 2) - (1 - 2 * yn ^ 2) + (1 - 2 * yn ^ 2 - ν) = (1 - 2 * y ^ 2) - ν := by
      ring
    rwa [e] at this
  linarith

/-- Certificate with one double contact node `y = p/q` (class `B`, pole--ring, node `t ≈ 0`):
`F = (q y - p)² G` and `G ≥ g0 = g0n/g0d > 0` on `[0, 1]`. -/
structure Contact1 where
  Dq : ℕ
  Q : List ℤ
  p : ℕ
  q : ℕ
  G : List ℤ
  g0n : ℕ
  g0d : ℕ
  pieces : List BPiece

/-- The linear factor `q y - p`. -/
def lin (p q : ℕ) : List ℤ := [-(p : ℤ), (q : ℤ)]

theorem peval_lin (p q : ℕ) (y : ℝ) : peval (lin p q) y = q * y - p := by
  simp only [lin, peval]; push_cast; ring

/-- The check of a one-node certificate. -/
def Contact1.check (c : Contact1) : Bool :=
  0 < c.Dq && 0 < c.q && 0 < c.g0n && 0 < c.g0d &&
    (padd (Fpoly c.Q c.Dq) (pneg (pmul (pmul (lin c.p c.q) (lin c.p c.q)) c.G))).all (· == 0) &&
    chainOK (padd (pscale (c.g0d : ℤ) c.G) (pneg [(c.g0n : ℤ)])) c.pieces 0 1 1 1

theorem Contact1.factor (c : Contact1) (hc : c.check = true) (y : ℝ) :
    peval (Fpoly c.Q c.Dq) y = (c.q * y - c.p) ^ 2 * peval c.G y := by
  simp only [Contact1.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := peval_eq_zero_of_all _ hc.1.2 y
  simp only [peval_padd, peval_pneg, peval_pmul, peval_lin] at h
  nlinarith [h]

theorem Contact1.G_ge (c : Contact1) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (c.g0n : ℝ) / c.g0d ≤ peval c.G y := by
  simp only [Contact1.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, -⟩, hg0d⟩, -⟩, hch⟩ := hc
  have := chainOK_nonneg _ c.pieces 0 1 1 1 one_pos one_pos hch y (by simpa using h0)
    (by simpa using h1)
  simp only [peval_padd, peval_pscale, peval_pneg, peval] at this
  have hd : (0 : ℝ) < c.g0d := by exact_mod_cast hg0d
  rw [div_le_iff₀ hd]
  push_cast at this
  linarith

/-- **Coercivity, one node.**  If `G ≥ g0` then `H ≤ phi` on `[-1, 1)`, and a slack `≤ δ` with
`2 Dq δ ≤ g0 (q η)²` puts `t` within `τ` of `ν`, where `τ` absorbs both `2η(2 y_ν + η)` and the
distance of the rational node `1 - 2 y_ν²` from `ν`. -/
theorem Contact1.tube (c : Contact1) (hc : c.check = true) {δ η ν τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2 - ν| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t - ν| ≤ τ) := by
  have hc' := hc
  simp only [Contact1.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨hD, hq⟩, hg0n⟩, hg0d⟩, -⟩, -⟩ := hc'
  have hy := yOf_pos h2
  have hy1 := yOf_le_one h1 h2
  have hG := c.G_ge hc hy.le hy1
  have hg0 : (0 : ℝ) < (c.g0n : ℝ) / c.g0d := by positivity
  have hqR : (0 : ℝ) < c.q := by exact_mod_cast hq
  have hF : 0 ≤ peval (Fpoly c.Q c.Dq) (yOf t) := by
    rw [c.factor hc]; exact mul_nonneg (sq_nonneg _) (hg0.le.trans hG)
  refine ⟨H_le_phi_of_F hD h2 hF, fun hs => ?_⟩
  have hFle := F_le_of_slack hD h2 hy1 hF hs
  rw [c.factor hc] at hFle
  have h3 : ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2 ≤
      ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2 := by
    calc ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2
        ≤ (c.q * yOf t - c.p) ^ 2 * peval c.G (yOf t) := by nlinarith [sq_nonneg (c.q * yOf t - c.p)]
      _ ≤ 2 * c.Dq * δ := hFle
      _ ≤ _ := hδ
  have h4 : (c.q * yOf t - c.p) ^ 2 ≤ (c.q * η) ^ 2 := le_of_mul_le_mul_left h3 hg0
  have h5 : |c.q * yOf t - c.p| ≤ c.q * η := abs_le_of_sq_le_sq h4 (by positivity)
  have h6 : |yOf t - (c.p : ℝ) / c.q| ≤ η := by
    have e : (c.q : ℝ) * yOf t - c.p = c.q * (yOf t - (c.p : ℝ) / c.q) := by field_simp
    rw [e, abs_mul, abs_of_pos hqR] at h5
    exact le_of_mul_le_mul_left h5 hqR
  have := abs_t_sub_le hy (by positivity) h6 hτ
  rwa [one_sub_two_yOf_sq h2.le] at this

/-- Two nodes: if `|(y - y1)(y - y2)| ≤ η |y1 - y2| / 2` then `y` is within `η` of a node. -/
theorem two_node_alt {y y1 y2 η : ℝ} (hη : 0 ≤ η)
    (h : |(y - y1) * (y - y2)| ≤ η * |y1 - y2| / 2) : |y - y1| ≤ η ∨ |y - y2| ≤ η := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hab : |y1 - y2| ≤ |y - y1| + |y - y2| := by
    have := abs_sub_le y1 y y2
    rwa [abs_sub_comm y1 y] at this
  rw [abs_mul] at h
  have ha0 : 0 < |y - y1| := lt_of_le_of_lt hη ha
  have hb0 : 0 < |y - y2| := lt_of_le_of_lt hη hb
  rcases le_total |y - y1| |y - y2| with hle | hle
  · nlinarith [mul_lt_mul_of_pos_right ha hb0]
  · nlinarith [mul_lt_mul_of_pos_left hb ha0]

/-- Certificate with two double contact nodes `y1 = p1/q1`, `y2 = p2/q2` (class `C`, ring--ring):
`F = (q1 y - p1)² (q2 y - p2)² G` and `G ≥ g0 = g0n/g0d > 0` on `[0, 1]`. -/
structure Contact2 where
  Dq : ℕ
  Q : List ℤ
  p1 : ℕ
  q1 : ℕ
  p2 : ℕ
  q2 : ℕ
  G : List ℤ
  g0n : ℕ
  g0d : ℕ
  pieces : List BPiece

/-- The check of a two-node certificate. -/
def Contact2.check (c : Contact2) : Bool :=
  0 < c.Dq && 0 < c.q1 && 0 < c.q2 && 0 < c.g0n && 0 < c.g0d &&
    (padd (Fpoly c.Q c.Dq)
      (pneg (pmul (pmul (pmul (lin c.p1 c.q1) (lin c.p1 c.q1))
        (pmul (lin c.p2 c.q2) (lin c.p2 c.q2))) c.G))).all (· == 0) &&
    chainOK (padd (pscale (c.g0d : ℤ) c.G) (pneg [(c.g0n : ℤ)])) c.pieces 0 1 1 1

theorem Contact2.factor (c : Contact2) (hc : c.check = true) (y : ℝ) :
    peval (Fpoly c.Q c.Dq) y =
      ((c.q1 * y - c.p1) * (c.q2 * y - c.p2)) ^ 2 * peval c.G y := by
  simp only [Contact2.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := peval_eq_zero_of_all _ hc.1.2 y
  simp only [peval_padd, peval_pneg, peval_pmul, peval_lin] at h
  nlinarith [h]

theorem Contact2.G_ge (c : Contact2) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (c.g0n : ℝ) / c.g0d ≤ peval c.G y := by
  simp only [Contact2.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hg0d⟩, -⟩, hch⟩ := hc
  have := chainOK_nonneg _ c.pieces 0 1 1 1 one_pos one_pos hch y (by simpa using h0)
    (by simpa using h1)
  simp only [peval_padd, peval_pscale, peval_pneg, peval] at this
  have hd : (0 : ℝ) < c.g0d := by exact_mod_cast hg0d
  rw [div_le_iff₀ hd]
  push_cast at this
  linarith

/-- **Coercivity, two nodes.** -/
theorem Contact2.tube (c : Contact2) (hc : c.check = true) {δ η ν1 ν2 τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) *
      (c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2) ^ 2)
    (hτ1 : |1 - 2 * ((c.p1 : ℝ) / c.q1) ^ 2 - ν1| + 2 * η * (2 * ((c.p1 : ℝ) / c.q1) + η) ≤ τ)
    (hτ2 : |1 - 2 * ((c.p2 : ℝ) / c.q2) ^ 2 - ν2| + 2 * η * (2 * ((c.p2 : ℝ) / c.q2) + η) ≤ τ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    peval c.Q t / c.Dq ≤ phi t ∧
      (phi t - peval c.Q t / c.Dq ≤ δ → |t - ν1| ≤ τ ∨ |t - ν2| ≤ τ) := by
  have hc' := hc
  simp only [Contact2.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨hD, hq1⟩, hq2⟩, hg0n⟩, hg0d⟩, -⟩, -⟩ := hc'
  have hy := yOf_pos h2
  have hy1 := yOf_le_one h1 h2
  have hG := c.G_ge hc hy.le hy1
  have hg0 : (0 : ℝ) < (c.g0n : ℝ) / c.g0d := by positivity
  have hq1R : (0 : ℝ) < c.q1 := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) < c.q2 := by exact_mod_cast hq2
  have hF : 0 ≤ peval (Fpoly c.Q c.Dq) (yOf t) := by
    rw [c.factor hc]; exact mul_nonneg (sq_nonneg _) (hg0.le.trans hG)
  refine ⟨H_le_phi_of_F hD h2 hF, fun hs => ?_⟩
  have hFle := F_le_of_slack hD h2 hy1 hF hs
  rw [c.factor hc] at hFle
  set A := (c.q1 * yOf t - c.p1) * (c.q2 * yOf t - c.p2) with hA
  set B := c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2 with hB
  have h3 : ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ ((c.g0n : ℝ) / c.g0d) * B ^ 2 := by
    calc ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ A ^ 2 * peval c.G (yOf t) := by
          nlinarith [sq_nonneg A]
      _ ≤ 2 * c.Dq * δ := hFle
      _ ≤ _ := hδ
  have h4 : A ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_left h3 hg0
  have h5 : |A| ≤ |B| := sq_le_sq.1 h4
  have hA' : A = c.q1 * c.q2 * ((yOf t - (c.p1 : ℝ) / c.q1) * (yOf t - (c.p2 : ℝ) / c.q2)) := by
    rw [hA]; field_simp
  have hB' : |B| = c.q1 * c.q2 * (η * |(c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2| / 2) := by
    rw [hB]
    have : c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2 =
        (c.q1 * c.q2 * η / 2) * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c.q1 * c.q2 * η / 2)]
    ring
  rw [hA', hB', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c.q1 * c.q2)] at h5
  have h6 := le_of_mul_le_mul_left h5 (by positivity : (0 : ℝ) < c.q1 * c.q2)
  rcases two_node_alt hη h6 with h7 | h7
  · left
    have := abs_t_sub_le hy (by positivity) h7 hτ1
    rwa [one_sub_two_yOf_sq h2.le] at this
  · right
    have := abs_t_sub_le hy (by positivity) h7 hτ2
    rwa [one_sub_two_yOf_sq h2.le] at this

/-- Certificate with a simple contact at the boundary node `y = 1` (`t = -1`, class `A`,
pole--pole): `F = (1 - y) G` and `G ≥ g0 > 0` on `[ya1/ya2, 1]`. -/
structure ContactA where
  Dq : ℕ
  Q : List ℤ
  G : List ℤ
  g0n : ℕ
  g0d : ℕ
  ya1 : ℤ
  ya2 : ℕ
  pieces : List BPiece

/-- The check of a boundary-node certificate. -/
def ContactA.check (c : ContactA) : Bool :=
  0 < c.Dq && 0 < c.g0n && 0 < c.g0d && 0 < c.ya2 &&
    (padd (Fpoly c.Q c.Dq) (pneg (pmul [1, -1] c.G))).all (· == 0) &&
    chainOK (padd (pscale (c.g0d : ℤ) c.G) (pneg [(c.g0n : ℤ)])) c.pieces c.ya1 c.ya2 1 1

theorem ContactA.factor (c : ContactA) (hc : c.check = true) (y : ℝ) :
    peval (Fpoly c.Q c.Dq) y = (1 - y) * peval c.G y := by
  simp only [ContactA.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := peval_eq_zero_of_all _ hc.1.2 y
  simp only [peval_padd, peval_pneg, peval_pmul, peval] at h
  push_cast at h
  linarith [h]

theorem ContactA.G_ge (c : ContactA) (hc : c.check = true) {y : ℝ}
    (h0 : (c.ya1 : ℝ) ≤ c.ya2 * y) (h1 : y ≤ 1) : (c.g0n : ℝ) / c.g0d ≤ peval c.G y := by
  simp only [ContactA.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, hg0d⟩, hya⟩, -⟩, hch⟩ := hc
  have := chainOK_nonneg _ c.pieces c.ya1 c.ya2 1 1 hya one_pos hch y h0 (by simpa using h1)
  simp only [peval_padd, peval_pscale, peval_pneg, peval] at this
  have hd : (0 : ℝ) < c.g0d := by exact_mod_cast hg0d
  rw [div_le_iff₀ hd]
  push_cast at this
  linarith

/-- **Coercivity at the boundary node `t = -1`.**  For `t ≤ a0` (with `ya² ≤ (1 - a0)/2`,
`ya = ya1/ya2 ≥ 0`): `H ≤ phi`, and a slack `≤ δ` with `8 Dq δ ≤ g0 τ` forces `t + 1 ≤ τ`. -/
theorem ContactA.tube (c : ContactA) (hc : c.check = true) {δ τ a0 : ℝ}
    (hya : 0 ≤ (c.ya1 : ℝ) / c.ya2) (ha0 : ((c.ya1 : ℝ) / c.ya2) ^ 2 ≤ (1 - a0) / 2)
    (ha1 : a0 < 1) (hδ : 8 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * τ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ a0) :
    peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t + 1| ≤ τ) := by
  have hc' := hc
  simp only [ContactA.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨hD, hg0n⟩, hg0d⟩, hya2⟩, -⟩, -⟩ := hc'
  have h2' : t < 1 := lt_of_le_of_lt h2 ha1
  have hy := yOf_pos h2'
  have hy1 := yOf_le_one h1 h2'
  have hya2R : (0 : ℝ) < c.ya2 := by exact_mod_cast hya2
  have hyl : (c.ya1 : ℝ) / c.ya2 ≤ yOf t :=
    le_yOf_of_hi h2' hya (by linarith)
  have hyl' : (c.ya1 : ℝ) ≤ c.ya2 * yOf t := by
    rw [div_le_iff₀ hya2R] at hyl; linarith
  have hG := c.G_ge hc hyl' hy1
  have hg0 : (0 : ℝ) < (c.g0n : ℝ) / c.g0d := by positivity
  have hF : 0 ≤ peval (Fpoly c.Q c.Dq) (yOf t) := by
    rw [c.factor hc]; exact mul_nonneg (by linarith) (hg0.le.trans hG)
  refine ⟨H_le_phi_of_F hD h2' hF, fun hs => ?_⟩
  have hFle := F_le_of_slack hD h2' hy1 hF hs
  rw [c.factor hc] at hFle
  have h3 : ((c.g0n : ℝ) / c.g0d) * (1 - yOf t) ≤ 2 * c.Dq * δ :=
    le_trans (by nlinarith [sub_nonneg.2 hy1]) hFle
  have hsq := yOf_sq h2'.le
  have h4 : 4 * (1 - yOf t) ≤ τ := by
    refine le_of_mul_le_mul_left (a := (c.g0n : ℝ) / c.g0d) ?_ hg0
    nlinarith [h3, hδ]
  rw [abs_of_nonneg (by linarith)]
  nlinarith [sq_nonneg (yOf t - 1)]

/-! ## E. Shapes of the hypotheses `hA hB hC` of `cap_of_typed_tube7` and closeness of the nodes -/

/-- `hB` (pole--ring class, node `0`) from a one-node certificate. -/
theorem Contact1.hB (c : Contact1) (hc : c.check = true) {δ η τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ) :
    ∀ t, -1 ≤ t → t < 1 →
      peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t| ≤ τ) := by
  intro t h1 h2
  have := c.tube hc (ν := 0) hη hδ (by simpa using hτ) h1 h2
  simpa using this

/-- `hC` (ring--ring class, node `-1/2`) from a one-node certificate. -/
theorem Contact1.hC (c : Contact1) (hc : c.check = true) {δ η τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2 - (-1 / 2)| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ) :
    ∀ t, -1 ≤ t → t < 1 →
      peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t - (-1 / 2)| ≤ τ) :=
  fun _ h1 h2 => c.tube hc (ν := -1 / 2) hη hδ hτ h1 h2

/-- `hA` (pole--pole class, node `-1`) from a boundary-node certificate. -/
theorem ContactA.hA (c : ContactA) (hc : c.check = true) {δ τ a0 : ℝ}
    (hya : 0 ≤ (c.ya1 : ℝ) / c.ya2) (ha0 : ((c.ya1 : ℝ) / c.ya2) ^ 2 ≤ (1 - a0) / 2)
    (ha1 : a0 < 1) (hδ : 8 * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * τ) :
    ∀ t, -1 ≤ t → t ≤ a0 →
      peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t + 1| ≤ τ) :=
  fun _ h1 h2 => c.tube hc hya ha0 ha1 hδ h1 h2

/-- **Slab facts** for `hB`/`hC` (`H ≤ phi` on `[lo, 1)`) and `hA` (`H ≤ phi` on `[lo, hi]`)
from plain certificates; `lo = 1 - 2 yl²`, `hi = 1 - 2 yh²` are given by rational `y`-ends. -/
theorem PlainCert.slab_lo (c : PlainCert) {b1 : ℤ} {b2 : ℕ}
    (hc : c.check 0 1 b1 b2 = true) {lo : ℝ} (hb : 0 ≤ (b1 : ℝ) / b2)
    (hlo : 1 - 2 * ((b1 : ℝ) / b2) ^ 2 ≤ lo) :
    ∀ t, lo ≤ t → t < 1 → peval c.Q t / c.Dq ≤ phi t := by
  intro t h1 h2
  exact c.le_phi hc h2 (by simp) hb (by linarith) (by simp; linarith)

/-- Slab fact for `hA`: `H ≤ phi` for `lo ≤ t ≤ hi`. -/
theorem PlainCert.slab_two (c : PlainCert) {a1 : ℤ} {a2 : ℕ} {b1 : ℤ} {b2 : ℕ}
    (hc : c.check a1 a2 b1 b2 = true) {lo hi : ℝ} (ha : 0 ≤ (a1 : ℝ) / a2)
    (hb : 0 ≤ (b1 : ℝ) / b2) (hlo : 1 - 2 * ((b1 : ℝ) / b2) ^ 2 ≤ lo)
    (hhi : hi ≤ 1 - 2 * ((a1 : ℝ) / a2) ^ 2) (hlt : hi < 1) :
    ∀ t, lo ≤ t → t ≤ hi → peval c.Q t / c.Dq ≤ phi t := by
  intro t h1 h2
  exact c.le_phi hc (lt_of_le_of_lt h2 hlt) ha hb (by linarith) (by linarith)

end Coerce
end Glue
end ThomsonN5

end Asm_Coerce

section Asm_Coerce2
/-!
# Relaxed contact certificates (Coerce2)

`Coerce.Contact1` / `Contact2` need an *exact* double root of `F` at a rational node, which integer
SDP data cannot provide.  Here the factorisation is relaxed to

  `s · F = (q y - p)² · G + R`   (resp. `(q1 y - p1)² (q2 y - p2)² · G + R`)

with integers `s > 0`, polynomials `G, R` with `G ≥ g0 > 0` and `R ≥ 0` on `[0, 1]` (both by exact
Bernstein chains).  Then `F ≥ 0` on `[0, 1]` (so `H ≤ phi`), and `F ≤ 2 Dq δ` forces
`g0 (q y - p)² ≤ 2 s Dq δ`, i.e. the same coercivity as in the exact case with `Dq` replaced by
`s Dq`.
-/

namespace ThomsonN5
namespace Glue
namespace Coerce

open CutOneD Base

/-! ## A. One node -/

/-- Relaxed one-node certificate (class `B`): `s F = (q y - p)² G + R`, `G ≥ g0`, `R ≥ 0`. -/
structure Contact1R where
  Dq : ℕ
  Q : List ℤ
  p : ℕ
  q : ℕ
  s : ℕ
  G : List ℤ
  R : List ℤ
  g0n : ℕ
  g0d : ℕ
  pieces : List BPiece
  piecesR : List BPiece

/-- The check of a relaxed one-node certificate. -/
def Contact1R.check (c : Contact1R) : Bool :=
  0 < c.Dq && 0 < c.q && 0 < c.s && 0 < c.g0n && 0 < c.g0d &&
    (padd (pscale (c.s : ℤ) (Fpoly c.Q c.Dq))
      (pneg (padd (pmul (pmul (lin c.p c.q) (lin c.p c.q)) c.G) c.R))).all (· == 0) &&
    chainOK (padd (pscale (c.g0d : ℤ) c.G) (pneg [(c.g0n : ℤ)])) c.pieces 0 1 1 1 &&
    chainOK c.R c.piecesR 0 1 1 1

theorem Contact1R.factor (c : Contact1R) (hc : c.check = true) (y : ℝ) :
    c.s * peval (Fpoly c.Q c.Dq) y = (c.q * y - c.p) ^ 2 * peval c.G y + peval c.R y := by
  simp only [Contact1R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := peval_eq_zero_of_all _ hc.1.1.2 y
  simp only [peval_padd, peval_pneg, peval_pmul, peval_pscale, peval_lin] at h
  push_cast at h
  nlinarith [h]

theorem Contact1R.G_ge (c : Contact1R) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (c.g0n : ℝ) / c.g0d ≤ peval c.G y := by
  simp only [Contact1R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hg0d⟩, -⟩, hch⟩, -⟩ := hc
  have := chainOK_nonneg _ c.pieces 0 1 1 1 one_pos one_pos hch y (by simpa using h0)
    (by simpa using h1)
  simp only [peval_padd, peval_pscale, peval_pneg, peval] at this
  have hd : (0 : ℝ) < c.g0d := by exact_mod_cast hg0d
  rw [div_le_iff₀ hd]
  push_cast at this
  linarith

theorem Contact1R.R_nonneg (c : Contact1R) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y)
    (h1 : y ≤ 1) : 0 ≤ peval c.R y := by
  simp only [Contact1R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have := chainOK_nonneg _ c.piecesR 0 1 1 1 one_pos one_pos hc.2 y (by simpa using h0)
    (by simpa using h1)
  exact this

/-- **Coercivity, one node, relaxed.**  `2 s Dq δ ≤ g0 (q η)²` puts `t` within `τ` of `ν`. -/
theorem Contact1R.tube (c : Contact1R) (hc : c.check = true) {δ η ν τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.s * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2 - ν| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t - ν| ≤ τ) := by
  have hc' := hc
  simp only [Contact1R.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hq⟩, hs⟩, hg0n⟩, hg0d⟩, -⟩, -⟩, -⟩ := hc'
  have hy := yOf_pos h2
  have hy1 := yOf_le_one h1 h2
  have hG := c.G_ge hc hy.le hy1
  have hR := c.R_nonneg hc hy.le hy1
  have hfac := c.factor hc (yOf t)
  have hg0 : (0 : ℝ) < (c.g0n : ℝ) / c.g0d := by positivity
  have hqR : (0 : ℝ) < c.q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < c.s := by exact_mod_cast hs
  have hLG : ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2 ≤
      (c.q * yOf t - c.p) ^ 2 * peval c.G (yOf t) := by
    nlinarith [sq_nonneg (c.q * yOf t - c.p)]
  have hsF : ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2 ≤
      c.s * peval (Fpoly c.Q c.Dq) (yOf t) := by linarith
  have hF : 0 ≤ peval (Fpoly c.Q c.Dq) (yOf t) := by
    have h0 : 0 ≤ (c.s : ℝ) * peval (Fpoly c.Q c.Dq) (yOf t) :=
      le_trans (mul_nonneg hg0.le (sq_nonneg _)) hsF
    exact nonneg_of_mul_nonneg_right h0 hsR
  refine ⟨H_le_phi_of_F hD h2 hF, fun hs' => ?_⟩
  have hFle := F_le_of_slack hD h2 hy1 hF hs'
  have h3 : ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2 ≤
      ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2 := by
    calc ((c.g0n : ℝ) / c.g0d) * (c.q * yOf t - c.p) ^ 2
        ≤ c.s * peval (Fpoly c.Q c.Dq) (yOf t) := hsF
      _ ≤ c.s * (2 * c.Dq * δ) := mul_le_mul_of_nonneg_left hFle hsR.le
      _ = 2 * c.s * c.Dq * δ := by ring
      _ ≤ _ := hδ
  have h4 : (c.q * yOf t - c.p) ^ 2 ≤ (c.q * η) ^ 2 := le_of_mul_le_mul_left h3 hg0
  have h5 : |c.q * yOf t - c.p| ≤ c.q * η := abs_le_of_sq_le_sq h4 (by positivity)
  have h6 : |yOf t - (c.p : ℝ) / c.q| ≤ η := by
    have e : (c.q : ℝ) * yOf t - c.p = c.q * (yOf t - (c.p : ℝ) / c.q) := by field_simp
    rw [e, abs_mul, abs_of_pos hqR] at h5
    exact le_of_mul_le_mul_left h5 hqR
  have := abs_t_sub_le hy (by positivity) h6 hτ
  rwa [one_sub_two_yOf_sq h2.le] at this

/-- `hB` (pole--ring class, node `0`) from a relaxed one-node certificate. -/
theorem Contact1R.hB (c : Contact1R) (hc : c.check = true) {δ η τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.s * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ) :
    ∀ t, -1 ≤ t → t < 1 →
      peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t| ≤ τ) := by
  intro t h1 h2
  have := c.tube hc (ν := 0) hη hδ (by simpa using hτ) h1 h2
  simpa using this

/-! ## B. Two nodes -/

/-- Relaxed two-node certificate (class `C`): `s F = (q1 y - p1)² (q2 y - p2)² G + R`. -/
structure Contact2R where
  Dq : ℕ
  Q : List ℤ
  p1 : ℕ
  q1 : ℕ
  p2 : ℕ
  q2 : ℕ
  s : ℕ
  G : List ℤ
  R : List ℤ
  g0n : ℕ
  g0d : ℕ
  pieces : List BPiece
  piecesR : List BPiece

/-- The check of a relaxed two-node certificate. -/
def Contact2R.check (c : Contact2R) : Bool :=
  0 < c.Dq && 0 < c.q1 && 0 < c.q2 && 0 < c.s && 0 < c.g0n && 0 < c.g0d &&
    (padd (pscale (c.s : ℤ) (Fpoly c.Q c.Dq))
      (pneg (padd (pmul (pmul (pmul (lin c.p1 c.q1) (lin c.p1 c.q1))
        (pmul (lin c.p2 c.q2) (lin c.p2 c.q2))) c.G) c.R))).all (· == 0) &&
    chainOK (padd (pscale (c.g0d : ℤ) c.G) (pneg [(c.g0n : ℤ)])) c.pieces 0 1 1 1 &&
    chainOK c.R c.piecesR 0 1 1 1

theorem Contact2R.factor (c : Contact2R) (hc : c.check = true) (y : ℝ) :
    c.s * peval (Fpoly c.Q c.Dq) y =
      ((c.q1 * y - c.p1) * (c.q2 * y - c.p2)) ^ 2 * peval c.G y + peval c.R y := by
  simp only [Contact2R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := peval_eq_zero_of_all _ hc.1.1.2 y
  simp only [peval_padd, peval_pneg, peval_pmul, peval_pscale, peval_lin] at h
  push_cast at h
  nlinarith [h]

theorem Contact2R.G_ge (c : Contact2R) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (c.g0n : ℝ) / c.g0d ≤ peval c.G y := by
  simp only [Contact2R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hg0d⟩, -⟩, hch⟩, -⟩ := hc
  have := chainOK_nonneg _ c.pieces 0 1 1 1 one_pos one_pos hch y (by simpa using h0)
    (by simpa using h1)
  simp only [peval_padd, peval_pscale, peval_pneg, peval] at this
  have hd : (0 : ℝ) < c.g0d := by exact_mod_cast hg0d
  rw [div_le_iff₀ hd]
  push_cast at this
  linarith

theorem Contact2R.R_nonneg (c : Contact2R) (hc : c.check = true) {y : ℝ} (h0 : 0 ≤ y)
    (h1 : y ≤ 1) : 0 ≤ peval c.R y := by
  simp only [Contact2R.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have := chainOK_nonneg _ c.piecesR 0 1 1 1 one_pos one_pos hc.2 y (by simpa using h0)
    (by simpa using h1)
  exact this

/-- **Coercivity, two nodes, relaxed.** -/
theorem Contact2R.tube (c : Contact2R) (hc : c.check = true) {δ η ν1 ν2 τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.s * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) *
      (c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2) ^ 2)
    (hτ1 : |1 - 2 * ((c.p1 : ℝ) / c.q1) ^ 2 - ν1| + 2 * η * (2 * ((c.p1 : ℝ) / c.q1) + η) ≤ τ)
    (hτ2 : |1 - 2 * ((c.p2 : ℝ) / c.q2) ^ 2 - ν2| + 2 * η * (2 * ((c.p2 : ℝ) / c.q2) + η) ≤ τ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    peval c.Q t / c.Dq ≤ phi t ∧
      (phi t - peval c.Q t / c.Dq ≤ δ → |t - ν1| ≤ τ ∨ |t - ν2| ≤ τ) := by
  have hc' := hc
  simp only [Contact2R.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hq1⟩, hq2⟩, hs⟩, hg0n⟩, hg0d⟩, -⟩, -⟩, -⟩ := hc'
  have hy := yOf_pos h2
  have hy1 := yOf_le_one h1 h2
  have hG := c.G_ge hc hy.le hy1
  have hR := c.R_nonneg hc hy.le hy1
  have hfac := c.factor hc (yOf t)
  have hg0 : (0 : ℝ) < (c.g0n : ℝ) / c.g0d := by positivity
  have hq1R : (0 : ℝ) < c.q1 := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) < c.q2 := by exact_mod_cast hq2
  have hsR : (0 : ℝ) < c.s := by exact_mod_cast hs
  set A := (c.q1 * yOf t - c.p1) * (c.q2 * yOf t - c.p2) with hA
  have hLG : ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ A ^ 2 * peval c.G (yOf t) := by
    nlinarith [sq_nonneg A]
  have hsF : ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ c.s * peval (Fpoly c.Q c.Dq) (yOf t) := by
    linarith
  have hF : 0 ≤ peval (Fpoly c.Q c.Dq) (yOf t) := by
    have h0 : 0 ≤ (c.s : ℝ) * peval (Fpoly c.Q c.Dq) (yOf t) :=
      le_trans (mul_nonneg hg0.le (sq_nonneg _)) hsF
    exact nonneg_of_mul_nonneg_right h0 hsR
  refine ⟨H_le_phi_of_F hD h2 hF, fun hs' => ?_⟩
  have hFle := F_le_of_slack hD h2 hy1 hF hs'
  set B := c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2 with hB
  have h3 : ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ ((c.g0n : ℝ) / c.g0d) * B ^ 2 := by
    calc ((c.g0n : ℝ) / c.g0d) * A ^ 2 ≤ c.s * peval (Fpoly c.Q c.Dq) (yOf t) := hsF
      _ ≤ c.s * (2 * c.Dq * δ) := mul_le_mul_of_nonneg_left hFle hsR.le
      _ = 2 * c.s * c.Dq * δ := by ring
      _ ≤ _ := hδ
  have h4 : A ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_left h3 hg0
  have h5 : |A| ≤ |B| := sq_le_sq.1 h4
  have hA' : A = c.q1 * c.q2 * ((yOf t - (c.p1 : ℝ) / c.q1) * (yOf t - (c.p2 : ℝ) / c.q2)) := by
    rw [hA]; field_simp
  have hB' : |B| = c.q1 * c.q2 * (η * |(c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2| / 2) := by
    rw [hB]
    have : c.q1 * c.q2 * η * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) / 2 =
        (c.q1 * c.q2 * η / 2) * ((c.p1 : ℝ) / c.q1 - (c.p2 : ℝ) / c.q2) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c.q1 * c.q2 * η / 2)]
    ring
  rw [hA', hB', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c.q1 * c.q2)] at h5
  have h6 := le_of_mul_le_mul_left h5 (by positivity : (0 : ℝ) < c.q1 * c.q2)
  rcases two_node_alt hη h6 with h7 | h7
  · left
    have := abs_t_sub_le hy (by positivity) h7 hτ1
    rwa [one_sub_two_yOf_sq h2.le] at this
  · right
    have := abs_t_sub_le hy (by positivity) h7 hτ2
    rwa [one_sub_two_yOf_sq h2.le] at this

/-- `hC` (ring--ring class, node `-1/2`) from a relaxed one-node certificate. -/
theorem Contact1R.hC (c : Contact1R) (hc : c.check = true) {δ η τ : ℝ} (hη : 0 ≤ η)
    (hδ : 2 * c.s * c.Dq * δ ≤ ((c.g0n : ℝ) / c.g0d) * (c.q * η) ^ 2)
    (hτ : |1 - 2 * ((c.p : ℝ) / c.q) ^ 2 - (-1 / 2)| + 2 * η * (2 * ((c.p : ℝ) / c.q) + η) ≤ τ) :
    ∀ t, -1 ≤ t → t < 1 →
      peval c.Q t / c.Dq ≤ phi t ∧ (phi t - peval c.Q t / c.Dq ≤ δ → |t - (-1 / 2)| ≤ τ) :=
  fun _ h1 h2 => c.tube hc (ν := -1 / 2) hη hδ hτ h1 h2

end Coerce
end Glue
end ThomsonN5

end Asm_Coerce2

