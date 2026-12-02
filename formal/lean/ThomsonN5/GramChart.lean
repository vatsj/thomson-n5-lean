import ThomsonN5.Gauge

/-! Gram-closeness to the triangular bipyramid gives closeness in coordinates after an isometry.
Ported from the N = 7 package (Solution.lean lines 5198-5651, namespace `GV`), with the reference
triple `P 0, P 1, P 3` and its constants; the chart radius is `13/2 · w`. -/

open Real

namespace ThomsonN5

namespace GV

open Base

lemma inner_coord (x y : R3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma norm_sq_coord (x : R3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma pent0 : triBipyramid 0 = !₂[1, 0, 0] := by
  simp [triBipyramid, cyl]

lemma pent1 : triBipyramid 1 = !₂[cos (2 * π / 3), sin (2 * π / 3), 0] := by
  simp [triBipyramid, cyl]

lemma pent5' : triBipyramid 3 = !₂[0, 0, 1] := by
  simp [triBipyramid, cyl]


lemma abs_le_one_of_sq_add {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : |a| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-! The reference triple is `P 0, P 1, P 3` (two ring points and the north pole), with Gram values
`c1 = -1/2`, `0`, `0` and `s1 = √3/2`. The constants below are those of this triple; the resulting
chart radius is `13/2 · w` (it is `11/2 · w` for the pentagonal bipyramid). -/

lemma s1_bounds {s1 : ℝ} (hs1 : s1 ^ 2 = 3 / 4) (hs1p : 0 < s1) :
    866 / 1000 ≤ s1 ∧ s1 ≤ 867 / 1000 := by
  constructor <;> nlinarith

lemma L22_bounds {g01 L22 w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 10)
    (hg01 : |g01 - (-1 / 2)| ≤ w)
    (hL22p : 0 < L22) (hL22 : L22 ^ 2 = 1 - g01 ^ 2) : 8 / 10 ≤ L22 ∧ L22 ≤ 1 := by
  obtain ⟨g01l, g01u⟩ := abs_le.1 hg01
  constructor <;> nlinarith

lemma L32_bound {g01 g05 g15 L22 L32 w : ℝ} (hw0 : 0 ≤ w)
    (hg01l : -6 / 10 ≤ g01) (hg01u : g01 ≤ -4 / 10)
    (hg05 : |g05| ≤ w) (hg15 : |g15| ≤ w)
    (hL22a : 8 / 10 ≤ L22) (hL32 : L32 * L22 = g15 - g01 * g05) : |L32| ≤ 2 * w := by
  obtain ⟨g05l, g05u⟩ := abs_le.1 hg05
  obtain ⟨g15l, g15u⟩ := abs_le.1 hg15
  have h1 : |L32| * L22 ≤ 16 / 10 * w := by
    have : |L32 * L22| = |L32| * L22 := by rw [abs_mul, abs_of_pos (by linarith : 0 < L22)]
    rw [← this, hL32, abs_le]
    constructor <;> nlinarith
  nlinarith [abs_nonneg L32]

lemma L33_bounds {g05 L32 L33 w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 10)
    (hg05 : |g05| ≤ w) (hL32 : |L32| ≤ 2 * w)
    (hL33p : 0 < L33) (hL33 : L33 ^ 2 = 1 - g05 ^ 2 - L32 ^ 2) :
    97 / 100 ≤ L33 ∧ L33 ≤ 1 ∧ 1 - L33 ≤ 26 / 100 * w := by
  obtain ⟨g05l, g05u⟩ := abs_le.1 hg05
  obtain ⟨l32l, l32u⟩ := abs_le.1 hL32
  have hg2 : g05 ^ 2 ≤ w ^ 2 := by nlinarith
  have hl2 : L32 ^ 2 ≤ (2 * w) ^ 2 := by nlinarith
  have h1 : L33 ≤ 1 := by nlinarith [sq_nonneg g05, sq_nonneg L32]
  have h2 : 97 / 100 ≤ L33 := by nlinarith
  refine ⟨h2, h1, ?_⟩
  nlinarith

lemma L22_s1_close {s1 g01 L22 w : ℝ} (hw0 : 0 ≤ w)
    (hs1a : 866 / 1000 ≤ s1)
    (hg01 : |g01 - (-1 / 2)| ≤ w) (hg01l : -6 / 10 ≤ g01) (hg01u : g01 ≤ -4 / 10)
    (hL22a : 8 / 10 ≤ L22) (hs1 : s1 ^ 2 = 3 / 4) (hL22 : L22 ^ 2 = 1 - g01 ^ 2) :
    |L22 - s1| ≤ 67 / 100 * w := by
  obtain ⟨g01l', g01u'⟩ := abs_le.1 hg01
  have key : (L22 - s1) * (L22 + s1) = (-1 / 2 - g01) * (-1 / 2 + g01) := by nlinarith
  have hpos : 0 < L22 + s1 := by linarith
  have h2 : |L22 - s1| * (L22 + s1) = |-1 / 2 - g01| * |-1 / 2 + g01| := by
    rw [← abs_of_pos hpos, ← abs_mul, key, abs_mul]
  have h3 : |-1 / 2 - g01| ≤ w := by rw [abs_sub_comm]; exact hg01
  have h4 : |-1 / 2 + g01| ≤ 11 / 10 := by
    rw [abs_le]; constructor <;> linarith
  have h5 : |-1 / 2 - g01| * |-1 / 2 + g01| ≤ 11 / 10 * w := by
    calc |-1 / 2 - g01| * |-1 / 2 + g01| ≤ w * (11 / 10) :=
          mul_le_mul h3 h4 (abs_nonneg _) hw0
      _ = 11 / 10 * w := by ring
  nlinarith [abs_nonneg (L22 - s1)]

lemma abs_mul_le' {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x * y| ≤ p * q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma db_bound {s1 g01 L22 a b a0 b0 w : ℝ} (hw0 : 0 ≤ w)
    (hg01 : |g01 - (-1 / 2)| ≤ w) (hg01l : -6 / 10 ≤ g01) (hg01u : g01 ≤ -4 / 10)
    (hL22a : 8 / 10 ≤ L22) (hLs : |L22 - s1| ≤ 67 / 100 * w)
    (ha0 : |a0| ≤ 1) (hb0 : |b0| ≤ 1) (e0 : |a - a0| ≤ w)
    (e1 : |(g01 * a + L22 * b) - (-1 / 2 * a0 + s1 * b0)| ≤ w) : |b - b0| ≤ 41 / 10 * w := by
  have key : L22 * (b - b0) = ((g01 * a + L22 * b) - (-1 / 2 * a0 + s1 * b0))
      - g01 * (a - a0) - (g01 - (-1 / 2)) * a0 + (s1 - L22) * b0 := by ring
  have hg : |g01| ≤ 6 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have t2 : |g01 * (a - a0)| ≤ 6 / 10 * w := abs_mul_le' hg e0
  have t3 : |(g01 - (-1 / 2)) * a0| ≤ w * 1 := abs_mul_le' hg01 ha0
  have hLs' : |s1 - L22| ≤ 67 / 100 * w := by rw [abs_sub_comm]; exact hLs
  have t4 : |(s1 - L22) * b0| ≤ 67 / 100 * w * 1 := abs_mul_le' hLs' hb0
  obtain ⟨t1l, t1u⟩ := abs_le.1 e1
  obtain ⟨t2l, t2u⟩ := abs_le.1 t2
  obtain ⟨t3l, t3u⟩ := abs_le.1 t3
  obtain ⟨t4l, t4u⟩ := abs_le.1 t4
  have h1 : |L22 * (b - b0)| ≤ 327 / 100 * w := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < L22)] at h1
  nlinarith [abs_nonneg (b - b0)]

lemma dc_bound {g05 L32 L33 a b c c0 w : ℝ} (hw0 : 0 ≤ w)
    (hg05 : |g05| ≤ w) (hL32 : |L32| ≤ 2 * w)
    (hL33a : 97 / 100 ≤ L33) (hL33b : L33 ≤ 1) (hL33c : 1 - L33 ≤ 26 / 100 * w)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc0 : |c0| ≤ 1)
    (e5 : |(g05 * a + L32 * b + L33 * c) - c0| ≤ w) : |c - c0| ≤ 44 / 10 * w := by
  have key : L33 * (c - c0) = ((g05 * a + L32 * b + L33 * c) - c0)
      + (1 - L33) * c0 - g05 * a - L32 * b := by ring
  have h1L : |1 - L33| ≤ 26 / 100 * w := abs_le.2 ⟨by linarith, hL33c⟩
  have t2 : |(1 - L33) * c0| ≤ 26 / 100 * w * 1 := abs_mul_le' h1L hc0
  have t3 : |g05 * a| ≤ w * 1 := abs_mul_le' hg05 ha
  have t4 : |L32 * b| ≤ 2 * w * 1 := abs_mul_le' hL32 hb
  obtain ⟨t1l, t1u⟩ := abs_le.1 e5
  obtain ⟨t2l, t2u⟩ := abs_le.1 t2
  obtain ⟨t3l, t3u⟩ := abs_le.1 t3
  obtain ⟨t4l, t4u⟩ := abs_le.1 t4
  have h1 : |L33 * (c - c0)| ≤ 426 / 100 * w := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < L33)] at h1
  nlinarith [abs_nonneg (c - c0)]

lemma core_bound {s1 g01 g05 g15 L22 L32 L33 a b c a0 b0 c0 w : ℝ}
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / 10)
    (hs1 : s1 ^ 2 = 3 / 4) (hs1p : 0 < s1)
    (hg01 : |g01 - (-1 / 2)| ≤ w) (hg05 : |g05| ≤ w) (hg15 : |g15| ≤ w)
    (hL22p : 0 < L22) (hL22 : L22 ^ 2 = 1 - g01 ^ 2)
    (hL32 : L32 * L22 = g15 - g01 * g05)
    (hL33p : 0 < L33) (hL33 : L33 ^ 2 = 1 - g05 ^ 2 - L32 ^ 2)
    (hab : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hab0 : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 = 1)
    (e0 : |a - a0| ≤ w)
    (e1 : |(g01 * a + L22 * b) - (-1 / 2 * a0 + s1 * b0)| ≤ w)
    (e5 : |(g05 * a + L32 * b + L33 * c) - c0| ≤ w) :
    (a - a0) ^ 2 + (b - b0) ^ 2 + (c - c0) ^ 2 ≤ (13 / 2 * w) ^ 2 := by
  obtain ⟨hs1a, -⟩ := s1_bounds hs1 hs1p
  obtain ⟨hg01l', hg01u'⟩ := abs_le.1 hg01
  have hg01l : -6 / 10 ≤ g01 := by linarith
  have hg01u : g01 ≤ -4 / 10 := by linarith
  obtain ⟨hL22a, -⟩ := L22_bounds hw0 hw hg01 hL22p hL22
  have hL32b := L32_bound hw0 hg01l hg01u hg05 hg15 hL22a hL32
  obtain ⟨hL33a, hL33b, hL33c⟩ := L33_bounds hw0 hw hg05 hL32b hL33p hL33
  have hLs := L22_s1_close hw0 hs1a hg01 hg01l hg01u hL22a hs1 hL22
  have ha : |a| ≤ 1 := abs_le_one_of_sq_add hab
  have hb : |b| ≤ 1 := abs_le_one_of_sq_add (by linarith : b ^ 2 + a ^ 2 + c ^ 2 = 1)
  have ha0 : |a0| ≤ 1 := abs_le_one_of_sq_add hab0
  have hb0 : |b0| ≤ 1 := abs_le_one_of_sq_add (by linarith : b0 ^ 2 + a0 ^ 2 + c0 ^ 2 = 1)
  have hc0 : |c0| ≤ 1 := abs_le_one_of_sq_add (by linarith : c0 ^ 2 + a0 ^ 2 + b0 ^ 2 = 1)
  have db := db_bound hw0 hg01 hg01l hg01u hL22a hLs ha0 hb0 e0 e1
  have dc := dc_bound hw0 hg05 hL32b hL33a hL33b hL33c ha hb hc0 e5
  have h1 : (a - a0) ^ 2 ≤ w ^ 2 := sq_le_sq' (abs_le.1 e0).1 (abs_le.1 e0).2
  have h2 : (b - b0) ^ 2 ≤ (41 / 10 * w) ^ 2 := sq_le_sq' (abs_le.1 db).1 (abs_le.1 db).2
  have h3 : (c - c0) ^ 2 ≤ (44 / 10 * w) ^ 2 := sq_le_sq' (abs_le.1 dc).1 (abs_le.1 dc).2
  nlinarith


open scoped InnerProductSpace

lemma inner_cols (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : R3) (!₂[d, e, f] : R3) = a * d + b * e + c * f := by
  rw [inner_coord]
  simp

lemma norm_sq_cols (a b c : ℝ) : ‖(!₂[a, b, c] : R3)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [norm_sq_coord]
  simp

lemma eq_of_inner_eq (v : Fin 3 → R3) (hv : LinearIndependent ℝ v) (w₁ w₂ : R3)
    (h : ∀ i, ⟪w₁, v i⟫_ℝ = ⟪w₂, v i⟫_ℝ) : w₁ = w₂ := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
  let bv := basisOfLinearIndependentOfCardEqFinrank hv hcard
  have h0 : ∀ z : R3, ⟪w₁ - w₂, z⟫_ℝ = 0 := by
    intro z
    rw [← bv.sum_repr z, inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hb : bv i = v i := by simp [bv]
    rw [inner_smul_right, hb, inner_sub_left, h i, sub_self, mul_zero]
  have := h0 (w₁ - w₂)
  rw [inner_self_eq_zero] at this
  exact sub_eq_zero.mp this

lemma isometry_of_gram_fin3 (u v : Fin 3 → R3) (hu : LinearIndependent ℝ u)
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    LinearIndependent ℝ v ∧ ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, g (u i) = v i := by
  have hgram : Matrix.gram ℝ v = Matrix.gram ℝ u := by
    ext i j; simp [h]
  have hv : LinearIndependent ℝ v := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    rw [hgram]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hu
  refine ⟨hv, ?_⟩
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
  let bu := basisOfLinearIndependentOfCardEqFinrank hu hcard
  let bv := basisOfLinearIndependentOfCardEqFinrank hv hcard
  let f : R3 ≃ₗ[ℝ] R3 := bu.equiv bv (Equiv.refl _)
  have hf : ∀ i, f (u i) = v i := by
    intro i
    have := bu.equiv_apply (b' := bv) (e := Equiv.refl _) (i := i)
    simpa [f, bu, bv] using this
  have key : ∀ a b : R3, ⟪f a, f b⟫_ℝ = ⟪a, b⟫_ℝ := by
    intro a b
    conv_rhs => rw [← bu.sum_repr a, ← bu.sum_repr b]
    conv_lhs => rw [← bu.sum_repr a, ← bu.sum_repr b]
    simp [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hf, h,
      bu]
  exact ⟨f.isometryOfInner key, fun i => by simpa using hf i⟩


/-- The (2,2) entry of the Cholesky factor of a unit-diagonal Gram matrix. -/
noncomputable def L22 (g01 : ℝ) : ℝ := √(1 - g01 ^ 2)

/-- The (3,2) entry of the Cholesky factor. -/
noncomputable def L32 (g01 g05 g15 : ℝ) : ℝ := (g15 - g01 * g05) / L22 g01

/-- The (3,3) entry of the Cholesky factor. -/
noncomputable def L33 (g01 g05 g15 : ℝ) : ℝ := √(1 - g05 ^ 2 - L32 g01 g05 g15 ^ 2)

/-- Lower-triangular frame with the prescribed Gram matrix `[[1,g01,g05],[g01,1,g15],[g05,g15,1]]`. -/
noncomputable def frame (g01 g05 g15 : ℝ) : Fin 3 → R3 :=
  ![!₂[1, 0, 0], !₂[g01, L22 g01, 0], !₂[g05, L32 g01 g05 g15, L33 g01 g05 g15]]

lemma inner_frame0 (g01 g05 g15 : ℝ) (v : R3) : ⟪v, frame g01 g05 g15 0⟫_ℝ = v 0 := by
  simp [frame, inner_coord]

lemma inner_frame1 (g01 g05 g15 : ℝ) (v : R3) :
    ⟪v, frame g01 g05 g15 1⟫_ℝ = v 0 * g01 + v 1 * L22 g01 := by
  simp [frame, inner_coord]

lemma inner_frame2 (g01 g05 g15 : ℝ) (v : R3) :
    ⟪v, frame g01 g05 g15 2⟫_ℝ = v 0 * g05 + v 1 * L32 g01 g05 g15 + v 2 * L33 g01 g05 g15 := by
  simp [frame, inner_coord]

lemma frame_gram {g01 g05 g15 : ℝ} (h22 : 0 < L22 g01)
    (h33 : 0 ≤ 1 - g05 ^ 2 - L32 g01 g05 g15 ^ 2) (i j : Fin 3) :
    ⟪frame g01 g05 g15 i, frame g01 g05 g15 j⟫_ℝ =
      ![![1, g01, g05], ![g01, 1, g15], ![g05, g15, 1]] i j := by
  have hd : 0 < 1 - g01 ^ 2 := Real.sqrt_pos.1 h22
  have s22 : L22 g01 ^ 2 = 1 - g01 ^ 2 := Real.sq_sqrt hd.le
  have s33 : L33 g01 g05 g15 ^ 2 = 1 - g05 ^ 2 - L32 g01 g05 g15 ^ 2 := Real.sq_sqrt h33
  have m32 : L32 g01 g05 g15 * L22 g01 = g15 - g01 * g05 := div_mul_cancel₀ _ h22.ne'
  have f0 : frame g01 g05 g15 0 = !₂[1, 0, 0] := rfl
  have f1 : frame g01 g05 g15 1 = !₂[g01, L22 g01, 0] := rfl
  have f2 : frame g01 g05 g15 2 = !₂[g05, L32 g01 g05 g15, L33 g01 g05 g15] := rfl
  have e00 : ⟪frame g01 g05 g15 0, frame g01 g05 g15 0⟫_ℝ = 1 := by
    rw [f0, inner_cols]; ring
  have e01 : ⟪frame g01 g05 g15 0, frame g01 g05 g15 1⟫_ℝ = g01 := by
    rw [f0, f1, inner_cols]; ring
  have e02 : ⟪frame g01 g05 g15 0, frame g01 g05 g15 2⟫_ℝ = g05 := by
    rw [f0, f2, inner_cols]; ring
  have e11 : ⟪frame g01 g05 g15 1, frame g01 g05 g15 1⟫_ℝ = 1 := by
    rw [f1, inner_cols]; linear_combination s22
  have e12 : ⟪frame g01 g05 g15 1, frame g01 g05 g15 2⟫_ℝ = g15 := by
    rw [f1, f2, inner_cols]; linear_combination m32
  have e22 : ⟪frame g01 g05 g15 2, frame g01 g05 g15 2⟫_ℝ = 1 := by
    rw [f2, inner_cols]; linear_combination s33
  fin_cases i <;> fin_cases j
  · exact e00
  · exact e01
  · exact e02
  · exact (real_inner_comm _ _).trans e01
  · exact e11
  · exact e12
  · exact (real_inner_comm _ _).trans e02
  · exact (real_inner_comm _ _).trans e12
  · exact e22


lemma P_inner_01 : ⟪triBipyramid 0, triBipyramid 1⟫_ℝ = -1 / 2 := by
  rw [pent0, pent1, inner_cols, cos_2pi3]; ring

lemma P_inner_05 : ⟪triBipyramid 0, triBipyramid 3⟫_ℝ = 0 := by
  rw [pent0, pent5', inner_cols]; ring

lemma P_inner_15 : ⟪triBipyramid 1, triBipyramid 3⟫_ℝ = 0 := by
  rw [pent1, pent5', inner_cols]; ring

lemma P_inner_0 (v : R3) : ⟪v, triBipyramid 0⟫_ℝ = v 0 := by
  rw [pent0, inner_coord]; simp

lemma P_inner_1 (v : R3) :
    ⟪v, triBipyramid 1⟫_ℝ = -1 / 2 * v 0 + sin (2 * π / 3) * v 1 := by
  rw [pent1, inner_coord, cos_2pi3]; simp; ring

lemma P_inner_5 (v : R3) : ⟪v, triBipyramid 3⟫_ℝ = v 2 := by
  rw [pent5', inner_coord]; simp

lemma sin_2pi3_sq : sin (2 * π / 3) ^ 2 = 3 / 4 := by
  have := sin_sq_add_cos_sq (2 * π / 3)
  rw [cos_2pi3] at this
  linarith

lemma sin_2pi3_pos : 0 < sin (2 * π / 3) := by
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [pi_pos]


theorem exists_iso_close {y : Fin 5 → R3} (hy : ∀ i, ‖y i‖ = 1) {w : ℝ} (hw : w ≤ 1 / 10)
    (hG : ∀ i j, |⟪y i, y j⟫_ℝ - ⟪triBipyramid i, triBipyramid j⟫_ℝ| ≤ w) :
    ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, ‖g (y i) - triBipyramid i‖ ≤ 13 / 2 * w := by
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hG 0 0)
  obtain ⟨g01, hg01d⟩ : ∃ g, g = ⟪y 0, y 1⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨g05, hg05d⟩ : ∃ g, g = ⟪y 0, y 3⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨g15, hg15d⟩ : ∃ g, g = ⟪y 1, y 3⟫_ℝ := ⟨_, rfl⟩
  have hg01 : |g01 - (-1 / 2)| ≤ w := by
    have := hG 0 1; rw [P_inner_01, ← hg01d] at this; exact this
  have hg05 : |g05| ≤ w := by
    have := hG 0 3; rw [P_inner_05, sub_zero, ← hg05d] at this; exact this
  have hg15 : |g15| ≤ w := by
    have := hG 1 3; rw [P_inner_15, sub_zero, ← hg15d] at this; exact this
  obtain ⟨g01l, g01u⟩ := abs_le.1 hg01
  have hg01l : -6 / 10 ≤ g01 := by linarith
  have hg01u : g01 ≤ -4 / 10 := by linarith
  have hd : 0 < 1 - g01 ^ 2 := by nlinarith
  have h22 : 0 < L22 g01 := Real.sqrt_pos.2 hd
  have s22 : L22 g01 ^ 2 = 1 - g01 ^ 2 := Real.sq_sqrt hd.le
  have m32 : L32 g01 g05 g15 * L22 g01 = g15 - g01 * g05 := div_mul_cancel₀ _ h22.ne'
  obtain ⟨hL22a, -⟩ := L22_bounds hw0 hw hg01 h22 s22
  have hL32b := L32_bound hw0 hg01l hg01u hg05 hg15 hL22a m32
  have h33 : 0 < 1 - g05 ^ 2 - L32 g01 g05 g15 ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hg05
    obtain ⟨b1, b2⟩ := abs_le.1 hL32b
    nlinarith
  have hL33p : 0 < L33 g01 g05 g15 := Real.sqrt_pos.2 h33
  have s33 : L33 g01 g05 g15 ^ 2 = 1 - g05 ^ 2 - L32 g01 g05 g15 ^ 2 := Real.sq_sqrt h33.le
  -- Gram matrix of the reference triple
  have e00 : ⟪y 0, y 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy 0]; norm_num
  have e11 : ⟪y 1, y 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy 1]; norm_num
  have e55 : ⟪y 3, y 3⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy 3]; norm_num
  let u : Fin 3 → R3 := ![y 0, y 1, y 3]
  have hu_gram : ∀ i j, ⟪u i, u j⟫_ℝ = ![![1, g01, g05], ![g01, 1, g15], ![g05, g15, 1]] i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact hg01d.symm
    · exact hg05d.symm
    · exact (real_inner_comm _ _).trans hg01d.symm
    · exact e11
    · exact hg15d.symm
    · exact (real_inner_comm _ _).trans hg05d.symm
    · exact (real_inner_comm _ _).trans hg15d.symm
    · exact e55
  have hgram : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪frame g01 g05 g15 i, frame g01 g05 g15 j⟫_ℝ := by
    intro i j
    rw [hu_gram, frame_gram h22 h33.le]
  have hli : LinearIndependent ℝ u := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    have hG3 : Matrix.gram ℝ u = !![1, g01, g05; g01, 1, g15; g05, g15, 1] := by
      ext i j
      rw [Matrix.gram_apply, hu_gram]
      fin_cases i <;> fin_cases j <;> rfl
    have hdet : Matrix.det (!![1, g01, g05; g01, 1, g15; g05, g15, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        = L22 g01 ^ 2 * L33 g01 g05 g15 ^ 2 := by
      rw [Matrix.det_fin_three]
      simp
      linear_combination (-(L22 g01) ^ 2) * s33 + (-(1 - g05 ^ 2)) * s22
        + (L32 g01 g05 g15 * L22 g01 + g15 - g01 * g05) * m32
    rw [hG3, hdet]
    positivity
  obtain ⟨-, g, hg⟩ := isometry_of_gram_fin3 u (frame g01 g05 g15) hli hgram
  refine ⟨g, fun j => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : R3, v = g (y j) := ⟨_, rfl⟩
  have hvn : ‖v‖ = 1 := by rw [hv, g.norm_map, hy]
  have hin : ∀ k : Fin 3, ⟪v, frame g01 g05 g15 k⟫_ℝ = ⟪y j, u k⟫_ℝ := by
    intro k
    rw [← hg k, hv, g.inner_map_map]
  have d0 : v 0 = ⟪y j, y 0⟫_ℝ := by
    have := hin 0; rw [inner_frame0] at this; exact this
  have d1 : v 0 * g01 + v 1 * L22 g01 = ⟪y j, y 1⟫_ℝ := by
    have := hin 1; rw [inner_frame1] at this; exact this
  have d5 : v 0 * g05 + v 1 * L32 g01 g05 g15 + v 2 * L33 g01 g05 g15 = ⟪y j, y 3⟫_ℝ := by
    have := hin 2; rw [inner_frame2] at this; exact this
  have e0 : |v 0 - triBipyramid j 0| ≤ w := by
    have := hG j 0; rwa [← d0, P_inner_0] at this
  have e1 : |(g01 * v 0 + L22 g01 * v 1)
      - (-1 / 2 * triBipyramid j 0 + sin (2 * π / 3) * triBipyramid j 1)| ≤ w := by
    have := hG j 1; rw [← d1, P_inner_1] at this
    have h : g01 * v 0 + L22 g01 * v 1 = v 0 * g01 + v 1 * L22 g01 := by ring
    rwa [h]
  have e5 : |(g05 * v 0 + L32 g01 g05 g15 * v 1 + L33 g01 g05 g15 * v 2)
      - triBipyramid j 2| ≤ w := by
    have := hG j 3; rw [← d5, P_inner_5] at this
    have h : g05 * v 0 + L32 g01 g05 g15 * v 1 + L33 g01 g05 g15 * v 2
        = v 0 * g05 + v 1 * L32 g01 g05 g15 + v 2 * L33 g01 g05 g15 := by ring
    rwa [h]
  have hab : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← norm_sq_coord, hvn]; norm_num
  have hab0 : triBipyramid j 0 ^ 2 + triBipyramid j 1 ^ 2 + triBipyramid j 2 ^ 2 = 1 := by
    rw [← norm_sq_coord, tri_norm]; norm_num
  have key := core_bound hw0 hw sin_2pi3_sq sin_2pi3_pos hg01 hg05 hg15 h22 s22 m32
    hL33p s33 hab hab0 e0 e1 e5
  have hsq : ‖v - triBipyramid j‖ ^ 2 = (v 0 - triBipyramid j 0) ^ 2
      + (v 1 - triBipyramid j 1) ^ 2 + (v 2 - triBipyramid j 2) ^ 2 := by
    rw [norm_sq_coord]; simp
  rw [← hv]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hsq]; exact key

/-- Relabelled version: Gram-closeness to `P ∘ σ` gives an isometry carrying `y i` near `P (σ i)`. -/
theorem exists_iso_close_perm {y : Fin 5 → R3} (hy : ∀ i, ‖y i‖ = 1) {w : ℝ} (hw : w ≤ 1 / 10)
    (σ : Equiv.Perm (Fin 5))
    (hG : ∀ i j, |⟪y i, y j⟫_ℝ - ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ| ≤ w) :
    ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, ‖g (y i) - triBipyramid (σ i)‖ ≤ 13 / 2 * w := by
  obtain ⟨g, hg⟩ := exists_iso_close (y := fun a => y (σ.symm a)) (fun a => hy _) hw
    (fun a b => by simpa using hG (σ.symm a) (σ.symm b))
  exact ⟨g, fun i => by simpa using hg (σ i)⟩

/-- Chart reduction: a unit configuration whose Gram matrix is `w`-close (entrywise) to that of
`P ∘ σ` is, after an orthogonal map and a relabelling (which preserve the energy), within
`(13/2) w` of `P` in every vector. -/
theorem exists_chart {x : Fin 5 → R3} (hx : x ∈ SphereConfig 5) {w : ℝ} (hw : w ≤ 1 / 10)
    (σ : Equiv.Perm (Fin 5))
    (hG : ∀ i j, |⟪x i, x j⟫_ℝ - ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ| ≤ w) :
    ∃ y : Fin 5 → R3, y ∈ SphereConfig 5 ∧ coulombEnergy y = coulombEnergy x ∧
      ∀ i, ‖y i - triBipyramid i‖ ≤ 13 / 2 * w := by
  obtain ⟨g, hg⟩ := exists_iso_close_perm hx.1 hw σ hG
  refine ⟨fun a => g (x (σ.symm a)), sphereConfig_comp g σ.symm hx, ?_, fun a => ?_⟩
  · rw [coulombEnergy_comp_isometry g (fun a => x (σ.symm a)), coulombEnergy_comp_perm σ.symm x]
  · simpa using hg (σ.symm a)

/-- Converse: vector-closeness to `P` gives entrywise Gram-closeness (constant `2`). -/
lemma gram_close_of_vec_close {y : Fin 5 → R3} (hy : ∀ i, ‖y i‖ = 1) {d : ℝ}
    (h : ∀ i, ‖y i - triBipyramid i‖ ≤ d) (i j : Fin 5) :
    |⟪y i, y j⟫_ℝ - ⟪triBipyramid i, triBipyramid j⟫_ℝ| ≤ 2 * d := by
  have e : ⟪y i, y j⟫_ℝ - ⟪triBipyramid i, triBipyramid j⟫_ℝ
      = ⟪y i - triBipyramid i, y j⟫_ℝ + ⟪triBipyramid i, y j - triBipyramid j⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  calc |⟪y i - triBipyramid i, y j⟫_ℝ + ⟪triBipyramid i, y j - triBipyramid j⟫_ℝ|
      ≤ |⟪y i - triBipyramid i, y j⟫_ℝ| + |⟪triBipyramid i, y j - triBipyramid j⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ ‖y i - triBipyramid i‖ * ‖y j‖ + ‖triBipyramid i‖ * ‖y j - triBipyramid j‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ d * 1 + 1 * d := by
        rw [hy j, tri_norm i]
        gcongr
        · exact h i
        · exact h j
    _ = 2 * d := by ring

end GV


end ThomsonN5
