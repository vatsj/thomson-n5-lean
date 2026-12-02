import Mathlib

/-!
# Thomson problem for N = 5

Minimise the Coulomb energy `E(x) = ∑_{i<j} 1 / ‖x i - x j‖` over configurations of `N` pairwise
distinct points on the unit sphere `S² ⊂ ℝ³`.

* `N = 5`: the unique minimiser (up to `O(3)` and relabelling) is the triangular bipyramid,
  with `E = 1/2 + 3√2 + √3 = 6.474691494…`.
-/

open Real

namespace ThomsonN5

/-- Euclidean 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `n` pairwise distinct points on the unit sphere of `ℝ³`.
Injectivity is essential: with `1 / 0 = 0` in Lean, coincident points would otherwise be free. -/
def SphereConfig (n : ℕ) : Set (Fin n → R3) :=
  {x | (∀ i, ‖x i‖ = 1) ∧ Function.Injective x}

/-- Coulomb (Riesz `s = 1`) energy `∑_{i<j} 1 / ‖x i - x j‖`. -/
noncomputable def coulombEnergy {n : ℕ} (x : Fin n → R3) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹

/-- The point with cylindrical coordinates `(ρ, θ, h)`. -/
noncomputable def cyl (ρ θ h : ℝ) : R3 := !₂[ρ * cos θ, ρ * sin θ, h]

/-- The triangular bipyramid: indices `0..2` are the equatorial triangle
(angles `2πk/3`), index `3` is the north pole and index `4` the south pole. -/
noncomputable def triBipyramid : Fin 5 → R3 := fun i =>
  if (i : ℕ) < 3 then cyl 1 (2 * π * (i : ℕ) / 3) 0
  else if (i : ℕ) = 3 then cyl 0 0 1
  else cyl 0 0 (-1)

/-! ## Auxiliary facts (already proved; they show the definitions are well-posed) -/


lemma norm_sq_cyl_sub (ρ θ h ρ' θ' h' : ℝ) :
    ‖cyl ρ θ h - cyl ρ' θ' h'‖ ^ 2 = ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * cos (θ - θ') + (h - h') ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [cyl, Fin.sum_univ_three, cos_sub]
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ']

lemma norm_sq_cyl (ρ θ h : ℝ) : ‖cyl ρ θ h‖ ^ 2 = ρ ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [cyl, Fin.sum_univ_three, mul_pow]
  nlinarith [sin_sq_add_cos_sq θ]

lemma int_eq_zero_of_cos_eq_one (m : ℕ) (hm : 0 < m) (d : ℤ) (hd : |d| < m)
    (h : cos (2 * π * d / m) = 1) : d = 0 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (n : ℝ) * m = d := by
    field_simp at hn
    nlinarith [Real.pi_pos]
  have h2 : n * (m : ℤ) = d := by exact_mod_cast h1
  have hm2 : (0 : ℤ) < m := by exact_mod_cast hm
  rw [abs_lt] at hd
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · nlinarith
  · subst hn0; simpa using h2.symm
  · nlinarith

lemma cos_sub_eq_one_of_cyl_eq {ρ θ θ' h : ℝ} (hρ : 0 < ρ)
    (H : cyl ρ θ h = cyl ρ θ' h) : cos (θ - θ') = 1 := by
  have := norm_sq_cyl_sub ρ θ h ρ θ' h
  rw [H, sub_self, norm_zero] at this
  have hρ2 : 0 < ρ ^ 2 := by positivity
  nlinarith


lemma tri_angle_inj {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (H : cos (2 * π * (i : ℕ) / 3 - 2 * π * (j : ℕ) / 3) = 1) : i = j := by
  have := int_eq_zero_of_cos_eq_one 3 (by norm_num) ((i : ℤ) - j) (by rw [abs_lt]; constructor <;> omega)
    (by convert H using 2; push_cast; ring)
  omega

lemma tri_of_lt {i : Fin 5} (hi : (i : ℕ) < 3) :
    triBipyramid i = cyl 1 (2 * π * (i : ℕ) / 3) 0 := by
  simp [triBipyramid, hi]

lemma tri_three : triBipyramid 3 = cyl 0 0 1 := by simp [triBipyramid]
lemma tri_four : triBipyramid 4 = cyl 0 0 (-1) := by simp [triBipyramid]

lemma tri_cases (i : Fin 5) : (i : ℕ) < 3 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

theorem triBipyramid_injective : Function.Injective triBipyramid := by
  intro i j hij
  have h2 := congrArg (fun v : R3 => v 2) hij
  rcases tri_cases i with hi | rfl | rfl <;> rcases tri_cases j with hj | rfl | rfl
  · rw [tri_of_lt hi, tri_of_lt hj] at hij
    exact Fin.ext (tri_angle_inj hi hj (cos_sub_eq_one_of_cyl_eq one_pos hij))
  · simp [tri_of_lt hi, tri_three, cyl] at h2
  · simp [tri_of_lt hi, tri_four, cyl] at h2
  · simp [tri_of_lt hj, tri_three, cyl] at h2
  · rfl
  · simp [tri_three, tri_four, cyl] at h2; norm_num at h2
  · simp [tri_of_lt hj, tri_four, cyl] at h2
  · simp [tri_three, tri_four, cyl] at h2; norm_num at h2
  · rfl

/-- The triangular bipyramid is an admissible configuration. -/
theorem triBipyramid_mem : triBipyramid ∈ SphereConfig 5 := by
  refine ⟨fun i => ?_, triBipyramid_injective⟩
  have : ‖triBipyramid i‖ ^ 2 = 1 := by
    rcases tri_cases i with hi | rfl | rfl
    · rw [tri_of_lt hi, norm_sq_cyl]; norm_num
    · rw [tri_three, norm_sq_cyl]; norm_num
    · rw [tri_four, norm_sq_cyl]; norm_num
  nlinarith [norm_nonneg (triBipyramid i)]

lemma coulombEnergy_five (x : Fin 5 → R3) : coulombEnergy x =
    ‖x 0 - x 1‖⁻¹ + ‖x 0 - x 2‖⁻¹ + ‖x 0 - x 3‖⁻¹ + ‖x 0 - x 4‖⁻¹
    + ‖x 1 - x 2‖⁻¹ + ‖x 1 - x 3‖⁻¹ + ‖x 1 - x 4‖⁻¹
    + ‖x 2 - x 3‖⁻¹ + ‖x 2 - x 4‖⁻¹ + ‖x 3 - x 4‖⁻¹ := by
  have hI : ∀ i : Fin 5, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹ =
      ∑ j, if i < j then ‖x i - x j‖⁻¹ else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  simp only [coulombEnergy, hI, Fin.sum_univ_five]
  simp
  ring

lemma norm_eq_of_sq_eq {v : R3} {c : ℝ} (hc : 0 ≤ c) (h : ‖v‖ ^ 2 = c ^ 2) : ‖v‖ = c :=
  (sq_eq_sq₀ (norm_nonneg v) hc).1 h

lemma ring_dist (a b : ℝ) :
    ‖cyl 1 a 0 - cyl 1 b 0‖ ^ 2 = (2 * sin ((a - b) / 2)) ^ 2 := by
  rw [norm_sq_cyl_sub]
  have h1 : cos (a - b) = 1 - 2 * sin ((a - b) / 2) ^ 2 := by
    have := cos_two_mul ((a - b) / 2)
    have h2 := sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at this
    rw [this]; nlinarith
  rw [h1]; ring
lemma tri_dist_tri {i j : Fin 5} (hi : (i : ℕ) < 3) (hj : (j : ℕ) < 3) (hij : i < j) :
    ‖triBipyramid i - triBipyramid j‖ = 2 * sin (π * (((j : ℕ) : ℝ) - (i : ℕ)) / 3) := by
  have hij' : (i : ℕ) < (j : ℕ) := hij
  rw [tri_of_lt hi, tri_of_lt hj]
  apply norm_eq_of_sq_eq
  · have : 0 < sin (π * (((j : ℕ) : ℝ) - (i : ℕ)) / 3) := by
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < ((j : ℕ) : ℝ) - (i : ℕ) := by
          rw [sub_pos]; exact_mod_cast hij'
        positivity
      · have : (((j : ℕ) : ℝ) - (i : ℕ)) < 3 := by
          have : (j : ℕ) < 3 := hj
          have : (((j : ℕ) : ℝ)) < 3 := by exact_mod_cast this
          have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
          linarith
        nlinarith [Real.pi_pos]
    linarith
  · rw [ring_dist]
    have : sin ((2 * π * ((i : ℕ) : ℝ) / 3 - 2 * π * ((j : ℕ) : ℝ) / 3) / 2)
        = - sin (π * (((j : ℕ) : ℝ) - (i : ℕ)) / 3) := by
      rw [← sin_neg]; congr 1; ring
    rw [this]; ring

lemma tri_dist_north {i : Fin 5} (hi : (i : ℕ) < 3) :
    ‖triBipyramid i - triBipyramid 3‖ = √2 := by
  rw [tri_of_lt hi, tri_three]
  apply norm_eq_of_sq_eq (Real.sqrt_nonneg _)
  rw [norm_sq_cyl_sub, Real.sq_sqrt (by norm_num)]; norm_num

lemma tri_dist_south {i : Fin 5} (hi : (i : ℕ) < 3) :
    ‖triBipyramid i - triBipyramid 4‖ = √2 := by
  rw [tri_of_lt hi, tri_four]
  apply norm_eq_of_sq_eq (Real.sqrt_nonneg _)
  rw [norm_sq_cyl_sub, Real.sq_sqrt (by norm_num)]; norm_num

lemma tri_dist_poles : ‖triBipyramid 3 - triBipyramid 4‖ = 2 := by
  rw [tri_three, tri_four]
  apply norm_eq_of_sq_eq (by norm_num)
  rw [norm_sq_cyl_sub]; norm_num

/-- Closed form of the triangular bipyramid energy (`≈ 6.474691495`). -/
theorem triBipyramid_energy :
    coulombEnergy triBipyramid = 1 / 2 + 3 * √2 + √3 := by
  have hs1 : sin (π / 3) = √3 / 2 := Real.sin_pi_div_three
  have hs2 : sin (2 * π / 3) = √3 / 2 := by
    rw [← sin_pi_sub, ← Real.sin_pi_div_three]; congr 1; ring
  have d01 : ‖triBipyramid 0 - triBipyramid 1‖ = √3 := by
    rw [tri_dist_tri (by decide) (by decide) (by decide)]; norm_num; linarith
  have d12 : ‖triBipyramid 1 - triBipyramid 2‖ = √3 := by
    rw [tri_dist_tri (by decide) (by decide) (by decide)]; norm_num; linarith
  have d02 : ‖triBipyramid 0 - triBipyramid 2‖ = √3 := by
    rw [tri_dist_tri (by decide) (by decide) (by decide)]; norm_num
    rw [show π * 2 / 3 = 2 * π / 3 by ring]; linarith
  rw [coulombEnergy_five, d01, d12, d02,
    tri_dist_north (i := 0) (by decide), tri_dist_north (i := 1) (by decide),
    tri_dist_north (i := 2) (by decide), tri_dist_south (i := 0) (by decide),
    tri_dist_south (i := 1) (by decide), tri_dist_south (i := 2) (by decide),
    tri_dist_poles]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : (0 : ℝ) < √3 := by positivity
  have h2' : (√2)⁻¹ = √2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have h3' : (√3)⁻¹ = √3 / 3 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h2', h3']
  ring


/-! ## Challenge statements (to be proved) -/

/-- **Main target (Thomson, N = 5).** The triangular bipyramid minimises the Coulomb
energy among all configurations of 5 distinct points on the unit sphere. -/
theorem thomson_five :
    ∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x := by
  sorry

/-- **Uniqueness (N = 5).** Any minimiser is the triangular bipyramid up to an orthogonal
transformation of `ℝ³` and a relabelling of the points. -/
theorem thomson_five_unique :
    ∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i)) := by
  sorry

end ThomsonN5
