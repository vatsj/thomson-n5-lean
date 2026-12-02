import ThomsonN5.Statement

/-! Base facts. Generic part verbatim from the N = 7 package (Solution.lean lines 312-407);
the Gram values are those of the triangular bipyramid. -/

open Real

namespace ThomsonN5

namespace Base

open Finset

/-- The pair potential as a function of the inner product `t = ⟪x, y⟫` of two unit vectors:
`‖x - y‖⁻¹ = phi t`. -/
noncomputable def phi (t : ℝ) : ℝ := (√(2 - 2 * t))⁻¹

lemma norm_sub_sq_of_unit {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
  rw [norm_sub_sq_real, hx, hy]; ring

lemma norm_sub_inv_eq_phi {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖⁻¹ = phi (inner ℝ x y) := by
  unfold phi
  rw [← norm_sub_sq_of_unit hx hy, Real.sqrt_sq (norm_nonneg _)]

lemma inner_le_one_of_unit {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : inner ℝ x y ≤ 1 := by
  have := real_inner_le_norm x y
  simpa [hx, hy] using this

lemma neg_one_le_inner_of_unit {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ inner ℝ x y := by
  have := abs_real_inner_le_norm x y
  rw [hx, hy, mul_one] at this
  exact (abs_le.1 this).1

lemma inner_lt_one_of_ne {x y : R3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    inner ℝ x y < 1 := by
  have h := norm_sub_sq_of_unit hx hy
  have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

/-- For unit vectors the energy is a sum of `phi` of the pairwise inner products. -/
lemma coulombEnergy_eq_sum_phi {n : ℕ} {x : Fin n → R3} (hx : ∀ i, ‖x i‖ = 1) :
    coulombEnergy x = ∑ i, ∑ j ∈ Finset.Ioi i, phi (inner ℝ (x i) (x j)) := by
  unfold coulombEnergy
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    norm_sub_inv_eq_phi (hx i) (hx j)

/-! ### Invariance -/

lemma coulombEnergy_comp_isometry {n : ℕ} (g : R3 ≃ₗᵢ[ℝ] R3) (x : Fin n → R3) :
    coulombEnergy (fun i => g (x i)) = coulombEnergy x := by
  unfold coulombEnergy
  simp only [← map_sub, LinearIsometryEquiv.norm_map]

lemma two_mul_sum_Ioi {n : ℕ} (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ i, ∑ j, if i = j then 0 else F i j := by
  have h1 : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j = ∑ j, if i < j then F i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  have h2 : ∀ i j : Fin n, (if i = j then 0 else F i j) =
      (if i < j then F i j else 0) + (if j < i then F j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h, hF i j]
  simp only [h1, h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then F j i else 0)]
  ring

lemma coulombEnergy_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → R3) :
    coulombEnergy (fun i => x (σ i)) = coulombEnergy x := by
  have key : ∀ y : Fin n → R3, 2 * coulombEnergy y =
      ∑ i, ∑ j, if i = j then 0 else ‖y i - y j‖⁻¹ := by
    intro y
    exact two_mul_sum_Ioi (fun i j => ‖y i - y j‖⁻¹) (fun i j => by rw [norm_sub_rev])
  have h := key (fun i => x (σ i))
  have h' := key x
  have : 2 * coulombEnergy (fun i => x (σ i)) = 2 * coulombEnergy x := by
    rw [h, h']
    calc ∑ i, ∑ j, (if i = j then (0 : ℝ) else ‖x (σ i) - x (σ j)‖⁻¹)
        = ∑ i, ∑ j, (if σ i = σ j then (0 : ℝ) else ‖x (σ i) - x (σ j)‖⁻¹) := by
          simp only [σ.apply_eq_iff_eq]
      _ = ∑ i, ∑ j, (if σ i = j then (0 : ℝ) else ‖x (σ i) - x j‖⁻¹) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Equiv.sum_comp σ (fun j => if σ i = j then (0 : ℝ) else ‖x (σ i) - x j‖⁻¹)
      _ = ∑ i, ∑ j, (if i = j then (0 : ℝ) else ‖x i - x j‖⁻¹) :=
          Equiv.sum_comp σ (fun i => ∑ j, if i = j then (0 : ℝ) else ‖x i - x j‖⁻¹)
  linarith


lemma sphereConfig_comp {n : ℕ} (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin n)) {x : Fin n → R3}
    (hx : x ∈ SphereConfig n) : (fun i => g (x (σ i))) ∈ SphereConfig n := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]; exact hx.1 _
  · intro i j hij
    exact σ.injective (hx.2 (g.injective hij))

/-! ### Gram values of the triangular bipyramid -/

lemma inner_cyl (ρ θ h ρ' θ' h' : ℝ) :
    inner ℝ (cyl ρ θ h) (cyl ρ' θ' h') = ρ * ρ' * cos (θ - θ') + h * h' := by
  simp only [cyl, PiLp.inner_apply, Fin.sum_univ_three, cos_sub]
  simp
  ring

lemma cos_2pi3 : cos (2 * π / 3) = -1 / 2 := by
  have h : cos (2 * π / 3) = - cos (π / 3) := by
    rw [← cos_pi_sub]; congr 1; ring
  rw [h, cos_pi_div_three]; ring

lemma cos_third (m : ℤ) (h3 : ¬ (3 : ℤ) ∣ m) : cos (2 * π * m / 3) = -1 / 2 := by
  have hr : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hm : (m : ℝ) = ((m % 3 : ℤ) : ℝ) + 3 * ((m / 3 : ℤ) : ℝ) := by
    have : m = m % 3 + 3 * (m / 3) := by omega
    exact_mod_cast this
  have e : cos (2 * π * m / 3) = cos (2 * π * ((m % 3 : ℤ) : ℝ) / 3) := by
    rw [← Real.cos_add_int_mul_two_pi (2 * π * ((m % 3 : ℤ) : ℝ) / 3) (m / 3)]
    congr 1
    rw [hm]; ring
  rw [e]
  rcases hr with h | h <;> rw [h]
  · push_cast; rw [mul_one]; exact cos_2pi3
  · push_cast
    have : cos (2 * π * 2 / 3) = cos (2 * π / 3) := by
      rw [← cos_neg (2 * π / 3), ← cos_add_two_pi (-(2 * π / 3))]; congr 1; ring
    rw [this, cos_2pi3]

lemma tri_inner_tri {i j : Fin 5} (hi : (i : ℕ) < 3) (hj : (j : ℕ) < 3) (hij : i ≠ j) :
    inner ℝ (triBipyramid i) (triBipyramid j) = -1 / 2 := by
  rw [tri_of_lt hi, tri_of_lt hj, inner_cyl]
  have hne : ¬ (3 : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    omega
  have := cos_third (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) hne
  have e : (2 * π * ((i : ℕ) : ℝ) / 3 - 2 * π * ((j : ℕ) : ℝ) / 3)
      = 2 * π * ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) / 3 := by
    push_cast; ring
  rw [e]
  simpa using this

lemma tri_inner_north {i : Fin 5} (hi : (i : ℕ) < 3) :
    inner ℝ (triBipyramid i) (triBipyramid 3) = 0 := by
  rw [tri_of_lt hi, tri_three, inner_cyl]; simp

lemma tri_inner_south {i : Fin 5} (hi : (i : ℕ) < 3) :
    inner ℝ (triBipyramid i) (triBipyramid 4) = 0 := by
  rw [tri_of_lt hi, tri_four, inner_cyl]; simp

lemma tri_inner_poles : inner ℝ (triBipyramid 3) (triBipyramid 4) = -1 := by
  rw [tri_three, tri_four, inner_cyl]; simp

/-- The nodes: the possible inner products of distinct points of the bipyramid. -/
def IsNode (t : ℝ) : Prop := t = -1 ∨ t = 0 ∨ t = -1 / 2

lemma tri_inner_isNode (i j : Fin 5) (hij : i ≠ j) :
    IsNode (inner ℝ (triBipyramid i) (triBipyramid j)) := by
  rcases tri_cases i with hi | rfl | rfl <;> rcases tri_cases j with hj | rfl | rfl
  · exact Or.inr (Or.inr (tri_inner_tri hi hj hij))
  · exact Or.inr (Or.inl (tri_inner_north hi))
  · exact Or.inr (Or.inl (tri_inner_south hi))
  · rw [real_inner_comm]; exact Or.inr (Or.inl (tri_inner_north hj))
  · exact absurd rfl hij
  · exact Or.inl tri_inner_poles
  · rw [real_inner_comm]; exact Or.inr (Or.inl (tri_inner_south hj))
  · rw [real_inner_comm]; exact Or.inl tri_inner_poles
  · exact absurd rfl hij

lemma tri_norm (i : Fin 5) : ‖triBipyramid i‖ = 1 := triBipyramid_mem.1 i

/-- If `H` agrees with `phi` at the nodes, then `∑_{i<j} H ⟪P i, P j⟫` is the energy of `P`. -/
lemma tri_sum_eq (H : ℝ → ℝ) (hH : ∀ t, IsNode t → H t = phi t) :
    ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, H (inner ℝ (triBipyramid i) (triBipyramid j))
      = coulombEnergy triBipyramid := by
  rw [coulombEnergy_eq_sum_phi tri_norm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact hH _ (tri_inner_isNode i j (Finset.mem_Ioi.1 hj).ne)

end Base

end ThomsonN5
