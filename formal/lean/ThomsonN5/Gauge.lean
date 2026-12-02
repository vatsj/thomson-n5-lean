import ThomsonN5.P3ext

/-! Ported verbatim from the N = 7 package (Solution.lean lines 4703-4881); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN GAUGE -/

/-! ## G: gauge (Procrustes) lemma `exists_gauge` (agent7) -/


namespace Reg

open scoped RealInnerProductSpace

/-- Rotation by the angle `(c, s)` (`c² + s² = 1`) in the plane spanned by orthonormal `u, v`. -/
noncomputable def planeRot (u v : R3) (c s : ℝ) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3
    + (c - 1) • ((innerSL ℝ u).smulRight u + (innerSL ℝ v).smulRight v)
    + s • ((innerSL ℝ u).smulRight v - (innerSL ℝ v).smulRight u)

lemma planeRot_apply (u v : R3) (c s : ℝ) (w : R3) :
    planeRot u v c s w = w + ((c - 1) * ⟪u, w⟫ - s * ⟪v, w⟫) • u
      + ((c - 1) * ⟪v, w⟫ + s * ⟪u, w⟫) • v := by
  simp [planeRot]
  module

lemma norm_planeRot (u v : R3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (w : R3) : ‖planeRot u v c s w‖ = ‖w‖ := by
  rw [planeRot_apply]
  set p := (c - 1) * ⟪u, w⟫ - s * ⟪v, w⟫ with hp
  set q := (c - 1) * ⟪v, w⟫ + s * ⟪u, w⟫ with hq
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hv2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have h1 : ‖w + p • u + q • v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu2, hv2, huv, hvu]
    rw [real_inner_comm u w, real_inner_comm v w]
    have h2 : p ^ 2 + q ^ 2 = ((c - 1) ^ 2 + s ^ 2) * (⟪u, w⟫ ^ 2 + ⟪v, w⟫ ^ 2) := by
      rw [hp, hq]; ring
    have h3 : p * ⟪u, w⟫ + q * ⟪v, w⟫ = (c - 1) * (⟪u, w⟫ ^ 2 + ⟪v, w⟫ ^ 2) := by
      rw [hp, hq]; ring
    nlinarith [h2, h3]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The linear isometries of `ℝ³`, as a subset of the continuous linear maps. -/
def IsoSet : Set (R3 →L[ℝ] R3) := {A | ∀ x, ‖A x‖ = ‖x‖}

lemma isoSet_isClosed : IsClosed IsoSet := by
  have : IsoSet = ⋂ x : R3, {A : R3 →L[ℝ] R3 | ‖A x‖ = ‖x‖} := by
    ext A; simp [IsoSet]
  rw [this]
  refine isClosed_iInter fun x => ?_
  exact isClosed_eq ((ContinuousLinearMap.apply ℝ R3 x).continuous.norm) continuous_const

lemma isoSet_isBounded : Bornology.IsBounded IsoSet := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
  rw [mem_closedBall_zero_iff]
  exact A.opNorm_le_bound zero_le_one fun x => by simp [hA x]

lemma isoSet_isCompact : IsCompact IsoSet :=
  Metric.isCompact_of_isClosed_isBounded isoSet_isClosed isoSet_isBounded

lemma id_mem_isoSet : ContinuousLinearMap.id ℝ R3 ∈ IsoSet := fun _ => rfl

/-- Procrustes score `A ↦ ∑ᵢ ⟪P i, A (y i)⟫`. -/
noncomputable def procScore {n : ℕ} (P y : Fin n → R3) (A : R3 →L[ℝ] R3) : ℝ :=
  ∑ i, ⟪P i, A (y i)⟫

lemma procScore_continuous {n : ℕ} (P y : Fin n → R3) : Continuous (procScore P y) := by
  unfold procScore
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.inner (ContinuousLinearMap.apply ℝ R3 (y i)).continuous

lemma exists_max_score {n : ℕ} (P y : Fin n → R3) :
    ∃ A ∈ IsoSet, ∀ B ∈ IsoSet, procScore P y B ≤ procScore P y A := by
  obtain ⟨A, hA, hmax⟩ := isoSet_isCompact.exists_isMaxOn ⟨_, id_mem_isoSet⟩
    (procScore_continuous P y).continuousOn
  exact ⟨A, hA, fun B hB => hmax hB⟩

/-- If `t β ≤ t² α` for all `t` then `β = 0`. -/
lemma eq_zero_of_mul_le_sq_mul {α β : ℝ} (h : ∀ t : ℝ, t * β ≤ t ^ 2 * α) : β = 0 := by
  set d := 1 + |α| with hd
  have hd0 : 0 < d := by positivity
  set t := β / d with ht
  have htd : t * d = β := by rw [ht]; field_simp
  have h1 := h t
  rw [← htd] at h1
  have h2 : t ^ 2 * (d - α) ≤ 0 := by nlinarith
  have h3 : 1 ≤ d - α := by have := le_abs_self α; linarith
  have h4 : t ^ 2 ≤ 0 := by nlinarith [sq_nonneg t]
  have h5 : t = 0 := by nlinarith [sq_nonneg t]
  rw [← htd, h5, zero_mul]

lemma comp_planeRot_mem {A : R3 →L[ℝ] R3} (hA : A ∈ IsoSet) (u v : R3) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (planeRot u v c s).comp A ∈ IsoSet := fun x => by
  rw [ContinuousLinearMap.comp_apply, norm_planeRot u v hu hv huv c s hcs, hA x]

/-- First-order condition of the Procrustes maximiser: for every orthonormal pair `u, v`,
`∑ᵢ (⟪u, A yᵢ⟫ ⟪Pᵢ, v⟫ - ⟪v, A yᵢ⟫ ⟪Pᵢ, u⟫) = 0`. -/
lemma max_score_stationary {n : ℕ} (P y : Fin n → R3) {A : R3 →L[ℝ] R3} (hA : A ∈ IsoSet)
    (hmax : ∀ B ∈ IsoSet, procScore P y B ≤ procScore P y A) (u v : R3) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∑ i, (⟪u, A (y i)⟫ * ⟪P i, v⟫ - ⟪v, A (y i)⟫ * ⟪P i, u⟫) = 0 := by
  set α := ∑ i, (⟪u, A (y i)⟫ * ⟪P i, u⟫ + ⟪v, A (y i)⟫ * ⟪P i, v⟫) with hα
  set β := ∑ i, (⟪u, A (y i)⟫ * ⟪P i, v⟫ - ⟪v, A (y i)⟫ * ⟪P i, u⟫) with hβ
  refine eq_zero_of_mul_le_sq_mul (α := α) fun t => ?_
  have hd : 0 < 1 + t ^ 2 := by positivity
  set c := (1 - t ^ 2) / (1 + t ^ 2) with hc
  set s := 2 * t / (1 + t ^ 2) with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs]; field_simp; ring
  have h1 := hmax _ (comp_planeRot_mem hA u v hu hv huv c s hcs)
  have h2 : procScore P y ((planeRot u v c s).comp A) = procScore P y A + (c - 1) * α + s * β := by
    unfold procScore
    simp only [ContinuousLinearMap.comp_apply, planeRot_apply, inner_add_right, real_inner_smul_right,
      hα, hβ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2] at h1
  have h3 : (c - 1) * α + s * β ≤ 0 := by linarith
  have h4 : c - 1 = -(2 * t ^ 2) / (1 + t ^ 2) := by rw [hc]; field_simp; ring
  rw [h4, hs] at h3
  have h5 : (-(2 * t ^ 2) / (1 + t ^ 2)) * α + (2 * t / (1 + t ^ 2)) * β
      = 2 / (1 + t ^ 2) * (t * β - t ^ 2 * α) := by ring
  rw [h5] at h3
  have h6 : 0 < 2 / (1 + t ^ 2) := by positivity
  nlinarith

/-- A linear isometry (as a continuous linear map) upgraded to an isometry equivalence. -/
noncomputable def isoOfMem (A : R3 →L[ℝ] R3) (hA : A ∈ IsoSet) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometry.toLinearIsometryEquiv { toLinearMap := A.toLinearMap, norm_map' := hA } rfl

lemma isoOfMem_apply (A : R3 →L[ℝ] R3) (hA : A ∈ IsoSet) (x : R3) : isoOfMem A hA x = A x := rfl

/-- **Gauge (Procrustes) lemma.**  For any two `n`-tuples `P, y` of points of `ℝ³` there is a
linear isometry `g` of `ℝ³` such that the `3 × 3` matrix `∑ᵢ Pᵢ ⊗ g(yᵢ)` is symmetric, and `g y` is
no farther from `P` (in the sum of squared distances) than `y` itself. -/
theorem exists_gauge {n : ℕ} (P y : Fin n → R3) :
    ∃ g : R3 ≃ₗᵢ[ℝ] R3,
      (∀ a b : Fin 3, ∑ i, P i a * g (y i) b = ∑ i, P i b * g (y i) a) ∧
      ∑ i, ‖g (y i) - P i‖ ^ 2 ≤ ∑ i, ‖y i - P i‖ ^ 2 := by
  obtain ⟨A, hA, hmax⟩ := exists_max_score P y
  refine ⟨isoOfMem A hA, fun a b => ?_, ?_⟩
  · by_cases hab : a = b
    · rw [hab]
    · have h := max_score_stationary P y hA hmax (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left, hab])
      simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul] at h
      simp only [isoOfMem_apply]
      rw [Finset.sum_sub_distrib] at h
      have e1 : ∑ i, P i a * A (y i) b = ∑ i, A (y i) b * P i a :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, P i b * A (y i) a = ∑ i, A (y i) a * P i b :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2]
      linarith [h]
  · have hid := hmax (ContinuousLinearMap.id ℝ R3) id_mem_isoSet
    unfold procScore at hid
    simp only [ContinuousLinearMap.id_apply] at hid
    have key : ∀ (B : R3 →L[ℝ] R3), B ∈ IsoSet →
        ∑ i, ‖B (y i) - P i‖ ^ 2 = ∑ i, (‖y i‖ ^ 2 + ‖P i‖ ^ 2) - 2 * procScore P y B := by
      intro B hB
      unfold procScore
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sub_sq_real, hB (y i), real_inner_comm]
      ring
    have k1 := key A hA
    have k2 := key (ContinuousLinearMap.id ℝ R3) id_mem_isoSet
    simp only [isoOfMem_apply]
    simp only [ContinuousLinearMap.id_apply] at k2
    unfold procScore at k1 k2
    simp only [ContinuousLinearMap.id_apply] at k2
    linarith

end Reg


/- END GAUGE -/


end ThomsonN5
