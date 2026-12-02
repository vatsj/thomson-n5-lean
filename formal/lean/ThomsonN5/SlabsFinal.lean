import ThomsonN5.Bridge
import ThomsonN5.Case1
import ThomsonN5.LocalMinAt
import ThomsonN5.Slab_s99_97
import ThomsonN5.Slab_s97_95
import ThomsonN5.Slab_s95_90

/-! Slab specifications from the three generated slab certificates, and the reduction of both
Challenge statements to the cap specification `Glue.CapSpec (-99/100)`. -/

open Real

namespace ThomsonN5
namespace Final

open scoped InnerProductSpace

/-- The slab `(-99 / 100 : ℝ) ≤ ⟪y 0, y 1⟫ ≤ (-97 / 100 : ℝ)` (certificate `s99_97`). -/
theorem slab_s99_97 : Glue.SlabSpec (-99 / 100 : ℝ) (-97 / 100 : ℝ) := by
  refine Glue.slabSpec_of_data Cert.tc_s99_97 Cert.tc_s99_97_meta Cert.tc_s99_97_A Cert.tc_s99_97_B
    Cert.tc_s99_97_G Cert.tc_s99_97_alo Cert.tc_s99_97_ahi ?_ ?_ ?_ ?_
  · refine lt_trans ?_ Cert.tc_s99_97_ef
    norm_num
  · intro t h1 h2
    exact SlabOneD.Slab_s99_97.HA_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s99_97.HB_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s99_97.HC_le_phi h1 h2

/-- The slab `(-97 / 100 : ℝ) ≤ ⟪y 0, y 1⟫ ≤ (-19 / 20 : ℝ)` (certificate `s97_95`). -/
theorem slab_s97_95 : Glue.SlabSpec (-97 / 100 : ℝ) (-19 / 20 : ℝ) := by
  refine Glue.slabSpec_of_data Cert.tc_s97_95 Cert.tc_s97_95_meta Cert.tc_s97_95_A Cert.tc_s97_95_B
    Cert.tc_s97_95_G Cert.tc_s97_95_alo Cert.tc_s97_95_ahi ?_ ?_ ?_ ?_
  · refine lt_trans ?_ Cert.tc_s97_95_ef
    norm_num
  · intro t h1 h2
    exact SlabOneD.Slab_s97_95.HA_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s97_95.HB_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s97_95.HC_le_phi h1 h2

/-- The slab `(-19 / 20 : ℝ) ≤ ⟪y 0, y 1⟫ ≤ (-9 / 10 : ℝ)` (certificate `s95_90`). -/
theorem slab_s95_90 : Glue.SlabSpec (-19 / 20 : ℝ) (-9 / 10 : ℝ) := by
  refine Glue.slabSpec_of_data Cert.tc_s95_90 Cert.tc_s95_90_meta Cert.tc_s95_90_A Cert.tc_s95_90_B
    Cert.tc_s95_90_G Cert.tc_s95_90_alo Cert.tc_s95_90_ahi ?_ ?_ ?_ ?_
  · refine lt_trans ?_ Cert.tc_s95_90_ef
    norm_num
  · intro t h1 h2
    exact SlabOneD.Slab_s95_90.HA_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s95_90.HB_le_phi h1 h2
  · intro t h1 h2
    exact SlabOneD.Slab_s95_90.HC_le_phi h1 h2

/-- The breakpoints of the cells: `-99/100, -97/100, -95/100, -9/10`. -/
noncomputable def a : ℕ → ℝ
  | 0 => -99 / 100
  | 1 => -97 / 100
  | 2 => -19 / 20
  | _ => -9 / 10

/-- **Everything except the cap.**  Case 1, local minimality and the three slabs are proved; both
Challenge statements follow from a cap specification on `⟪y 0, y 1⟫ ≤ -99/100`. -/
theorem five_of_capSpec (hcap : Glue.CapSpec (-99 / 100 : ℝ)) :
    (∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x) ∧
    (∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i))) := by
  refine Glue.five_of_specs (η := 1 / 400) (by norm_num) Case1.case1_margin
    TwoRegime.localMinAt_wide a 3 (le_refl _) hcap ?_
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact slab_s99_97
  · exact slab_s97_95
  · exact slab_s95_90

end Final
end ThomsonN5
