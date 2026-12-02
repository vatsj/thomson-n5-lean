import ThomsonN5.SlabsFinal
import ThomsonN5.CapSpec

/-! The two final theorems of the N = 5 Thomson problem, with the statements of
`ComparatorChallenges/ThomsonN5.lean`: the triangular bipyramid minimises the Coulomb energy among
configurations of 5 distinct points on the unit sphere, and it is the unique minimiser up to an
orthogonal transformation and a relabelling.  Both follow from `Final.five_of_capSpec` (Case 1, local
minimality and the three slabs) applied to the cap specification `Final.capspec_cap`. -/

namespace ThomsonN5

/-- **Main target (Thomson, N = 5).** The triangular bipyramid minimises the Coulomb
energy among all configurations of 5 distinct points on the unit sphere. -/
theorem thomson_five :
    ∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x :=
  (Final.five_of_capSpec Final.capspec_cap).1

/-- **Uniqueness (N = 5).** Any minimiser is the triangular bipyramid up to an orthogonal
transformation of `ℝ³` and a relabelling of the points. -/
theorem thomson_five_unique :
    ∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i)) :=
  (Final.five_of_capSpec Final.capspec_cap).2

end ThomsonN5
