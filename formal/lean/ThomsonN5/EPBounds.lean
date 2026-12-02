import ThomsonN5.Statement

/-! Rational enclosure of the energy of the triangular bipyramid, `E(P) = 1/2 + 3√2 + √3`
(the N = 5 analogue of block TR_F of the N = 7 package, Solution.lean lines 6517-6599). -/

open Real

namespace ThomsonN5

namespace EPBounds

/-- Rational enclosure of `√2`. -/
lemma sqrt2_bounds : 1414213562 / 1000000000 ≤ √2 ∧ √2 ≤ 1414213563 / 1000000000 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- Rational enclosure of `√3`. -/
lemma sqrt3_bounds : 1732050807 / 1000000000 ≤ √3 ∧ √3 ≤ 1732050808 / 1000000000 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

lemma tri_formula_bounds :
    6474691493 / 1000000000 ≤ 1 / 2 + 3 * √2 + √3 ∧
    1 / 2 + 3 * √2 + √3 ≤ 6474691497 / 1000000000 := by
  obtain ⟨h2l, h2u⟩ := sqrt2_bounds
  obtain ⟨h3l, h3u⟩ := sqrt3_bounds
  constructor <;> linarith

/-- **Rational enclosure of the minimum energy**: `6.474691493 ≤ E(P) ≤ 6.474691497`. -/
lemma coulombEnergy_tri_bounds :
    6474691493 / 1000000000 ≤ coulombEnergy triBipyramid ∧
    coulombEnergy triBipyramid ≤ 6474691497 / 1000000000 := by
  rw [triBipyramid_energy]
  exact tri_formula_bounds

end EPBounds

end ThomsonN5
