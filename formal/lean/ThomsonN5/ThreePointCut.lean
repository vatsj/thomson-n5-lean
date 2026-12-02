import ThomsonN5.ThreePoint

/-! The three-point bound on a cut and the Case 1 margin it gives (the N = 5 analogue of block TR_E
of the N = 7 package, Solution.lean lines 5929-6063).  `three_point_bound_cut` is generic in the
number of points and is copied verbatim; `margin_of_threePoint_cut` is stated for 5 points and the
triangular bipyramid.  The N = 7 lemmas `regimeB_of_cases` / `seven_of_cases` of that block are not
ported here. -/

open Real

namespace ThomsonN5

namespace ThreePoint

open Finset Matrix
open scoped RealInnerProductSpace

section FinalCut

variable {n : ℕ}

/-- **Three-point bound on a cut.**  As `three_point_bound`, but the pointwise inequality is only
required on Gram triples all of whose entries are `≥ a`, and the conclusion is only claimed for
configurations all of whose off-diagonal inner products are `≥ a`. -/
theorem three_point_bound_cut (hn : 3 ≤ n) (a : ℝ) (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    (H : ℝ → ℝ) (e : ℝ)
    (hpt : ∀ u v t : ℝ, GramOK u v t → a ≤ u → a ≤ v → a ≤ t →
      ∑ k ∈ Finset.range K, matDot (F k) (Rk n (m k) k u v t)
        ≤ (H u + H v + H t) / 3 - e / (n.choose 2 : ℝ))
    (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) (hxa : ∀ i j, i ≠ j → a ≤ ⟪x i, x j⟫) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H ⟪x i, x j⟫ := by
  set s : ℝ → ℝ → ℝ → ℝ := fun u v t => ∑ k ∈ Finset.range K, matDot (F k) (S3 (m k) k u v t)
    with hs
  have hs12 : ∀ u v t, s u v t = s v u t := fun u v t => by
    simp only [hs, S3_swap12 _ _ u v t]
  have hs23 : ∀ u v t, s u v t = s u t v := fun u v t => by
    simp only [hs, S3_swap23 _ _ u v t]
  have hid := three_point_identity hn s hs12 hs23 H e x hx
  have hBV : 0 ≤ ∑ i, ∑ j, ∑ l, s ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫ := by
    simp only [hs]
    rw [sum4_swap]
    exact Finset.sum_nonneg fun k hk =>
      matDot_moment_nonneg (m k) k x hx (F k) (hF k (Finset.mem_range.mp hk))
  have hslack : 0 ≤ dsum (fun i j l => ((H ⟪x i, x j⟫ + H ⟪x i, x l⟫ + H ⟪x j, x l⟫) / 3
        - e / (n.choose 2 : ℝ)) - Rs s n ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫) := by
    refine dsum_nonneg fun i j l hij hil hjl => ?_
    have := hpt _ _ _ (gramOK_inner (x i) (x j) (x l) (hx i) (hx j) (hx l))
      (hxa i j hij) (hxa i l hil) (hxa j l hjl)
    rw [sum_matDot_Rk] at this
    linarith
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) - 2) := by linarith
  have hprod : 0 ≤ 2 * ((n : ℝ) - 2) * (∑ i, ∑ j ∈ Finset.Ioi i, H ⟪x i, x j⟫ - e) := by
    rw [← hid]
    have : 0 ≤ ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫ :=
      mul_nonneg (by linarith) hBV
    linarith
  have := nonneg_of_mul_nonneg_right hprod hpos
  linarith

end FinalCut

end ThreePoint

namespace TwoRegime

open scoped InnerProductSpace
open Base

/-- **Margin on the cut (Case 1).**  A cut three-point certificate and a one-dimensional
minorant `H ≤ φ` on `[a, 1)` give `E(y) ≥ E(P) + η` for every configuration all of whose
off-diagonal inner products are `≥ a`. -/
theorem margin_of_threePoint_cut {H : ℝ → ℝ} {a η : ℝ} (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    (hpt : ∀ u v t : ℝ, ThreePoint.GramOK u v t → a ≤ u → a ≤ v → a ≤ t →
      ∑ k ∈ Finset.range K, ThreePoint.matDot (F k) (ThreePoint.Rk 5 (m k) k u v t)
        ≤ (H u + H v + H t) / 3 - (coulombEnergy triBipyramid + η) / ((Nat.choose 5 2 : ℕ) : ℝ))
    (hH : ∀ t : ℝ, a ≤ t → t < 1 → H t ≤ phi t) :
    ∀ y ∈ SphereConfig 5, (∀ i j, i ≠ j → a ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid + η ≤ coulombEnergy y := by
  intro y hy hya
  have h1 : coulombEnergy y = ∑ i, ∑ j ∈ Finset.Ioi i, phi ⟪y i, y j⟫_ℝ :=
    coulombEnergy_eq_sum_phi hy.1
  have h2 : ∑ i, ∑ j ∈ Finset.Ioi i, H ⟪y i, y j⟫_ℝ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, phi ⟪y i, y j⟫_ℝ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    exact hH _ (hya i j hij) (inner_lt_one_of_ne (hy.1 i) (hy.1 j) (fun h => hij (hy.2 h)))
  have h4 := ThreePoint.three_point_bound_cut (by norm_num) a K m F hF H
    (coulombEnergy triBipyramid + η) hpt y hy.1 hya
  linarith

end TwoRegime

end ThomsonN5
