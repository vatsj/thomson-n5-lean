import ThomsonN5.GlueTube
import ThomsonN5.Typed3

/-! The typed three-point bound (`Typed3`, two poles and three ring points) feeds the cap / slab glue.
Ported from the N = 7 package (block `Asm_Glue3`, lines 12493-12663); the exactly sharp cap
`cap_of_typed7` is not ported (the tube route is used). -/

open Real

namespace ThomsonN5
namespace Glue

open scoped InnerProductSpace
open Base

/-- The typed selector `H5` of `Typed3` is the class selector `cls3` of `Glue1`. -/
lemma H5_eq_cls3 (HA HB HC : ℝ → ℝ) (i j : Fin 5) (t : ℝ) :
    ThreePoint.H5 HA HB HC i j t = cls3 HA HB HC i j t := by
  have h1 : ThreePoint.isP i ↔ i.val ≤ 1 := by unfold ThreePoint.isP; omega
  have h2 : ThreePoint.isP j ↔ j.val ≤ 1 := by unfold ThreePoint.isP; omega
  unfold ThreePoint.H5 cls3
  by_cases hi : i.val ≤ 1 <;> by_cases hj : j.val ≤ 1 <;> simp [h1, h2, hi, hj]

/-- The double sums of `H5` and `cls3` agree. -/
lemma sum_H5_eq_sum_cls3 (HA HB HC : ℝ → ℝ) (g : Fin 5 → Fin 5 → ℝ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ThreePoint.H5 HA HB HC i j (g i j) =
      ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j (g i j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact H5_eq_cls3 HA HB HC i j _

/-- **Typed bound, in the shape of the cap / slab glue.** For unit vectors whose pole--pole
inner product lies in `[alo, ahi]`, the typed positivity conditions give `e ≤` the `cls3` sum. -/
theorem typed5_cls3 (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (e cal cbe alo ahi : ℝ)
    (hα : ∀ u v t, ThreePoint.GramOK u v t → alo ≤ u → u ≤ ahi →
      0 ≤ ThreePoint.lamA (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, ThreePoint.GramOK u v t →
      0 ≤ ThreePoint.lamB (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, ThreePoint.GramOK u v t →
      0 ≤ ThreePoint.lamG (ThreePoint.Sk K m FR) HC ψCb
        (e + 2 * ThreePoint.Sk K m FP 1 1 1 + 3 * ThreePoint.Sk K m FR 1 1 1
          - 3 * cal - 6 * cbe) u v t) :
    ∀ y ∈ SphereConfig 5, alo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ ahi →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ := by
  intro y hy hlo hhi
  rw [← sum_H5_eq_sum_cls3 HA HB HC (fun i j => ⟪y i, y j⟫_ℝ)]
  exact ThreePoint.typed5_bound K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe alo ahi y hy.1
    ⟨hlo, hhi⟩ hα hβ hγ

/-- **Typed bound with the lower cut, in the shape of the slab glue.** As `typed5_cls3`, but
all pair inner products are assumed to be `≥ amin`, and the positivity conditions only have to
hold for Gram triples with entries `≥ amin`. -/
theorem typed5_cls3_lo (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (e cal cbe alo ahi amin : ℝ)
    (hα : ∀ u v t, ThreePoint.GramOK u v t → alo ≤ u → u ≤ ahi → amin ≤ v → amin ≤ t →
      0 ≤ ThreePoint.lamA (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, ThreePoint.GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ ThreePoint.lamB (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, ThreePoint.GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ ThreePoint.lamG (ThreePoint.Sk K m FR) HC ψCb
        (e + 2 * ThreePoint.Sk K m FP 1 1 1 + 3 * ThreePoint.Sk K m FR 1 1 1
          - 3 * cal - 6 * cbe) u v t) :
    ∀ y ∈ SphereConfig 5, alo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ ahi →
      (∀ i j, i ≠ j → amin ≤ ⟪y i, y j⟫_ℝ) →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ := by
  intro y hy hlo hhi hmin
  rw [← sum_H5_eq_sum_cls3 HA HB HC (fun i j => ⟪y i, y j⟫_ℝ)]
  exact ThreePoint.typed5_bound_lo K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe alo ahi amin y
    hy.1 hmin ⟨hlo, hhi⟩ hα hβ hγ

/-- **Near-sharp cap from the typed bound (tube route).** With a bound
`e` that only satisfies `E(P) ≤ e + δ`; the minorants then have to be `δ`-tight only in the
sense that slack `≤ δ` forces the pair value into a `τ`-tube around the nodes, and the
local window `LocalGramA τ τ` closes the argument. -/
theorem cap_of_typed_tube7 {a0 e δ τ : ℝ} (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (cal cbe : ℝ)
    (hL : TwoRegime.LocalGramA (fun _ => τ) (fun _ => τ))
    (hα : ∀ u v t, ThreePoint.GramOK u v t → -1 ≤ u → u ≤ a0 →
      0 ≤ ThreePoint.lamA (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, ThreePoint.GramOK u v t →
      0 ≤ ThreePoint.lamB (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, ThreePoint.GramOK u v t →
      0 ≤ ThreePoint.lamG (ThreePoint.Sk K m FR) HC ψCb
        (e + 2 * ThreePoint.Sk K m FP 1 1 1 + 3 * ThreePoint.Sk K m FR 1 1 1
          - 3 * cal - 6 * cbe) u v t)
    (hEδ : coulombEnergy triBipyramid ≤ e + δ)
    (hA : ∀ t, -1 ≤ t → t ≤ a0 → HA t ≤ phi t ∧ (phi t - HA t ≤ δ → |t + 1| ≤ τ))
    (hB : ∀ t, -1 ≤ t → t < 1 → HB t ≤ phi t ∧ (phi t - HB t ≤ δ → |t| ≤ τ))
    (hC : ∀ t, -1 ≤ t → t < 1 →
      HC t ≤ phi t ∧ (phi t - HC t ≤ δ → |t - (-1 / 2)| ≤ τ)) :
    ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y := by
  refine cap_of_typed_tube (a0 := a0) (e := e) (δ := δ) (τ := τ) HA HB HC hL
    (fun y hy hle _ => ?_) hEδ hA hB hC
  exact typed5_cls3 K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe (-1) a0 hα hβ hγ y hy
    (neg_one_le_inner_of_unit (hy.1 0) (hy.1 1)) hle

/-- **Slab from the typed bound with the lower cut.** For minimal-pair configurations with
`lo ≤ ⟪y 0, y 1⟫ ≤ hi`, all pair inner products are `≥ lo`; the typed positivity conditions
(for Gram triples with entries `≥ lo`) with a bound `e > E(P)` and class minorants below `phi`
give `E(y) > E(P)`. -/
theorem slab_of_typed5 {lo hi e : ℝ} (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (cal cbe : ℝ) (he : coulombEnergy triBipyramid < e)
    (hα : ∀ u v t, ThreePoint.GramOK u v t → lo ≤ u → u ≤ hi → lo ≤ v → lo ≤ t →
      0 ≤ ThreePoint.lamA (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, ThreePoint.GramOK u v t → lo ≤ u → lo ≤ v → lo ≤ t →
      0 ≤ ThreePoint.lamB (ThreePoint.Sk K m FP) (ThreePoint.Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, ThreePoint.GramOK u v t → lo ≤ u → lo ≤ v → lo ≤ t →
      0 ≤ ThreePoint.lamG (ThreePoint.Sk K m FR) HC ψCb
        (e + 2 * ThreePoint.Sk K m FP 1 1 1 + 3 * ThreePoint.Sk K m FR 1 1 1
          - 3 * cal - 6 * cbe) u v t)
    (hA : ∀ t, lo ≤ t → t ≤ hi → HA t ≤ phi t)
    (hB : ∀ t, lo ≤ t → t < 1 → HB t ≤ phi t)
    (hC : ∀ t, lo ≤ t → t < 1 → HC t ≤ phi t) :
    ∀ y ∈ SphereConfig 5, lo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ hi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid < coulombEnergy y := by
  refine slab_of_typed HA HB HC he (fun y hy hlo hhi hmin => ?_) hA hB hC
  exact typed5_cls3_lo K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe lo hi lo hα hβ hγ y hy hlo hhi
    (fun i j hij => hlo.trans (hmin i j hij))

end Glue
end ThomsonN5
