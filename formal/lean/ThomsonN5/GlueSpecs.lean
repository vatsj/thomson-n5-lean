import ThomsonN5.GlueTyped

/-! The final interface (`CapSpec`, `SlabSpec`) and the assembly `five_of_specs`.
Ported from the N = 7 package (block `Asm_Glue4`, lines 12664-12818). The tube width is
`τ ≤ 1/16250`; the Case-1 margin and the sup-norm local statement are hypotheses of the assembly. -/

open Real

namespace ThomsonN5
namespace Glue

open scoped InnerProductSpace
open Base

/-- **Cap specification.**  A near-sharp cap certificate on the cap `⟪y 0, y 1⟫ ≤ a0`: class
minorants `HA HB HC` whose typed sum is bounded below by `e` on minimal-pair configurations of the
cap, with `E(P) ≤ e + δ`, a tube width `τ ≤ 1/16250`, and the one-dimensional facts that the
minorants lie below `phi` and that a slack `≤ δ` puts the inner product within `τ` of the class
nodes (`-1`, `0`, `-1/2`). -/
def CapSpec (a0 : ℝ) : Prop :=
  ∃ (e δ τ : ℝ) (HA HB HC : ℝ → ℝ),
    τ ≤ 1 / 16250 ∧ coulombEnergy triBipyramid ≤ e + δ ∧
    (∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ) ∧
    (∀ t, -1 ≤ t → t ≤ a0 → HA t ≤ phi t ∧ (phi t - HA t ≤ δ → |t + 1| ≤ τ)) ∧
    (∀ t, -1 ≤ t → t < 1 → HB t ≤ phi t ∧ (phi t - HB t ≤ δ → |t| ≤ τ)) ∧
    (∀ t, -1 ≤ t → t < 1 →
      HC t ≤ phi t ∧ (phi t - HC t ≤ δ → |t - (-1 / 2)| ≤ τ))

/-- A cap specification proves the cap claim for minimal-pair configurations. -/
theorem capSpec_sound (hLM : TwoRegime.LocalMinAt (1 / 2500)) {a0 : ℝ} (h : CapSpec a0) :
    ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y := by
  obtain ⟨e, δ, τ, HA, HB, HC, hτ, hEδ, hTB, hA, hB, hC⟩ := h
  exact cap_of_typed_tube HA HB HC (localGramA_of_le hLM hτ)
    (fun y hy hle hmin => hTB y hy hle hmin) hEδ hA hB hC

/-- **Slab specification.**  A margin certificate on the slab `lo ≤ ⟪y 0, y 1⟫ ≤ hi`: class
minorants `HA HB HC` below `phi` whose typed sum is bounded below by some `e > E(P)` on
minimal-pair configurations of the slab. -/
def SlabSpec (lo hi : ℝ) : Prop :=
  ∃ (e : ℝ) (HA HB HC : ℝ → ℝ),
    coulombEnergy triBipyramid < e ∧
    (∀ y ∈ SphereConfig 5, lo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ hi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ) ∧
    (∀ t, lo ≤ t → t ≤ hi → HA t ≤ phi t) ∧
    (∀ t, lo ≤ t → t < 1 → HB t ≤ phi t) ∧
    (∀ t, lo ≤ t → t < 1 → HC t ≤ phi t)

/-- A slab specification proves the slab claim for minimal-pair configurations. -/
theorem slabSpec_sound {lo hi : ℝ} (h : SlabSpec lo hi) :
    ∀ y ∈ SphereConfig 5, lo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ hi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid < coulombEnergy y := by
  obtain ⟨e, HA, HB, HC, he, hTB, hA, hB, hC⟩ := h
  exact slab_of_typed HA HB HC he (fun y hy hlo hhi hmin => hTB y hy hlo hhi hmin) hA hB hC

/-- **Cap specification from the typed three-point data.**  The `Typed3` positivity conditions
(PSD blocks `FP FR`, multipliers, constants) with class minorants give a cap specification. -/
theorem capSpec_of_typed5 {a0 e δ τ : ℝ} (hτ : τ ≤ 1 / 16250) (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (cal cbe : ℝ)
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
    CapSpec a0 :=
  ⟨e, δ, τ, HA, HB, HC, hτ, hEδ, fun y hy hle _ =>
    typed5_cls3 K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe (-1) a0 hα hβ hγ y hy
      (neg_one_le_inner_of_unit (hy.1 0) (hy.1 1)) hle, hA, hB, hC⟩

/-- **Slab specification from the typed three-point data.** -/
theorem slabSpec_of_typed5 {lo hi e : ℝ} (K : ℕ) (m : ℕ → ℕ)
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
    SlabSpec lo hi :=
  ⟨e, HA, HB, HC, he, fun y hy hlo hhi hmin =>
    typed5_cls3_lo K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe lo hi lo hα hβ hγ y hy hlo hhi
      (fun i j hij => hlo.trans (hmin i j hij)), hA, hB, hC⟩

/-- **Assembly.**  The Case-1 margin `hC1`, the sup-norm local statement `hLM` at radius `1/2500`,
a cap specification at `a 0` and slab specifications on `[a k, a (k+1)]` for `k < K`, with
`-9/10 ≤ a K`, prove both Challenge statements for `N = 5`. -/
theorem five_of_specs {η : ℝ} (hη : 0 < η)
    (hC1 : ∀ y ∈ SphereConfig 5, (∀ i j, i ≠ j → (-9 / 10 : ℝ) ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid + η ≤ coulombEnergy y)
    (hLM : TwoRegime.LocalMinAt (1 / 2500))
    (a : ℕ → ℝ) (K : ℕ) (hK : -9 / 10 ≤ a K)
    (hcap : CapSpec (a 0)) (hslab : ∀ k, k < K → SlabSpec (a k) (a (k + 1))) :
    (∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x) ∧
    (∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i))) :=
  five_of_cap_slabs hη hC1 a K hK (capSpec_sound hLM hcap)
    (fun k hk y hy h1 h2 hmin => slabSpec_sound (hslab k hk) y hy h1.le h2 hmin)

end Glue
end ThomsonN5
