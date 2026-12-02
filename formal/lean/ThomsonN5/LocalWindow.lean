import ThomsonN5.GramChart

/-! The local statement in sup-norm, Gram-window and asymmetric-window forms, and its transport along
relabellings. Ported from the N = 7 package (namespace `TwoRegime`; only the declarations the final
theorems use). -/

open Real

namespace ThomsonN5
namespace TwoRegime

open scoped InnerProductSpace
open Base

/-- **Local statement** (radius `d`, sup-norm): every unit configuration within `d` of the
labelled `P` has energy at least `E(P)`, with equality only on the `O(3)`-orbit of `P`. -/
def LocalMinAt (d : ℝ) : Prop :=
  ∀ z ∈ SphereConfig 5, (∀ i, ‖z i - triBipyramid i‖ ≤ d) →
    coulombEnergy triBipyramid ≤ coulombEnergy z ∧
    (coulombEnergy z = coulombEnergy triBipyramid →
      ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, z i = g (triBipyramid i))

/-- **Local statement, Gram-window form.** Every unit configuration whose off-diagonal Gram
entries are within the window `ω (⟪P i, P j⟫)` of those of the labelled `P` has energy at least
`E(P)`, with equality only on the `O(3)`-orbit of `P`.  The window is allowed to depend on the
nominal value `⟪P i, P j⟫ ∈ {-1, 0, -1/2}` of the pair. -/
def LocalGram (ω : ℝ → ℝ) : Prop :=
  ∀ y ∈ SphereConfig 5,
    (∀ i j, i ≠ j → |⟪y i, y j⟫_ℝ - ⟪triBipyramid i, triBipyramid j⟫_ℝ|
      ≤ ω ⟪triBipyramid i, triBipyramid j⟫_ℝ) →
    coulombEnergy triBipyramid ≤ coulombEnergy y ∧
    (coulombEnergy y = coulombEnergy triBipyramid →
      ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, y i = g (triBipyramid i))

/-- A uniform Gram window `w ≤ 1/10` around the labelled `P` is controlled by the sup-norm
statement at radius `(13/2) w` (chart step `GV.exists_iso_close`). -/
theorem localGram_of_localMinAt {w : ℝ} (hw : w ≤ 1 / 10) (hL : LocalMinAt (13 / 2 * w)) :
    LocalGram (fun _ => w) := by
  intro y hy hG
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hG 0 1 (by decide))
  have hG' : ∀ i j, |⟪y i, y j⟫_ℝ - ⟪triBipyramid i, triBipyramid j⟫_ℝ| ≤ w := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy.1 i, tri_norm i]
      simpa using hw0
    · exact hG i j h
  obtain ⟨g, hg⟩ := GV.exists_iso_close hy.1 hw hG'
  have hz : (fun a => g (y (Equiv.refl (Fin 5) a))) ∈ SphereConfig 5 :=
    sphereConfig_comp g (Equiv.refl (Fin 5)) hy
  have hE : coulombEnergy (fun a => g (y (Equiv.refl (Fin 5) a))) = coulombEnergy y := by
    rw [coulombEnergy_comp_isometry g (fun a => y (Equiv.refl (Fin 5) a)),
      coulombEnergy_comp_perm (Equiv.refl (Fin 5)) y]
  obtain ⟨h1, h2⟩ := hL _ hz (fun i => by simpa using hg i)
  refine ⟨hE ▸ h1, fun hEq => ?_⟩
  obtain ⟨g', hg'⟩ := h2 (hE.trans hEq)
  refine ⟨g'.trans g.symm, fun j => ?_⟩
  have := hg' j
  simp only [Equiv.refl_apply] at this
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← this]
  simp

/-- **Regime B for configurations at most as energetic as `P`, from rigidity and the local
statement.**  (The relabelling step of `regimeB_of_rigidW_localGram`, for one configuration.) -/
theorem local_of_window {ω : ℝ → ℝ} (hL : LocalGram ω) {y : Fin 5 → R3} (hy : y ∈ SphereConfig 5)
    (σ : Equiv.Perm (Fin 5))
    (hσ : ∀ i j, i ≠ j → |⟪y i, y j⟫_ℝ - ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ|
      ≤ ω ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ) :
    coulombEnergy triBipyramid ≤ coulombEnergy y ∧
    (coulombEnergy y = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, y i = g (triBipyramid (σ i))) := by
  have hz : (fun a => (LinearIsometryEquiv.refl ℝ R3) (y (σ.symm a))) ∈ SphereConfig 5 :=
    sphereConfig_comp (LinearIsometryEquiv.refl ℝ R3) σ.symm hy
  have hE : coulombEnergy (fun a => (LinearIsometryEquiv.refl ℝ R3) (y (σ.symm a)))
      = coulombEnergy y := by
    rw [coulombEnergy_comp_isometry (LinearIsometryEquiv.refl ℝ R3) (fun a => y (σ.symm a)),
      coulombEnergy_comp_perm σ.symm y]
  obtain ⟨h1, h2⟩ := hL _ hz (fun i j hij => by
    have := hσ (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
    simpa using this)
  refine ⟨hE ▸ h1, fun hEq => ?_⟩
  obtain ⟨g', hg'⟩ := h2 (hE.trans hEq)
  refine ⟨g', σ, fun j => ?_⟩
  have := hg' (σ j)
  simpa using this

/-- **Asymmetric Gram window.** The configuration `y` lies in the window around the Gram matrix of
the relabelled triangular bipyramid `P ∘ σ`: for every pair `i ≠ j` the inner product `⟪y i, y j⟫`
lies in `[t - lo t, t + hi t]` where `t = ⟪P (σ i), P (σ j)⟫` is the nominal value. -/
def InWindow (lo hi : ℝ → ℝ) (y : Fin 5 → R3) (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i j, i ≠ j →
    ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ - lo ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ
      ≤ ⟪y i, y j⟫_ℝ ∧
    ⟪y i, y j⟫_ℝ
      ≤ ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ + hi ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ

/-- **Local statement, asymmetric Gram-window form.** Every unit configuration in the window
`[t - lo t, t + hi t]` around the Gram matrix of the labelled `P` has energy at least `E(P)`, with
equality only on the `O(3)`-orbit of `P`. -/
def LocalGramA (lo hi : ℝ → ℝ) : Prop :=
  ∀ y ∈ SphereConfig 5, InWindow lo hi y (Equiv.refl (Fin 5)) →
    coulombEnergy triBipyramid ≤ coulombEnergy y ∧
    (coulombEnergy y = coulombEnergy triBipyramid →
      ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, y i = g (triBipyramid i))

/-- A symmetric local statement gives the asymmetric one on any smaller window. -/
theorem localGramA_of_localGram {ω lo hi : ℝ → ℝ} (hL : LocalGram ω) (hlo : ∀ t, lo t ≤ ω t)
    (hhi : ∀ t, hi t ≤ ω t) : LocalGramA lo hi := by
  intro y hy hw
  refine hL y hy fun i j hij => ?_
  obtain ⟨h1, h2⟩ := hw i j hij
  rw [abs_le]
  have := hlo ⟪triBipyramid i, triBipyramid j⟫_ℝ
  have := hhi ⟪triBipyramid i, triBipyramid j⟫_ℝ
  simp only [Equiv.refl_apply] at h1 h2
  constructor <;> linarith

/-- The local statement transported along a relabelling of the points. -/
theorem local_of_windowA {lo hi : ℝ → ℝ} (hL : LocalGramA lo hi) {y : Fin 5 → R3}
    (hy : y ∈ SphereConfig 5) (σ : Equiv.Perm (Fin 5)) (hσ : InWindow lo hi y σ) :
    coulombEnergy triBipyramid ≤ coulombEnergy y ∧
    (coulombEnergy y = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, y i = g (triBipyramid (σ i))) := by
  have hz : (fun a => (LinearIsometryEquiv.refl ℝ R3) (y (σ.symm a))) ∈ SphereConfig 5 :=
    sphereConfig_comp (LinearIsometryEquiv.refl ℝ R3) σ.symm hy
  have hE : coulombEnergy (fun a => (LinearIsometryEquiv.refl ℝ R3) (y (σ.symm a)))
      = coulombEnergy y := by
    rw [coulombEnergy_comp_isometry (LinearIsometryEquiv.refl ℝ R3) (fun a => y (σ.symm a)),
      coulombEnergy_comp_perm σ.symm y]
  obtain ⟨h1, h2⟩ := hL _ hz (fun i j hij => by
    have := hσ (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
    simpa using this)
  refine ⟨hE ▸ h1, fun hEq => ?_⟩
  obtain ⟨g', hg'⟩ := h2 (hE.trans hEq)
  refine ⟨g', σ, fun j => ?_⟩
  have := hg' (σ j)
  simpa using this

end TwoRegime
end ThomsonN5
