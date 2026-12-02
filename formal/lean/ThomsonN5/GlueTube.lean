import ThomsonN5.GlueRooted

/-! Glue for the near-sharp (tube) cap certificate. Ported from the N = 7 package (block `Asm_Glue2`,
lines 12300-12476). Differences: the ring--ring class has the single node `-1/2`, so tube rigidity
is proved here directly (`tubeRigid`) instead of being a hypothesis discharged by the pentagon
colouring argument; and the Gram window is `1/16250` (chart constant `13/2`), with the sup-norm
local statement at radius `1/2500` taken as a hypothesis `hLM`. -/

open Real

namespace ThomsonN5
namespace Glue

open scoped InnerProductSpace
open Base

/-- The relabelling that moves the poles `0, 1` of the typed normal form to the poles `3, 4` of
`triBipyramid`, and the ring `2, 3, 4` to `0, 1, 2`. -/
def relab : Equiv.Perm (Fin 5) where
  toFun := ![3, 4, 0, 1, 2]
  invFun := ![2, 3, 4, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- Gram values of the relabelled triangular bipyramid. -/
lemma gram_relab (i j : Fin 5) (hij : i ≠ j) :
    ⟪triBipyramid (relab i), triBipyramid (relab j)⟫_ℝ =
      cls3 (-1 : ℝ) 0 (-1 / 2) i j := by
  have h34 := tri_inner_poles
  have h43 : ⟪triBipyramid 4, triBipyramid 3⟫_ℝ = -1 := by rw [real_inner_comm]; exact h34
  have hN : ∀ r : Fin 5, (r : ℕ) < 3 → ⟪triBipyramid 3, triBipyramid r⟫_ℝ = 0 := fun r hr => by
    rw [real_inner_comm]; exact tri_inner_north hr
  have hS : ∀ r : Fin 5, (r : ℕ) < 3 → ⟪triBipyramid 4, triBipyramid r⟫_ℝ = 0 := fun r hr => by
    rw [real_inner_comm]; exact tri_inner_south hr
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp only [relab, cls3]; first
        | exact h34 | exact h43
        | exact hN _ (by decide) | exact hS _ (by decide)
        | exact tri_inner_north (by decide) | exact tri_inner_south (by decide)
        | exact tri_inner_tri (by decide) (by decide) (by decide))

/-- **Tube rigidity.**  A configuration whose pole pair `(0,1)` is within `τ` of antipodal, whose
pole--ring inner products are within `τ` of `0` and whose ring--ring inner products are within `τ`
of `-1/2` is within `τ`, in every Gram entry, of a relabelling of the triangular bipyramid.  (For
`N = 7` the ring has two nodes and this needs a colouring argument; here it is immediate.) -/
theorem tubeRigid {τ : ℝ} (y : Fin 5 → R3)
    (hA : |⟪y 0, y 1⟫_ℝ + 1| ≤ τ)
    (hB0 : ∀ r : Fin 5, 2 ≤ r.val → |⟪y 0, y r⟫_ℝ| ≤ τ)
    (hB1 : ∀ r : Fin 5, 2 ≤ r.val → |⟪y 1, y r⟫_ℝ| ≤ τ)
    (hC : ∀ r r' : Fin 5, 2 ≤ r.val → r < r' → |⟪y r, y r'⟫_ℝ - (-1 / 2)| ≤ τ) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j, i ≠ j →
      |⟪y i, y j⟫_ℝ - ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ| ≤ τ := by
  have key : ∀ i j : Fin 5, i < j → |⟪y i, y j⟫_ℝ - cls3 (-1 : ℝ) 0 (-1 / 2) i j| ≤ τ := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj5 := j.isLt
    unfold cls3
    by_cases h1 : i.val ≤ 1 ∧ j.val ≤ 1
    · have hi0 : i = 0 := Fin.ext (by simp; omega)
      have hj1 : j = 1 := Fin.ext (by simp; omega)
      subst hi0 hj1
      simpa only [h1, ite_true, and_self, sub_neg_eq_add] using hA
    · by_cases h2 : i.val ≤ 1 ∨ j.val ≤ 1
      · have hi : i.val ≤ 1 := by omega
        have hj : 2 ≤ j.val := by omega
        have hi' : i = 0 ∨ i = 1 := by
          rcases Nat.lt_or_ge i.val 1 with h | h
          · exact Or.inl (Fin.ext (by simp; omega))
          · exact Or.inr (Fin.ext (by simp; omega))
        simp only [h1, h2, ite_false, ite_true, sub_zero]
        rcases hi' with rfl | rfl
        · exact hB0 j hj
        · exact hB1 j hj
      · simp only [h1, h2, ite_false]
        exact hC i j (by omega) hij
  refine ⟨relab, fun i j hij => ?_⟩
  rw [gram_relab i j hij]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [real_inner_comm, cls3_symm]; exact key j i h

/-- The certified local window: the Gram-window local statement holds for uniform windows
`τ ≤ 1/16250`, given the sup-norm local statement at radius `1/2500 = (13/2) · (1/16250)`. -/
theorem localGramA_of_le (hLM : TwoRegime.LocalMinAt (1 / 2500)) {τ : ℝ} (hτ : τ ≤ 1 / 16250) :
    TwoRegime.LocalGramA (fun _ => τ) (fun _ => τ) := by
  have hL : TwoRegime.LocalGram (fun _ => (1 / 16250 : ℝ)) :=
    TwoRegime.localGram_of_localMinAt (w := 1 / 16250) (by norm_num)
      (by
        have : (13 / 2 * (1 / 16250 : ℝ)) = 1 / 2500 := by norm_num
        rw [this]
        exact hLM)
  exact TwoRegime.localGramA_of_localGram hL (fun _ => hτ) (fun _ => hτ)

/-- A relabelling with all Gram entries within `tau` of those of `P ∘ σ` puts `y` in the
symmetric window. -/
lemma inWindow_of_close {τ : ℝ} {y : Fin 5 → R3} {σ : Equiv.Perm (Fin 5)}
    (h : ∀ i j, i ≠ j →
      |⟪y i, y j⟫_ℝ - ⟪triBipyramid (σ i), triBipyramid (σ j)⟫_ℝ| ≤ τ) :
    TwoRegime.InWindow (fun _ => τ) (fun _ => τ) y σ := by
  intro i j hij
  have := abs_le.1 (h i j hij)
  constructor <;> linarith [this.1, this.2]

/-- Termwise facts for the pairs of a minimal-pair configuration, slack version: the class minorant
lies below `phi`, and a slack at most `delta` puts the inner product in the class predicate. -/
lemma pair_facts_tube {y : Fin 5 → R3} (hy : y ∈ SphereConfig 5) {lo hi δ : ℝ}
    (HA HB HC : ℝ → ℝ) (ZA ZB ZC : ℝ → Prop)
    (hmin : ∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ)
    (hlo : lo ≤ ⟪y 0, y 1⟫_ℝ) (hhi : ⟪y 0, y 1⟫_ℝ ≤ hi)
    (hA : ∀ t, lo ≤ t → t ≤ hi → HA t ≤ phi t ∧ (phi t - HA t ≤ δ → ZA t))
    (hB : ∀ t, lo ≤ t → t < 1 → HB t ≤ phi t ∧ (phi t - HB t ≤ δ → ZB t))
    (hC : ∀ t, lo ≤ t → t < 1 → HC t ≤ phi t ∧ (phi t - HC t ≤ δ → ZC t))
    (i j : Fin 5) (hij : i < j) :
    cls3 HA HB HC i j ⟪y i, y j⟫_ℝ ≤ phi ⟪y i, y j⟫_ℝ ∧
    (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ ≤ δ →
      cls3 ZA ZB ZC i j ⟪y i, y j⟫_ℝ) := by
  have hne : i ≠ j := hij.ne
  have hlt : ⟪y i, y j⟫_ℝ < 1 := inner_lt_one_of_ne (hy.1 i) (hy.1 j) (fun h => hne (hy.2 h))
  have hge : lo ≤ ⟪y i, y j⟫_ℝ := hlo.trans (hmin i j hne)
  have hij' : i.val < j.val := hij
  have hj5 := j.isLt
  unfold cls3
  by_cases h1 : i.val ≤ 1 ∧ j.val ≤ 1
  · have hi5 : i = 0 := Fin.ext (by simp; omega)
    have hj6 : j = 1 := Fin.ext (by simp; omega)
    subst hi5 hj6
    simpa only [h1, ite_true, and_self] using hA _ hlo hhi
  · by_cases h2 : i.val ≤ 1 ∨ j.val ≤ 1
    · simpa only [h1, h2, ite_false, ite_true] using hB _ hge hlt
    · simpa only [h1, h2, ite_false] using hC _ hge hlt

/-- **Cap claim from a near-sharp typed minorant bound (tube route).**  The typed sum is bounded
below by `e` on the cap `⟪y 0, y 1⟫ ≤ a0` (minimal-pair configurations), with `E(P) ≤ e + δ`.  The
class minorants lie below `phi` and a slack `≤ δ` puts the inner product within `τ` of the class
nodes (`-1` for poles, `0` for pole--ring, `-1/2` for ring--ring).  With the local statement on the window `τ`, `E(y) ≥ E(P)` on the cap and equality forces a triangular
bipyramid. -/
theorem cap_of_typed_tube {a0 e δ τ : ℝ} (HA HB HC : ℝ → ℝ)
    (hL : TwoRegime.LocalGramA (fun _ => τ) (fun _ => τ))
    (hTB : ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ)
    (hEδ : coulombEnergy triBipyramid ≤ e + δ)
    (hA : ∀ t, -1 ≤ t → t ≤ a0 → HA t ≤ phi t ∧ (phi t - HA t ≤ δ → |t + 1| ≤ τ))
    (hB : ∀ t, -1 ≤ t → t < 1 → HB t ≤ phi t ∧ (phi t - HB t ≤ δ → |t| ≤ τ))
    (hC : ∀ t, -1 ≤ t → t < 1 → HC t ≤ phi t ∧
      (phi t - HC t ≤ δ → |t - (-1 / 2)| ≤ τ)) :
    ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y := by
  intro y hy hle hmin
  by_cases hbig : coulombEnergy triBipyramid < coulombEnergy y
  · exact ⟨hbig.le, fun hE => absurd hE hbig.ne'⟩
  push Not at hbig
  have hlo : -1 ≤ ⟪y 0, y 1⟫_ℝ := neg_one_le_inner_of_unit (hy.1 0) (hy.1 1)
  have hP := hTB y hy hle hmin
  have hpf := fun i j hij => pair_facts_tube hy HA HB HC (fun t => |t + 1| ≤ τ)
    (fun t => |t| ≤ τ) (fun t => |t - (-1 / 2)| ≤ τ) hmin hlo hle hA hB hC i j hij
  have hnn : ∀ i j, j ∈ Finset.Ioi i →
      0 ≤ phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ := fun i j hj =>
    sub_nonneg.2 (hpf i j (Finset.mem_Ioi.1 hj)).1
  have hsplit : ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
      (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ)
      = coulombEnergy y
        - ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ := by
    rw [energy_eq_sum hy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_sub_distrib ..
  have htot : ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
      (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ) ≤ δ := by
    rw [hsplit]; linarith
  -- each slack is at most the total slack, hence at most `δ`
  have hsl : ∀ i j, i < j →
      phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ ≤ δ := by
    intro i j hij
    have h1 : phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ
        ≤ ∑ j ∈ Finset.Ioi i, (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ) :=
      Finset.single_le_sum (f := fun j => phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ)
        (fun j hj => hnn i j hj) (Finset.mem_Ioi.2 hij)
    have h2 : ∑ j ∈ Finset.Ioi i, (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ)
        ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
          (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ) :=
      Finset.single_le_sum
        (f := fun i => ∑ j ∈ Finset.Ioi i,
          (phi ⟪y i, y j⟫_ℝ - cls3 HA HB HC i j ⟪y i, y j⟫_ℝ))
        (fun i _ => Finset.sum_nonneg fun j hj => hnn i j hj) (Finset.mem_univ i)
    linarith
  have hcl : ∀ i j, i < j →
      cls3 (fun t => |t + 1| ≤ τ) (fun t => |t| ≤ τ)
        (fun t => |t - (-1 / 2)| ≤ τ) i j ⟪y i, y j⟫_ℝ :=
    fun i j hij => (hpf i j hij).2 (hsl i j hij)
  have hAp : |⟪y 0, y 1⟫_ℝ + 1| ≤ τ := by
    have h := hcl 0 1 (by decide)
    simpa [cls3] using h
  have hBp : ∀ k : Fin 5, k.val ≤ 1 → ∀ r : Fin 5, 2 ≤ r.val → k < r → |⟪y k, y r⟫_ℝ| ≤ τ := by
    intro k hk r hr hkr
    have h := hcl k r hkr
    have h1 : ¬ (k.val ≤ 1 ∧ r.val ≤ 1) := by omega
    have h2 : k.val ≤ 1 ∨ r.val ≤ 1 := Or.inl hk
    simpa only [cls3, h1, h2, ite_false, ite_true] using h
  have hCp : ∀ r r' : Fin 5, 2 ≤ r.val → r < r' →
      |⟪y r, y r'⟫_ℝ - (-1 / 2)| ≤ τ := by
    intro r r' hr hrr'
    have h := hcl r r' hrr'
    have hr' : 2 ≤ r'.val := by
      have : r.val < r'.val := hrr'
      omega
    have h1 : ¬ (r.val ≤ 1 ∧ r'.val ≤ 1) := by omega
    have h2 : ¬ (r.val ≤ 1 ∨ r'.val ≤ 1) := by omega
    simpa only [cls3, h1, h2, ite_false] using h
  obtain ⟨σ, hσ⟩ := tubeRigid y hAp
    (fun r hr => hBp 0 (by simp) r hr (by rw [Fin.lt_def]; simp; omega))
    (fun r hr => hBp 1 (by simp) r hr (by rw [Fin.lt_def]; simp; omega)) hCp
  exact TwoRegime.local_of_windowA hL hy σ (inWindow_of_close hσ)

end Glue
end ThomsonN5
