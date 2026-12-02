import ThomsonN5.LocalWindow

/-! Glue for the near-antipodal case: minimal-pair normal form, the rooted claim, cap + slabs.
Ported from the N = 7 package (block `Asm_Glue1`, lines 12000-12299). The Case-1 margin enters as a
hypothesis `hC1`, so this module does not depend on the Case-1 certificate. `cap_of_typed` (the
exactly sharp cap via `M3.contact_rigidity`) is not ported: the final proof uses the tube route. -/

open Real

namespace ThomsonN5
namespace Glue

open scoped InnerProductSpace
open Base

/-- The conclusion of the Thomson `N = 7` statement for a single configuration. -/
def Concl (y : Fin 5 → R3) : Prop :=
  coulombEnergy triBipyramid ≤ coulombEnergy y ∧
  (coulombEnergy y = coulombEnergy triBipyramid →
    ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, y i = g (triBipyramid (σ i)))

/-- The conclusion is invariant under relabelling. -/
lemma concl_of_comp_perm (σ : Equiv.Perm (Fin 5)) {y : Fin 5 → R3}
    (h : Concl (fun i => y (σ i))) : Concl y := by
  obtain ⟨h1, h2⟩ := h
  rw [coulombEnergy_comp_perm σ y] at h1
  refine ⟨h1, fun hE => ?_⟩
  obtain ⟨g, τ, hg⟩ := h2 (by rw [coulombEnergy_comp_perm σ y]; exact hE)
  refine ⟨g, σ.symm.trans τ, fun j => ?_⟩
  have := hg (σ.symm j)
  simpa using this

/-- Two distinct indices can be moved to `0` and `1` by a permutation. -/
lemma exists_perm_of_ne {a b : Fin 5} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = a ∧ σ 1 = b := by
  have h10 : (Equiv.swap (0 : Fin 5) a) 0 = a := Equiv.swap_apply_left 0 a
  have hb0 : (Equiv.swap (0 : Fin 5) a).symm b ≠ 0 := by
    intro h
    apply hab
    have := congrArg (Equiv.swap (0 : Fin 5) a) h
    simp only [Equiv.apply_symm_apply, h10] at this
    exact this.symm
  refine ⟨(Equiv.swap (1 : Fin 5) ((Equiv.swap (0 : Fin 5) a).symm b)).trans
    (Equiv.swap (0 : Fin 5) a), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hb0.symm, h10]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- **Normal form: the pair `(0,1)` carries the smallest inner product.** -/
lemma exists_minpair_perm (y : Fin 5 → R3) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
      ⟪y (σ 0), y (σ 1)⟫_ℝ ≤ ⟪y (σ i), y (σ j)⟫_ℝ := by
  classical
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)) (fun p => ⟪y p.1, y p.2⟫_ℝ)
    ⟨(0, 1), by simp⟩
  obtain ⟨σ, h5, h6⟩ := exists_perm_of_ne (Finset.mem_filter.1 hp).2
  refine ⟨σ, fun i j hij => ?_⟩
  rw [h5, h6]
  exact hmin (σ i, σ j) (by simpa using σ.injective.ne hij)

/-- **Rooted form of the Case-2 claim**: the pair `(0,1)` is a minimal pair and has inner product
below `-9/10`. -/
def RootedClaim : Prop :=
  ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ < -9 / 10 →
    (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y

/-- The rooted claim gives the Case-2 claim for arbitrary labellings. -/
theorem case2_of_rooted (h : RootedClaim) :
    ∀ y ∈ SphereConfig 5, (∃ i j, i ≠ j ∧ ⟪y i, y j⟫_ℝ < -9 / 10) → Concl y := by
  rintro y hy ⟨i0, j0, hne, hlt⟩
  obtain ⟨σ, hσ⟩ := exists_minpair_perm y
  have hy' : (fun i => y (σ i)) ∈ SphereConfig 5 := by
    simpa using sphereConfig_comp (LinearIsometryEquiv.refl ℝ R3) σ hy
  refine concl_of_comp_perm σ (h (fun i => y (σ i)) hy' ?_ fun i j hij => hσ i j hij)
  have := hσ (σ.symm i0) (σ.symm j0) (by simpa using hne)
  simp only [Equiv.apply_symm_apply] at this
  exact lt_of_le_of_lt this hlt

/-- **The rooted claim, with the Case-1 margin, implies both Challenge statements.**  `hC1` is the
Case-1 statement (all pair inner products `≥ -9/10` gives energy `≥ E(P) + η`, `η > 0`). -/
theorem five_of_rooted {η : ℝ} (hη : 0 < η)
    (hC1 : ∀ y ∈ SphereConfig 5, (∀ i j, i ≠ j → (-9 / 10 : ℝ) ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid + η ≤ coulombEnergy y)
    (h : RootedClaim) :
    (∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x) ∧
    (∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i))) := by
  have key : ∀ y ∈ SphereConfig 5, Concl y := by
    intro y hy
    by_cases hc : ∃ i j, i ≠ j ∧ ⟪y i, y j⟫_ℝ < -9 / 10
    · exact case2_of_rooted h y hy hc
    · push Not at hc
      have hm := hC1 y hy fun i j hij => hc i j hij
      exact ⟨by linarith, fun hEq => absurd hEq (by linarith)⟩
  exact ⟨fun x hx => (key x hx).1, fun x hx hEq => (key x hx).2 hEq⟩

/-- Covering lemma: a monotone sequence of breakpoints with `a K ≥ -9/10` covers `(-∞, -9/10)` by
the cap `(-∞, a 0]` and the slabs `[a k, a (k+1)]`, `k < K`. -/
lemma exists_cell (a : ℕ → ℝ) (K : ℕ) (hK : -9 / 10 ≤ a K) (t : ℝ) (ht : t < -9 / 10) :
    t ≤ a 0 ∨ ∃ k, k < K ∧ a k < t ∧ t ≤ a (k + 1) := by
  classical
  have hex : ∃ k, t ≤ a k := ⟨K, by linarith⟩
  have hk := Nat.find_spec hex
  have hkK : Nat.find hex ≤ K := Nat.find_min' hex (by linarith)
  rcases h0 : Nat.find hex with _ | k
  · left
    rw [h0] at hk
    exact hk
  · right
    refine ⟨k, by omega, ?_, by rw [h0] at hk; exact hk⟩
    have := Nat.find_min hex (m := k) (by omega)
    exact not_le.1 this

/-- **Cap + slabs give the rooted claim.** -/
theorem rooted_of_cap_slabs (a : ℕ → ℝ) (K : ℕ) (hK : -9 / 10 ≤ a K)
    (cap : ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a 0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y)
    (slab : ∀ k, k < K → ∀ y ∈ SphereConfig 5, a k < ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ a (k + 1) →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid < coulombEnergy y) :
    RootedClaim := by
  intro y hy ht hmin
  rcases exists_cell a K hK _ ht with h0 | ⟨k, hk, h1, h2⟩
  · exact cap y hy h0 hmin
  · have := slab k hk y hy h1 h2 hmin
    exact ⟨this.le, fun hE => absurd hE this.ne'⟩

/-- Class selector for a pair `{i, j}`: `A` for the pole pair `{0, 1}`, `B` for pole--ring pairs
and `C` for ring--ring pairs. -/
def cls3 {α : Sort*} (A B C : α) (i j : Fin 5) : α :=
  if i.val ≤ 1 ∧ j.val ≤ 1 then A else if i.val ≤ 1 ∨ j.val ≤ 1 then B else C

lemma cls3_symm {α : Sort*} (A B C : α) (i j : Fin 5) : cls3 A B C i j = cls3 A B C j i := by
  unfold cls3
  simp only [and_comm, or_comm]

/-- Termwise facts for the pairs of a minimal-pair configuration: the class minorant lies below
`phi` and its contact set is contained in the class zero predicate. -/
lemma pair_facts {y : Fin 5 → R3} (hy : y ∈ SphereConfig 5) {lo hi : ℝ}
    (HA HB HC : ℝ → ℝ) (ZA ZB ZC : ℝ → Prop)
    (hmin : ∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ)
    (hlo : lo ≤ ⟪y 0, y 1⟫_ℝ) (hhi : ⟪y 0, y 1⟫_ℝ ≤ hi)
    (hA : ∀ t, lo ≤ t → t ≤ hi → HA t ≤ phi t ∧ (HA t = phi t → ZA t))
    (hB : ∀ t, lo ≤ t → t < 1 → HB t ≤ phi t ∧ (HB t = phi t → ZB t))
    (hC : ∀ t, lo ≤ t → t < 1 → HC t ≤ phi t ∧ (HC t = phi t → ZC t))
    (i j : Fin 5) (hij : i < j) :
    cls3 HA HB HC i j ⟪y i, y j⟫_ℝ ≤ phi ⟪y i, y j⟫_ℝ ∧
    (cls3 HA HB HC i j ⟪y i, y j⟫_ℝ = phi ⟪y i, y j⟫_ℝ → cls3 ZA ZB ZC i j ⟪y i, y j⟫_ℝ) := by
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

/-- Explicit expansion of the typed double sum over the `10` pairs of `Fin 5`: the pole pair
`(0,1)`, the six pole--ring pairs and the three ring--ring pairs. -/
lemma sum_cls3_five (HA HB HC : ℝ → ℝ) (g : Fin 5 → Fin 5 → ℝ) :
    ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j (g i j) =
      HA (g 0 1)
      + (HB (g 0 2) + HB (g 0 3) + HB (g 0 4))
      + (HB (g 1 2) + HB (g 1 3) + HB (g 1 4))
      + (HC (g 2 3) + HC (g 2 4) + HC (g 3 4)) := by
  have hI : ∀ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j (g i j) =
      ∑ j, if i < j then cls3 HA HB HC i j (g i j) else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  simp only [hI, Fin.sum_univ_five]
  simp [cls3]
  ring

/-- The energy of a unit configuration as a double sum of `phi`. -/
lemma energy_eq_sum {y : Fin 5 → R3} (hy : y ∈ SphereConfig 5) :
    coulombEnergy y = ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, phi ⟪y i, y j⟫_ℝ :=
  coulombEnergy_eq_sum_phi hy.1

/-- **Slab claim from a typed minorant bound.** If the class minorants `HA, HB, HC` lie below
`phi` on the relevant ranges and the typed sum is bounded below by some `e > E(P)` on the slab
`lo ≤ ⟪y 0, y 1⟫ ≤ hi` (for minimal-pair configurations), then `E(y) > E(P)` there. -/
theorem slab_of_typed {lo hi e : ℝ} (HA HB HC : ℝ → ℝ) (he : coulombEnergy triBipyramid < e)
    (hTB : ∀ y ∈ SphereConfig 5, lo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ hi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      e ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ)
    (hA : ∀ t, lo ≤ t → t ≤ hi → HA t ≤ phi t)
    (hB : ∀ t, lo ≤ t → t < 1 → HB t ≤ phi t)
    (hC : ∀ t, lo ≤ t → t < 1 → HC t ≤ phi t) :
    ∀ y ∈ SphereConfig 5, lo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ hi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid < coulombEnergy y := by
  intro y hy hlo hhi hmin
  have h1 := hTB y hy hlo hhi hmin
  have h2 : ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 HA HB HC i j ⟪y i, y j⟫_ℝ
      ≤ coulombEnergy y := by
    rw [energy_eq_sum hy]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    exact (pair_facts hy HA HB HC (fun _ => True) (fun _ => True) (fun _ => True) hmin hlo hhi
      (fun t h1 h2 => ⟨hA t h1 h2, fun _ => trivial⟩)
      (fun t h1 h2 => ⟨hB t h1 h2, fun _ => trivial⟩)
      (fun t h1 h2 => ⟨hC t h1 h2, fun _ => trivial⟩) i j (Finset.mem_Ioi.1 hj)).1
  linarith

/-- **Top-level assembly from the Case-1 margin, a cap certificate and slab certificates**, the
last two stated in the minimal-pair normal form. -/
theorem five_of_cap_slabs {η : ℝ} (hη : 0 < η)
    (hC1 : ∀ y ∈ SphereConfig 5, (∀ i j, i ≠ j → (-9 / 10 : ℝ) ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid + η ≤ coulombEnergy y)
    (a : ℕ → ℝ) (K : ℕ) (hK : -9 / 10 ≤ a K)
    (cap : ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ a 0 →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) → Concl y)
    (slab : ∀ k, k < K → ∀ y ∈ SphereConfig 5, a k < ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ a (k + 1) →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      coulombEnergy triBipyramid < coulombEnergy y) :
    (∀ x ∈ SphereConfig 5, coulombEnergy triBipyramid ≤ coulombEnergy x) ∧
    (∀ x ∈ SphereConfig 5, coulombEnergy x = coulombEnergy triBipyramid →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 5)), ∀ i, x i = g (triBipyramid (σ i))) :=
  five_of_rooted hη hC1 (rooted_of_cap_slabs a K hK cap slab)

end Glue
end ThomsonN5
