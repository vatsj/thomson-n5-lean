import ThomsonN5.Typed

/-! The `n = 5` typed instance (two poles, three ring points). Adapted from the N = 7 package
(Solution.lean lines 10959-11298, section `Typed7`) by `certs/port_certT.py`: ring size 5 -> 3, i.e.
pair shares `/5, /4, /3 -> /3, /2, /1` and the triple constant
`(e + 2 sP + 5 sR - 5 cal - 20 cbe)/10 -> e + 2 sP + 3 sR - 3 cal - 6 cbe`. -/

open Real

section Asm_Typed3
open Finset Matrix
open scoped RealInnerProductSpace

namespace ThomsonN5
namespace ThreePoint

section Sym

theorem Q3_swap (k : ℕ) (u v t : ℝ) : Q3 k u v t = Q3 k v u t := by
  have key : ∀ k, Q3 k u v t = Q3 k v u t ∧ Q3 (k + 1) u v t = Q3 (k + 1) v u t := by
    intro k
    induction k with
    | zero => exact ⟨by simp only [Q3], by simp only [Q3]; ring⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show Q3 (k + 2) u v t = Q3 (k + 2) v u t
      simp only [Q3]
      rw [ih.1, ih.2]
      ring
  exact (key k).1

theorem matDot_Y3_swap {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (hF : F.IsSymm) (k : ℕ)
    (u v t : ℝ) : matDot F (Y3 m k u v t) = matDot F (Y3 m k v u t) := by
  unfold matDot Y3
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm (f := fun a b => F a b * (v ^ (a : ℕ) * u ^ (b : ℕ) * Q3 k v u t))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : F b a = F a b := by
    have := congrFun (congrFun hF a) b
    simpa [Matrix.transpose_apply] using this
  rw [h1, Q3_swap k v u t]
  ring

end Sym

/-! # The `n = 5` typed instance: two poles (indices `0, 1`) and three ring points (`2..4`) -/

section Typed5

/-- The pole indicator: indices `0` and `1` are the poles. -/
def isP (i : Fin 5) : Prop := i.val < 2

instance (i : Fin 5) : Decidable (isP i) := by unfold isP; infer_instance

/-- Pair functions by colour: `A` pole-pole, `B` pole-ring, `C` ring-ring. -/
noncomputable def H5 (HA HB HC : ℝ → ℝ) (i j : Fin 5) (t : ℝ) : ℝ :=
  if isP i then (if isP j then HA t else HB t) else (if isP j then HB t else HC t)

/-- Root kernels by colour. -/
noncomputable def s5 (SP SR : ℝ → ℝ → ℝ → ℝ) (i : Fin 5) : ℝ → ℝ → ℝ → ℝ :=
  if isP i then SP else SR

/-- The marginal of a pole. -/
noncomputable def gm (S : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ := S 1 t t + S t 1 t + S t t 1

/-- The pair-share of the pair `{i, j}` at the third vertex `l`. -/
noncomputable def W5 (SP SR : ℝ → ℝ → ℝ → ℝ) (HA HB HC ψBa ψCb : ℝ → ℝ)
    (i j l : Fin 5) (t : ℝ) : ℝ :=
  let PsiA := HA t - 2 * gm SP t
  let PsiB := HB t - gm SP t - gm SR t
  let PsiC := HC t - 2 * gm SR t
  if isP i then
    (if isP j then (if isP l then 0 else PsiA / 3)
     else (if isP l then ψBa t else (PsiB - ψBa t) / 2))
  else
    (if isP j then (if isP l then ψBa t else (PsiB - ψBa t) / 2)
     else (if isP l then ψCb t else PsiC - 2 * ψCb t))

/-- The triple constants by colour pattern. -/
noncomputable def c5 (e sP sR cal cbe : ℝ) (i j l : Fin 5) : ℝ :=
  if isP i then
    (if isP j then (if isP l then 0 else cal)
     else (if isP l then cal else cbe))
  else
    (if isP j then (if isP l then cal else cbe)
     else (if isP l then cbe else e + 2 * sP + 3 * sR - 3 * cal - 6 * cbe))

theorem mrg5 (SP SR : ℝ → ℝ → ℝ → ℝ) (i : Fin 5) (t : ℝ) :
    mrg (s5 SP SR) i t = if isP i then gm SP t else gm SR t := by
  unfold mrg s5 gm
  split_ifs <;> rfl

theorem hW5 (SP SR : ℝ → ℝ → ℝ → ℝ) (HA HB HC ψBa ψCb : ℝ → ℝ) :
    ∀ i j : Fin 5, i ≠ j → ∀ t, ∑ l, (if i ≠ l ∧ j ≠ l then W5 SP SR HA HB HC ψBa ψCb i j l t else 0)
      = H5 HA HB HC i j t - mrg (s5 SP SR) i t - mrg (s5 SP SR) j t := by
  intro i j hij t
  rw [mrg5, mrg5]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.sum_univ_succ, W5, H5, isP] <;> ring

theorem hc5 (SP SR : ℝ → ℝ → ℝ → ℝ) (e cal cbe : ℝ) :
    dsum (c5 e (SP 1 1 1) (SR 1 1 1) cal cbe) = 6 * (e + ∑ i, s5 SP SR i 1 1 1) := by
  simp [dsum, Fin.sum_univ_succ, c5, isP, s5]
  ring

/-- The pole-pole-ring slack. -/
noncomputable def lamA (SP SR : ℝ → ℝ → ℝ → ℝ) (HA ψBa : ℝ → ℝ) (cal : ℝ) (u v t : ℝ) : ℝ :=
  (HA u - 2 * gm SP u) / 3 + ψBa v + ψBa t - cal - 2 * (SP u v t + SP u t v + SR v t u)

/-- The pole-ring-ring slack. -/
noncomputable def lamB (SP SR : ℝ → ℝ → ℝ → ℝ) (HB ψBa ψCb : ℝ → ℝ) (cbe : ℝ) (u v t : ℝ) : ℝ :=
  ((HB u - gm SP u - gm SR u) - ψBa u) / 2 + ((HB v - gm SP v - gm SR v) - ψBa v) / 2
    + ψCb t - cbe - 2 * (SP u v t + SR u t v + SR v t u)

/-- The ring-ring-ring slack. -/
noncomputable def lamG (SR : ℝ → ℝ → ℝ → ℝ) (HC ψCb : ℝ → ℝ) (cga : ℝ) (u v t : ℝ) : ℝ :=
  ((HC u - 2 * gm SR u) - 2 * ψCb u) + ((HC v - 2 * gm SR v) - 2 * ψCb v)
    + ((HC t - 2 * gm SR t) - 2 * ψCb t) - cga - 2 * (SR u v t + SR u t v + SR v t u)

theorem pole_pair (alo ahi : ℝ) (τ : Fin 5 → Fin 5 → ℝ) (hsymm : ∀ i j, τ i j = τ j i)
    (hcut : alo ≤ τ 0 1 ∧ τ 0 1 ≤ ahi) (i j : Fin 5) (hi : isP i) (hj : isP j) (hij : i ≠ j) :
    alo ≤ τ i j ∧ τ i j ≤ ahi := by
  have h1 : i.val < 2 := hi
  have h2 : j.val < 2 := hj
  have h3 : i.val ≠ j.val := Fin.val_ne_of_ne hij
  rcases (by omega : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) with ⟨a, b⟩ | ⟨a, b⟩
  · have ei : i = 0 := Fin.ext (by simpa using a)
    have ej : j = 1 := Fin.ext (by simpa using b)
    subst ei ej
    exact hcut
  · have ei : i = 1 := Fin.ext (by simpa using a)
    have ej : j = 0 := Fin.ext (by simpa using b)
    subst ei ej
    rw [hsymm]
    exact hcut

theorem not_three_poles (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : isP i) (hj : isP j) (hl : isP l) : False := by
  have h1 : i.val < 2 := hi
  have h2 : j.val < 2 := hj
  have h3 : l.val < 2 := hl
  have := Fin.val_ne_of_ne hij
  have := Fin.val_ne_of_ne hil
  have := Fin.val_ne_of_ne hjl
  omega

/-- The pointwise condition of `typed_bound_comb2` for the `n = 5` colouring, with the lower cut
`amin ≤ τ i j` on all pairs (`amin = -1` is no cut). -/
theorem hpt5 (SP SR : ℝ → ℝ → ℝ → ℝ)
    (hSP : ∀ a b c, SP a b c = SP b a c) (hSR : ∀ a b c, SR a b c = SR b a c)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (e cal cbe alo ahi amin : ℝ)
    (τ : Fin 5 → Fin 5 → ℝ) (hsymm : ∀ i j, τ i j = τ j i)
    (hG : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → GramOK (τ i j) (τ i l) (τ j l))
    (hmin : ∀ i j, i ≠ j → amin ≤ τ i j)
    (hcut : alo ≤ τ 0 1 ∧ τ 0 1 ≤ ahi)
    (hα : ∀ u v t, GramOK u v t → alo ≤ u → u ≤ ahi → amin ≤ v → amin ≤ t →
      0 ≤ lamA SP SR HA ψBa cal u v t)
    (hβ : ∀ u v t, GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ lamB SP SR HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ lamG SR HC ψCb (e + 2 * SP 1 1 1 + 3 * SR 1 1 1 - 3 * cal - 6 * cbe) u v t) :
    ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l →
      0 ≤ W5 SP SR HA HB HC ψBa ψCb i j l (τ i j) + W5 SP SR HA HB HC ψBa ψCb i l j (τ i l)
          + W5 SP SR HA HB HC ψBa ψCb j l i (τ j l) - c5 e (SP 1 1 1) (SR 1 1 1) cal cbe i j l
        - (s5 SP SR i (τ i j) (τ i l) (τ j l) + s5 SP SR i (τ i l) (τ i j) (τ l j)
          + s5 SP SR j (τ j i) (τ j l) (τ i l) + s5 SP SR j (τ j l) (τ j i) (τ l i)
          + s5 SP SR l (τ l i) (τ l j) (τ i j) + s5 SP SR l (τ l j) (τ l i) (τ j i)) := by
  intro i j l hij hil hjl
  have ha := hsymm j i
  have hb := hsymm l i
  have hc := hsymm l j
  have e1 := hSP (τ i j) (τ i l) (τ j l)
  have e2 := hSP (τ i j) (τ j l) (τ i l)
  have e3 := hSP (τ i l) (τ j l) (τ i j)
  have f1 := hSR (τ i j) (τ i l) (τ j l)
  have f2 := hSR (τ i j) (τ j l) (τ i l)
  have f3 := hSR (τ i l) (τ j l) (τ i j)
  by_cases hi : isP i <;> by_cases hj : isP j <;> by_cases hl : isP l
  · exact (not_three_poles i j l hij hil hjl hi hj hl).elim
  · -- poles `i, j`, ring `l`
    have h := hα (τ i j) (τ i l) (τ j l) (hG i j l hij hil hjl)
      (pole_pair alo ahi τ hsymm hcut i j hi hj hij).1 (pole_pair alo ahi τ hsymm hcut i j hi hj hij).2
      (hmin i l hil) (hmin j l hjl)
    simp only [lamA] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- poles `i, l`, ring `j`
    have h := hα (τ i l) (τ i j) (τ j l) (by
        have := hG i l j hil hij hjl.symm
        rwa [hsymm l j] at this)
      (pole_pair alo ahi τ hsymm hcut i l hi hl hil).1 (pole_pair alo ahi τ hsymm hcut i l hi hl hil).2
      (hmin i j hij) (hmin j l hjl)
    simp only [lamA] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- pole `i`, rings `j, l`
    have h := hβ (τ i j) (τ i l) (τ j l) (hG i j l hij hil hjl)
      (hmin i j hij) (hmin i l hil) (hmin j l hjl)
    simp only [lamB] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- poles `j, l`, ring `i`
    have h := hα (τ j l) (τ i j) (τ i l) (by
        have := hG j l i hjl hij.symm hil.symm
        rwa [hsymm j i, hsymm l i] at this)
      (pole_pair alo ahi τ hsymm hcut j l hj hl hjl).1 (pole_pair alo ahi τ hsymm hcut j l hj hl hjl).2
      (hmin i j hij) (hmin i l hil)
    simp only [lamA] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- pole `j`, rings `i, l`
    have h := hβ (τ i j) (τ j l) (τ i l) (by
        have := hG j i l hij.symm hjl hil
        rwa [hsymm j i] at this)
      (hmin i j hij) (hmin j l hjl) (hmin i l hil)
    simp only [lamB] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- pole `l`, rings `i, j`
    have h := hβ (τ i l) (τ j l) (τ i j) (by
        have := hG l i j hil.symm hjl.symm hij
        rwa [hsymm l i, hsymm l j] at this)
      (hmin i l hil) (hmin j l hjl) (hmin i j hij)
    simp only [lamB] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith
  · -- three rings
    have h := hγ (τ i j) (τ i l) (τ j l) (hG i j l hij hil hjl)
      (hmin i j hij) (hmin i l hil) (hmin j l hjl)
    simp only [lamG] at h
    simp only [W5, c5, s5, hi, hj, hl, ↓reduceIte, ha, hb, hc]
    linarith

/-- A finite family of matrix kernel pairings. -/
noncomputable def Sk (K : ℕ) (m : ℕ → ℕ) (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (u v t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, matDot (F k) (Y3 (m k) k u v t)

theorem Sk_swap (K : ℕ) (m : ℕ → ℕ) (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hF : ∀ k, k < K → (F k).PosSemidef) (a b c : ℝ) : Sk K m F a b c = Sk K m F b a c := by
  unfold Sk
  refine Finset.sum_congr rfl fun k hk => ?_
  exact matDot_Y3_swap (F k) (hF k (Finset.mem_range.mp hk)).isHermitian.isSymm k a b c

theorem Sk_root_nonneg (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    {n : ℕ} (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) (i : Fin n) :
    0 ≤ ∑ j, ∑ l, Sk K m F ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫ := by
  unfold Sk
  have hswap : ∀ (g : Fin n → Fin n → ℕ → ℝ),
      ∑ j, ∑ l, ∑ k ∈ Finset.range K, g j l k = ∑ k ∈ Finset.range K, ∑ j, ∑ l, g j l k := by
    intro g
    calc ∑ j, ∑ l, ∑ k ∈ Finset.range K, g j l k
        = ∑ j, ∑ k ∈ Finset.range K, ∑ l, g j l k :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ j, ∑ l, g j l k := Finset.sum_comm
  rw [hswap]
  exact Finset.sum_nonneg fun k hk =>
    matDot_root_nonneg (m k) k x hx i (F k) (hF k (Finset.mem_range.mp hk))

/-- **Typed three-point bound for `n = 5`, with a lower cut** (two poles `0, 1`, three ring points
`2..4`; all pair values `≥ amin`).

If the three type slacks `lamA` (pole-pole-ring, on a cut `alo ≤ t ≤ ahi` of the pole-pole
value), `lamB` (pole-ring-ring) and `lamG` (ring-ring-ring) are nonnegative on the Gram region
intersected with `≥ amin`, then `e ≤ H_A(t_01) + Σ_{pole,ring} H_B + Σ_{ring,ring} H_C`. -/
theorem typed5_bound_lo (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (e cal cbe alo ahi amin : ℝ)
    (x : Fin 5 → R3) (hx : ∀ i, ‖x i‖ = 1)
    (hmin : ∀ i j, i ≠ j → amin ≤ ⟪x i, x j⟫)
    (hcut : alo ≤ ⟪x 0, x 1⟫ ∧ ⟪x 0, x 1⟫ ≤ ahi)
    (hα : ∀ u v t, GramOK u v t → alo ≤ u → u ≤ ahi → amin ≤ v → amin ≤ t →
      0 ≤ lamA (Sk K m FP) (Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ lamB (Sk K m FP) (Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, GramOK u v t → amin ≤ u → amin ≤ v → amin ≤ t →
      0 ≤ lamG (Sk K m FR) HC ψCb
        (e + 2 * Sk K m FP 1 1 1 + 3 * Sk K m FR 1 1 1 - 3 * cal - 6 * cbe) u v t) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H5 HA HB HC i j ⟪x i, x j⟫ := by
  refine typed_bound_comb2 (n := 5) (by norm_num) (s5 (Sk K m FP) (Sk K m FR))
    (H5 HA HB HC) ?_ e (fun i j => ⟪x i, x j⟫) (fun i j => real_inner_comm _ _)
    (fun i => by rw [real_inner_self_eq_norm_sq, hx i]; norm_num)
    (W5 (Sk K m FP) (Sk K m FR) HA HB HC ψBa ψCb)
    (c5 e (Sk K m FP 1 1 1) (Sk K m FR 1 1 1) cal cbe)
    (hW5 (Sk K m FP) (Sk K m FR) HA HB HC ψBa ψCb) (hc5 (Sk K m FP) (Sk K m FR) e cal cbe) ?_ ?_
  · intro i j t
    by_cases hi : isP i <;> by_cases hj : isP j <;> simp [H5, hi, hj]
  · refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : isP i
    · simp only [s5, hi, ↓reduceIte]
      exact Sk_root_nonneg K m FP hFP x hx i
    · simp only [s5, hi, ↓reduceIte]
      exact Sk_root_nonneg K m FR hFR x hx i
  · exact hpt5 (Sk K m FP) (Sk K m FR) (Sk_swap K m FP hFP) (Sk_swap K m FR hFR)
      HA HB HC ψBa ψCb e cal cbe alo ahi amin (fun i j => ⟪x i, x j⟫)
      (fun i j => real_inner_comm _ _)
      (fun i j l _ _ _ => gramOK_inner (x i) (x j) (x l) (hx i) (hx j) (hx l)) hmin hcut hα hβ hγ

/-- **Typed three-point bound for `n = 5`** (two poles `0, 1`, three ring points `2..4`), without
a lower cut: the case `amin = -1` of `typed5_bound_lo`. -/
theorem typed5_bound (K : ℕ) (m : ℕ → ℕ)
    (FP FR : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hFP : ∀ k, k < K → (FP k).PosSemidef) (hFR : ∀ k, k < K → (FR k).PosSemidef)
    (HA HB HC ψBa ψCb : ℝ → ℝ) (e cal cbe alo ahi : ℝ)
    (x : Fin 5 → R3) (hx : ∀ i, ‖x i‖ = 1)
    (hcut : alo ≤ ⟪x 0, x 1⟫ ∧ ⟪x 0, x 1⟫ ≤ ahi)
    (hα : ∀ u v t, GramOK u v t → alo ≤ u → u ≤ ahi →
      0 ≤ lamA (Sk K m FP) (Sk K m FR) HA ψBa cal u v t)
    (hβ : ∀ u v t, GramOK u v t → 0 ≤ lamB (Sk K m FP) (Sk K m FR) HB ψBa ψCb cbe u v t)
    (hγ : ∀ u v t, GramOK u v t →
      0 ≤ lamG (Sk K m FR) HC ψCb
        (e + 2 * Sk K m FP 1 1 1 + 3 * Sk K m FR 1 1 1 - 3 * cal - 6 * cbe) u v t) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H5 HA HB HC i j ⟪x i, x j⟫ :=
  typed5_bound_lo K m FP FR hFP hFR HA HB HC ψBa ψCb e cal cbe alo ahi (-1) x hx
    (fun i j _ => by
      have h := abs_real_inner_le_norm (x i) (x j)
      rw [hx i, hx j, mul_one] at h
      exact (abs_le.1 h).1)
    hcut (fun u v t hG h1 h2 _ _ => hα u v t hG h1 h2) (fun u v t hG _ _ _ => hβ u v t hG)
    (fun u v t hG _ _ _ => hγ u v t hG)

/-- The class selector `H5` written with explicit index tests (`i.val ≤ 1`, as in a pair
classification `A / B / C`). -/
theorem H5_eq (HA HB HC : ℝ → ℝ) (i j : Fin 5) (t : ℝ) :
    H5 HA HB HC i j t
      = if i.val ≤ 1 ∧ j.val ≤ 1 then HA t else if i.val ≤ 1 ∨ j.val ≤ 1 then HB t else HC t := by
  unfold H5 isP
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · have hi' : i.val ≤ 1 := by omega
    have hj' : j.val ≤ 1 := by omega
    simp [hi, hj, hi', hj']
  · have hi' : i.val ≤ 1 := by omega
    have hj' : ¬ j.val ≤ 1 := by omega
    simp [hi, hj, hi', hj']
  · have hi' : ¬ i.val ≤ 1 := by omega
    have hj' : j.val ≤ 1 := by omega
    simp [hi, hj, hi', hj']
  · have hi' : ¬ i.val ≤ 1 := by omega
    have hj' : ¬ j.val ≤ 1 := by omega
    simp [hi, hj, hi', hj']

end Typed5

end ThreePoint
end ThomsonN5

end Asm_Typed3
