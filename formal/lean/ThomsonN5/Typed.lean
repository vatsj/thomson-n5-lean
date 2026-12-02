import ThomsonN5.Gauge

/-! Ported verbatim from the N = 7 package (Solution.lean lines 10588-10958); generic in N. -/

open Real

section Asm_Typed
open Finset Matrix
open scoped RealInnerProductSpace

namespace ThomsonN5
namespace ThreePoint

/-! # Typed (root-dependent) three-point bound

Every root `i` carries its own kernel `s i`; every pair `{i, j}` carries its own minorant `H i j`.
-/

section TypedRoot

/-- **Root positivity.**  For a fixed root `x i`, the Bachoc–Vallentin sum over `(j, l)` of the
unsymmetrised kernel `Y_k` paired with a PSD matrix is nonnegative. -/
theorem matDot_root_nonneg (m k : ℕ) {n : ℕ} (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) (i : Fin n)
    (F : Matrix (Fin m) (Fin m) ℝ) (hF : F.PosSemidef) :
    0 ≤ ∑ j, ∑ l, matDot F (Y3 m k ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫) := by
  obtain ⟨r, v, hFv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hF
  have key3 : ∀ X : Fin m → Fin m → Fin r → ℝ,
      ∑ a, ∑ b, ∑ s, X a b s = ∑ s, ∑ a, ∑ b, X a b s := by
    intro X
    calc ∑ a, ∑ b, ∑ s, X a b s = ∑ a, ∑ s, ∑ b, X a b s :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ s, ∑ a, ∑ b, X a b s := Finset.sum_comm
  have hdot : ∀ M : Matrix (Fin m) (Fin m) ℝ, matDot F M = ∑ s, v s ⬝ᵥ M.mulVec (v s) := by
    intro M
    rw [hFv]
    simp only [matDot, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [key3 (fun a b s => v s a * v s b * M a b)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have hswap : ∀ f : Fin n → Fin n → Fin r → ℝ,
      ∑ j, ∑ l, ∑ s, f j l s = ∑ s, ∑ j, ∑ l, f j l s := by
    intro f
    calc ∑ j, ∑ l, ∑ s, f j l s = ∑ j, ∑ s, ∑ l, f j l s :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ s, ∑ j, ∑ l, f j l s := Finset.sum_comm
  simp only [hdot]
  rw [hswap]
  refine Finset.sum_nonneg fun s _ => ?_
  obtain ⟨e₁, e₂, hfr⟩ := exists_tangent_frame (x i) (hx i)
  exact quad_Y3_nonneg m k (fun j => ⟪x i, x j⟫)
    (fun j l => ⟪x j, x l⟫) (fun j => ⟪e₁, x j⟫) (fun j => ⟪e₂, x j⟫)
    (fun j => (hfr (x j) (x j) (hx j) (hx j)).1)
    (fun j l => (hfr (x j) (x l) (hx j) (hx l)).2) (v s)

end TypedRoot

section TypedComb

variable {n : ℕ}

/-- The marginal kernel of root `i` at a pair value `t`. -/
noncomputable def mrg (s : Fin n → ℝ → ℝ → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  s i 1 t t + s i t 1 t + s i t t 1

/-- The constant term of the typed reduction. -/
noncomputable def kap (s : Fin n → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∑ i, s i 1 1 1) / ((n : ℝ) * ((n : ℝ) - 1))

/-- The ordered slack of the typed three-point bound at the ordered triple `(i, j, l)`. -/
noncomputable def os (s : Fin n → ℝ → ℝ → ℝ → ℝ) (H : Fin n → Fin n → ℝ → ℝ) (e : ℝ)
    (τ : Fin n → Fin n → ℝ) (i j l : Fin n) : ℝ :=
  (H i j (τ i j) + H i l (τ i l) + H j l (τ j l)) / 3 - e / (n.choose 2 : ℝ)
    - (((n : ℝ) - 2) * s i (τ i j) (τ i l) (τ j l) + mrg s i (τ i j) + kap s)

theorem dsum_G (hn : 3 ≤ n) (G : Fin n → Fin n → ℝ) (c : ℝ) (hsymm : ∀ i j, G i j = G j i) :
    dsum (fun i j l => (G i j + G i l + G j l) / 3 - c)
      = 2 * ((n : ℝ) - 2) * ∑ i, ∑ j ∈ Finset.Ioi i, G i j
        - c * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hfun : (fun i j l => (G i j + G i l + G j l) / 3 - c)
      = fun i j l => (1 / 3 : ℝ) * (G i j + G i l + G j l) - c := by
    funext i j l; ring
  rw [hfun, dsum_sub, dsum_mul_left, dsum_add, dsum_add,
    dsum_pair12 hn2 G, dsum_pair13 hn2 G, dsum_pair23 hn2 G, dsum_const hn2,
    sum_ne_eq_two_sum_Ioi G hsymm]
  ring

theorem dsum_os_R (hn : 3 ≤ n) (s : Fin n → ℝ → ℝ → ℝ → ℝ)
    (τ : Fin n → Fin n → ℝ) (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1) :
    dsum (fun i j l => ((n : ℝ) - 2) * s i (τ i j) (τ i l) (τ j l) + mrg s i (τ i j) + kap s)
      = ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l) := by
  have hn2 : 2 ≤ n := by omega
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by intro h; linarith
  have hn0 : (n : ℝ) ≠ 0 := by intro h; linarith
  set f : Fin n → Fin n → Fin n → ℝ := fun i j l => s i (τ i j) (τ i l) (τ j l) with hf
  set g : Fin n → Fin n → ℝ := fun i j => mrg s i (τ i j) with hg
  have hgd : ∀ i, g i i = 3 * s i 1 1 1 := by
    intro i
    simp only [hg, mrg, hdiag]
    ring
  have hQ : ∑ i, ∑ j, (if i ≠ j then g i j else 0)
      = ∑ i, ∑ j, g i j - 3 * ∑ i, s i 1 1 1 := by
    simp only [sum_ne_eq_sub, hgd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hall := sum_all_eq (n := n) f
  have e1 : ∑ i, ∑ l, f i i l = ∑ i, ∑ j, s i 1 (τ i j) (τ i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hf, hdiag]
  have e2 : ∑ i, ∑ j, f i j i = ∑ i, ∑ j, s i (τ i j) 1 (τ i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hf, hdiag, ← hsymm i j]
  have e3 : ∑ i, ∑ j, f i j j = ∑ i, ∑ j, s i (τ i j) (τ i j) 1 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hf, hdiag]
  have e4 : ∑ i, f i i i = ∑ i, s i 1 1 1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, hdiag]
  have eg : ∑ i, ∑ j, g i j
      = ∑ i, ∑ j, s i 1 (τ i j) (τ i j) + ∑ i, ∑ j, s i (τ i j) 1 (τ i j)
        + ∑ i, ∑ j, s i (τ i j) (τ i j) 1 := by
    simp only [hg, mrg, Finset.sum_add_distrib]
  have hR : dsum (fun i j l => ((n : ℝ) - 2) * s i (τ i j) (τ i l) (τ j l) + mrg s i (τ i j) + kap s)
      = ((n : ℝ) - 2) * dsum f + dsum (fun i j (_ : Fin n) => g i j)
        + dsum (n := n) (fun _ _ _ => kap s) := by
    have hfun : (fun i j l => ((n : ℝ) - 2) * s i (τ i j) (τ i l) (τ j l) + mrg s i (τ i j) + kap s)
        = fun i j l => (((n : ℝ) - 2) * f i j l + g i j) + kap s := by
      funext i j l
      simp only [hf, hg]
    rw [hfun, dsum_add, dsum_add, dsum_mul_left]
  have hk : kap s * ((n : ℝ) * ((n : ℝ) - 1)) = ∑ i, s i 1 1 1 := by
    simp only [kap]
    field_simp
  rw [hR, dsum_pair12 hn2 g, dsum_const hn2, hQ]
  have hkk : kap s * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
      = ((n : ℝ) - 2) * ∑ i, s i 1 1 1 := by
    rw [← hk]; ring
  rw [hkk]
  have hall' : ∑ i, ∑ j, ∑ l, f i j l
      = dsum f + ∑ i, ∑ j, g i j - 2 * ∑ i, s i 1 1 1 := by
    rw [hall, e1, e2, e3, e4, eg]
    ring
  show _ = ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, f i j l
  rw [hall']
  ring

/-- The exact typed three-point identity. -/
theorem typed_identity (hn : 3 ≤ n) (s : Fin n → ℝ → ℝ → ℝ → ℝ) (H : Fin n → Fin n → ℝ → ℝ)
    (hH : ∀ i j t, H j i t = H i j t) (e : ℝ) (τ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1) :
    dsum (fun i j l => os s H e τ i j l)
      + ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l)
    = 2 * ((n : ℝ) - 2) * (∑ i, ∑ j ∈ Finset.Ioi i, H i j (τ i j) - e) := by
  have hos : (fun i j l => os s H e τ i j l)
      = fun i j l => ((H i j (τ i j) + H i l (τ i l) + H j l (τ j l)) / 3 - e / (n.choose 2 : ℝ))
        - (((n : ℝ) - 2) * s i (τ i j) (τ i l) (τ j l) + mrg s i (τ i j) + kap s) := by
    funext i j l; rfl
  rw [hos, dsum_sub, dsum_G hn (fun i j => H i j (τ i j)) (e / (n.choose 2 : ℝ))
      (fun i j => by simp only [hH, hsymm i j]),
    dsum_os_R hn s τ hsymm hdiag]
  have hc : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by intro h; linarith
  have hn0 : (n : ℝ) ≠ 0 := by intro h; linarith
  rw [hc]
  field_simp
  ring

/-- The six-fold (symmetrised) ordered slack. -/
noncomputable def os6 (s : Fin n → ℝ → ℝ → ℝ → ℝ) (H : Fin n → Fin n → ℝ → ℝ) (e : ℝ)
    (τ : Fin n → Fin n → ℝ) (i j l : Fin n) : ℝ :=
  os s H e τ i j l + os s H e τ i l j + os s H e τ j i l + os s H e τ j l i + os s H e τ l i j
    + os s H e τ l j i

theorem dsum_os6 (f : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f i j l + f i l j + f j i l + f j l i + f l i j + f l j i) = 6 * dsum f := by
  rw [dsum_add, dsum_add, dsum_add, dsum_add, dsum_add]
  have e1 : dsum (fun i j l => f i l j) = dsum f := dsum_swap23 f
  have e2 : dsum (fun i j l => f j i l) = dsum f := dsum_swap12 f
  have e3 : dsum (fun i j l => f j l i) = dsum f := dsum_cyc f
  have e4 : dsum (fun i j l => f l i j) = dsum f := (dsum_cyc (fun i j l => f l i j)).symm
  have e5 : dsum (fun i j l => f l j i) = dsum f := by
    have := dsum_swap12 (fun i j l => f l i j)
    exact this.trans e4
  rw [e1, e2, e3, e4, e5]
  ring

/-- **Typed three-point bound (combinatorial form).** -/
theorem typed_bound_comb (hn : 3 ≤ n) (s : Fin n → ℝ → ℝ → ℝ → ℝ) (H : Fin n → Fin n → ℝ → ℝ)
    (hH : ∀ i j t, H j i t = H i j t) (e : ℝ) (τ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1)
    (hroot : 0 ≤ ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l))
    (hpt : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → 0 ≤ os6 s H e τ i j l) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H i j (τ i j) := by
  have hid := typed_identity hn s H hH e τ hsymm hdiag
  have h6 : 0 ≤ dsum (fun i j l => os s H e τ i j l) := by
    have h0 : 0 ≤ dsum (fun i j l => os6 s H e τ i j l) := dsum_nonneg hpt
    have := dsum_os6 (fun i j l => os s H e τ i j l)
    have h1 : (fun i j l => os6 s H e τ i j l)
        = (fun i j l => os s H e τ i j l + os s H e τ i l j + os s H e τ j i l
            + os s H e τ j l i + os s H e τ l i j + os s H e τ l j i) := by
      funext i j l; rfl
    rw [h1, this] at h0
    linarith
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod : 0 ≤ 2 * ((n : ℝ) - 2) * (∑ i, ∑ j ∈ Finset.Ioi i, H i j (τ i j) - e) := by
    rw [← hid]
    have : 0 ≤ ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l) :=
      mul_nonneg (by linarith) hroot
    linarith
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) - 2) := by linarith
  have := nonneg_of_mul_nonneg_right hprod hpos
  linarith

/-- **Typed three-point bound (geometric form).**  Every root `i` has its own family of PSD
blocks `F i k`; every pair its own minorant `H i j`. -/
theorem typed_bound (hn : 3 ≤ n) (K : ℕ) (m : ℕ → ℕ)
    (F : Fin n → (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hF : ∀ i k, k < K → (F i k).PosSemidef)
    (H : Fin n → Fin n → ℝ → ℝ) (hH : ∀ i j t, H j i t = H i j t) (e : ℝ)
    (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1)
    (hpt : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      0 ≤ os6 (fun i u v t => ∑ k ∈ Finset.range K, matDot (F i k) (Y3 (m k) k u v t)) H e
        (fun i j => ⟪x i, x j⟫) i j l) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H i j ⟪x i, x j⟫ := by
  refine typed_bound_comb hn (fun i u v t => ∑ k ∈ Finset.range K, matDot (F i k) (Y3 (m k) k u v t))
    H hH e (fun i j => ⟪x i, x j⟫) (fun i j => real_inner_comm _ _)
    (fun i => by rw [real_inner_self_eq_norm_sq, hx i]; norm_num) ?_ hpt
  refine Finset.sum_nonneg fun i _ => ?_
  have hswap : ∀ (g : Fin n → Fin n → ℕ → ℝ),
      ∑ j, ∑ l, ∑ k ∈ Finset.range K, g j l k = ∑ k ∈ Finset.range K, ∑ j, ∑ l, g j l k := by
    intro g
    calc ∑ j, ∑ l, ∑ k ∈ Finset.range K, g j l k
        = ∑ j, ∑ k ∈ Finset.range K, ∑ l, g j l k :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ j, ∑ l, g j l k := Finset.sum_comm
  rw [hswap]
  exact Finset.sum_nonneg fun k hk =>
    matDot_root_nonneg (m k) k x hx i (F i k) (hF i k (Finset.mem_range.mp hk))

end TypedComb

end ThreePoint
end ThomsonN5

end Asm_Typed

section Asm_Typed2
open Finset Matrix
open scoped RealInnerProductSpace

namespace ThomsonN5
namespace ThreePoint

/-! # Typed three-point bound with free pair shares

Each triple `{i, j, l}` receives a share `W i j l` of the pair function of `{i, j}` (and
similarly for the constant), so that the total over the triples containing a pair is prescribed.
-/

section TypedComb2

variable {n : ℕ}

/-- The decomposition of the full root sum into distinct triples, marginals and constants. -/
theorem sum_root_decomp (s : Fin n → ℝ → ℝ → ℝ → ℝ) (τ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1) :
    ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l)
      = dsum (fun i j l => s i (τ i j) (τ i l) (τ j l))
        + ∑ i, ∑ j, (if i ≠ j then mrg s i (τ i j) else 0) + ∑ i, s i 1 1 1 := by
  set f : Fin n → Fin n → Fin n → ℝ := fun i j l => s i (τ i j) (τ i l) (τ j l) with hf
  set g : Fin n → Fin n → ℝ := fun i j => mrg s i (τ i j) with hg
  have hgd : ∀ i, g i i = 3 * s i 1 1 1 := by
    intro i
    simp only [hg, mrg, hdiag]
    ring
  have hQ : ∑ i, ∑ j, (if i ≠ j then g i j else 0)
      = ∑ i, ∑ j, g i j - 3 * ∑ i, s i 1 1 1 := by
    simp only [sum_ne_eq_sub, hgd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hall := sum_all_eq (n := n) f
  have e1 : ∑ i, ∑ l, f i i l = ∑ i, ∑ j, s i 1 (τ i j) (τ i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hf, hdiag]
  have e2 : ∑ i, ∑ j, f i j i = ∑ i, ∑ j, s i (τ i j) 1 (τ i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hf, hdiag, ← hsymm i j]
  have e3 : ∑ i, ∑ j, f i j j = ∑ i, ∑ j, s i (τ i j) (τ i j) 1 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hf, hdiag]
  have e4 : ∑ i, f i i i = ∑ i, s i 1 1 1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, hdiag]
  have eg : ∑ i, ∑ j, g i j
      = ∑ i, ∑ j, s i 1 (τ i j) (τ i j) + ∑ i, ∑ j, s i (τ i j) 1 (τ i j)
        + ∑ i, ∑ j, s i (τ i j) (τ i j) 1 := by
    simp only [hg, mrg, Finset.sum_add_distrib]
  have hall' : ∑ i, ∑ j, ∑ l, f i j l
      = dsum f + ∑ i, ∑ j, g i j - 2 * ∑ i, s i 1 1 1 := by
    rw [hall, e1, e2, e3, e4, eg]
    ring
  show ∑ i, ∑ j, ∑ l, f i j l = dsum f + ∑ i, ∑ j, (if i ≠ j then g i j else 0) + ∑ i, s i 1 1 1
  rw [hall', hQ]
  ring

/-- The sum over ordered distinct triples of a pair share. -/
theorem dsum_share (W : Fin n → Fin n → Fin n → ℝ → ℝ) (τ : Fin n → Fin n → ℝ)
    (Ht : Fin n → Fin n → ℝ → ℝ)
    (hW : ∀ i j, i ≠ j → ∀ t, ∑ l, (if i ≠ l ∧ j ≠ l then W i j l t else 0) = Ht i j t) :
    dsum (fun i j l => W i j l (τ i j))
      = ∑ i, ∑ j, (if i ≠ j then Ht i j (τ i j) else 0) := by
  unfold dsum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [if_pos hij, ← hW i j hij (τ i j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : i ≠ l ∧ j ≠ l
    · rw [if_pos h1, if_pos ⟨hij, h1⟩]
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]

/-- **Typed three-point bound with free shares (combinatorial form).** -/
theorem typed_bound_comb2 (hn : 3 ≤ n) (s : Fin n → ℝ → ℝ → ℝ → ℝ)
    (H : Fin n → Fin n → ℝ → ℝ) (hH : ∀ i j t, H j i t = H i j t) (e : ℝ)
    (τ : Fin n → Fin n → ℝ) (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1)
    (W : Fin n → Fin n → Fin n → ℝ → ℝ) (c : Fin n → Fin n → Fin n → ℝ)
    (hW : ∀ i j, i ≠ j → ∀ t, ∑ l, (if i ≠ l ∧ j ≠ l then W i j l t else 0)
      = H i j t - mrg s i t - mrg s j t)
    (hc : dsum c = 6 * (e + ∑ i, s i 1 1 1))
    (hroot : 0 ≤ ∑ i, ∑ j, ∑ l, s i (τ i j) (τ i l) (τ j l))
    (hpt : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      0 ≤ W i j l (τ i j) + W i l j (τ i l) + W j l i (τ j l) - c i j l
        - (s i (τ i j) (τ i l) (τ j l) + s i (τ i l) (τ i j) (τ l j)
          + s j (τ j i) (τ j l) (τ i l) + s j (τ j l) (τ j i) (τ l i)
          + s l (τ l i) (τ l j) (τ i j) + s l (τ l j) (τ l i) (τ j i))) :
    e ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H i j (τ i j) := by
  set f : Fin n → Fin n → Fin n → ℝ := fun i j l => s i (τ i j) (τ i l) (τ j l) with hf
  set g : Fin n → Fin n → Fin n → ℝ := fun i j l => W i j l (τ i j) with hg
  have h0 : 0 ≤ dsum (fun i j l => (g i j l + g i l j + g j l i) - c i j l
      - (f i j l + f i l j + f j i l + f j l i + f l i j + f l j i)) := by
    refine dsum_nonneg fun i j l hij hil hjl => ?_
    have := hpt i j l hij hil hjl
    simp only [hf, hg, hsymm l j, hsymm l i, hsymm j i] at this ⊢
    linarith
  rw [dsum_sub, dsum_sub, dsum_add, dsum_add, dsum_swap23 g, dsum_cyc g, dsum_os6 f, hc] at h0
  have hg' : dsum g = ∑ i, ∑ j, (if i ≠ j then (H i j (τ i j) - mrg s i (τ i j)
      - mrg s j (τ i j)) else 0) :=
    dsum_share W τ (fun i j t => H i j t - mrg s i t - mrg s j t) hW
  have hdec := sum_root_decomp s τ hsymm hdiag
  have hHH : ∑ i, ∑ j, (if i ≠ j then H i j (τ i j) else 0)
      = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, H i j (τ i j) :=
    sum_ne_eq_two_sum_Ioi (fun i j => H i j (τ i j)) (fun i j => by rw [hH, hsymm])
  have hM : ∑ i, ∑ j, (if i ≠ j then mrg s j (τ i j) else 0)
      = ∑ i, ∑ j, (if i ≠ j then mrg s i (τ i j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · have h' : j ≠ i := fun e => h e.symm
      rw [if_pos h, if_pos h', hsymm]
  have hsplit : ∑ i, ∑ j, (if i ≠ j then (H i j (τ i j) - mrg s i (τ i j) - mrg s j (τ i j)) else 0)
      = ∑ i, ∑ j, (if i ≠ j then H i j (τ i j) else 0)
        - ∑ i, ∑ j, (if i ≠ j then mrg s i (τ i j) else 0)
        - ∑ i, ∑ j, (if i ≠ j then mrg s j (τ i j) else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hg', hsplit, hHH, hM] at h0
  linarith

end TypedComb2

end ThreePoint
end ThomsonN5

end Asm_Typed2

