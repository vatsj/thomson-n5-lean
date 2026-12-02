import ThomsonN5.Base

/-! Ported verbatim from the N = 7 package (Solution.lean lines 514-1583); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN M1 -/
namespace ThreePoint

open Finset Matrix
open scoped RealInnerProductSpace

/-! # Bachoc–Vallentin three-point positivity on `S²` (any block size, any `k`)

`Q3 k u v t = ((1-u²)(1-v²))^{k/2} T_k((t-uv)/√((1-u²)(1-v²)))` via the Chebyshev recursion.
-/

/-- `Q_k(u,v,t)`: `Q_0 = 1`, `Q_1 = t - uv`,
`Q_{k+2} = 2 (t-uv) Q_{k+1} - (1-u²)(1-v²) Q_k`. -/
noncomputable def Q3 : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, u, v, t => t - u * v
  | k + 2, u, v, t =>
      2 * (t - u * v) * Q3 (k + 1) u v t - (1 - u ^ 2) * (1 - v ^ 2) * Q3 k u v t

/-- `Y_k(u,v,t)_{ab} = uᵃ vᵇ Q_k(u,v,t)`, `a, b < m`. -/
noncomputable def Y3 (m k : ℕ) (u v t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => u ^ (a : ℕ) * v ^ (b : ℕ) * Q3 k u v t

/-- The Bachoc–Vallentin matrix `S_k = (1/6) Σ_{σ ∈ S₃} Y_k ∘ σ`, symmetric in `(u,v,t)`. -/
noncomputable def S3 (m k : ℕ) (u v t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 6 : ℝ) •
    (Y3 m k u v t + Y3 m k u t v + Y3 m k v u t + Y3 m k v t u + Y3 m k t u v + Y3 m k t v u)

/-- The Frobenius pairing `⟨A, B⟩ = Σ_{ab} A_{ab} B_{ab}`. -/
def matDot {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : ℝ := ∑ a, ∑ b, A a b * B a b

theorem S3_swap12 (m k : ℕ) (u v t : ℝ) : S3 m k u v t = S3 m k v u t := by
  ext i j
  simp only [S3, Y3, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
  ring

theorem S3_swap23 (m k : ℕ) (u v t : ℝ) : S3 m k u v t = S3 m k u t v := by
  ext i j
  simp only [S3, Y3, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-! ### Addition theorem (de Moivre) -/

theorem Q3_eq_re (u v t : ℝ) (z z' : ℂ)
    (hu : 1 - u ^ 2 = Complex.normSq z) (hv : 1 - v ^ 2 = Complex.normSq z')
    (ht : t - u * v = (z * (starRingEnd ℂ) z').re) (k : ℕ) :
    Q3 k u v t = ((z * (starRingEnd ℂ) z') ^ k).re := by
  set w : ℂ := z * (starRingEnd ℂ) z' with hw
  have hnw : Complex.normSq w = (1 - u ^ 2) * (1 - v ^ 2) := by
    rw [hw, map_mul, Complex.normSq_conj, hu, hv]
  have hrec : w * w = (2 * w.re : ℝ) * w - (Complex.normSq w : ℝ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have key : ∀ k, Q3 k u v t = (w ^ k).re ∧ Q3 (k + 1) u v t = (w ^ (k + 1)).re := by
    intro k
    induction k with
    | zero => simp [Q3, ht]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : w ^ (k + 2) = ((2 * w.re : ℝ) : ℂ) * w ^ (k + 1) - (Complex.normSq w : ℝ) * w ^ k := by
        have : w ^ (k + 2) = w ^ k * (w * w) := by ring
        rw [this, hrec]; ring
      show Q3 (k + 2) u v t = (w ^ (k + 2)).re
      rw [h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hnw, ← ih.1, ← ih.2, ← ht]
      simp only [Q3]
  exact (key k).1

/-- The quadratic form of `Σ_{j,l} Y_k` at a fixed centre is a sum of two squares. -/
theorem quad_Y3_nonneg (m k : ℕ) {n : ℕ} (u : Fin n → ℝ) (t : Fin n → Fin n → ℝ)
    (a b : Fin n → ℝ) (hu : ∀ j, 1 - u j ^ 2 = a j ^ 2 + b j ^ 2)
    (ht : ∀ j l, t j l - u j * u l = a j * a l + b j * b l)
    (w : Fin m → ℝ) :
    0 ≤ ∑ j, ∑ l, w ⬝ᵥ (Y3 m k (u j) (u l) (t j l)).mulVec w := by
  set z : Fin n → ℂ := fun j => ⟨a j, b j⟩ with hz
  have hQ : ∀ j l, Q3 k (u j) (u l) (t j l)
      = ((z j) ^ k).re * ((z l) ^ k).re + ((z j) ^ k).im * ((z l) ^ k).im := by
    intro j l
    rw [Q3_eq_re (u j) (u l) (t j l) (z j) (z l)
      (by rw [hu j]; simp [hz, Complex.normSq_apply, sq])
      (by rw [hu l]; simp [hz, Complex.normSq_apply, sq])
      (by simp [hz, ht])]
    rw [mul_pow, Complex.mul_re, ← map_pow, Complex.conj_re, Complex.conj_im]
    ring
  have key : ∀ j l, w ⬝ᵥ (Y3 m k (u j) (u l) (t j l)).mulVec w
      = (∑ p, w p * u j ^ (p : ℕ)) * (∑ p, w p * u l ^ (p : ℕ))
        * (((z j) ^ k).re * ((z l) ^ k).re + ((z j) ^ k).im * ((z l) ^ k).im) := by
    intro j l
    rw [← hQ j l]
    simp only [dotProduct, mulVec, Y3, Matrix.of_apply]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [key]
  have hsq : ∀ (g c s : Fin n → ℝ), ∑ j, ∑ l, g j * g l * (c j * c l + s j * s l)
      = (∑ j, g j * c j) ^ 2 + (∑ j, g j * s j) ^ 2 := by
    intro g c s
    simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsq (fun j => ∑ p, w p * u j ^ (p : ℕ)) (fun j => ((z j) ^ k).re) (fun j => ((z j) ^ k).im)]
  positivity

/-- Relabelling lemmas for triple sums. -/
theorem tsum_swap12 {ι : Type*} [Fintype ι] (g : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ l, g i j l = ∑ i, ∑ j, ∑ l, g j i l := by
  rw [Finset.sum_comm]

theorem tsum_swap23 {ι : Type*} [Fintype ι] (g : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ l, g i j l = ∑ i, ∑ j, ∑ l, g i l j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The symmetrised triple sum equals the unsymmetrised one. -/
theorem sum_S3_eq_sum_Y3 (m k : ℕ) {n : ℕ} (t : Fin n → Fin n → ℝ) (hsym : ∀ i j, t j i = t i j)
    (w : Fin m → ℝ) :
    ∑ i, ∑ j, ∑ l, w ⬝ᵥ (S3 m k (t i j) (t i l) (t j l)).mulVec w
      = ∑ i, ∑ j, ∑ l, w ⬝ᵥ (Y3 m k (t i j) (t i l) (t j l)).mulVec w := by
  set Φ : Fin n → Fin n → Fin n → ℝ :=
    fun i j l => w ⬝ᵥ (Y3 m k (t i j) (t i l) (t j l)).mulVec w with hΦ
  have expand : ∀ i j l, w ⬝ᵥ (S3 m k (t i j) (t i l) (t j l)).mulVec w
      = (1 / 6 : ℝ) * (Φ i j l + Φ j i l + Φ i l j + Φ l i j + Φ j l i + Φ l j i) := by
    intro i j l
    simp only [S3, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, hΦ, hsym]
  have e1 : ∑ i, ∑ j, ∑ l, Φ j i l = ∑ i, ∑ j, ∑ l, Φ i j l := (tsum_swap12 Φ).symm
  have e2 : ∑ i, ∑ j, ∑ l, Φ i l j = ∑ i, ∑ j, ∑ l, Φ i j l := (tsum_swap23 Φ).symm
  have e3 : ∑ i, ∑ j, ∑ l, Φ l i j = ∑ i, ∑ j, ∑ l, Φ i j l := by
    rw [tsum_swap23 (fun i j l => Φ l i j)]; exact (tsum_swap12 Φ).symm
  have e4 : ∑ i, ∑ j, ∑ l, Φ j l i = ∑ i, ∑ j, ∑ l, Φ i j l := by
    rw [tsum_swap12 (fun i j l => Φ j l i)]; exact (tsum_swap23 Φ).symm
  have e5 : ∑ i, ∑ j, ∑ l, Φ l j i = ∑ i, ∑ j, ∑ l, Φ i j l := by
    rw [tsum_swap12 (fun i j l => Φ l j i), tsum_swap23 (fun i j l => Φ l i j)]
    exact (tsum_swap12 Φ).symm
  simp only [expand, ← Finset.mul_sum, Finset.sum_add_distrib, e1, e2, e3, e4, e5]
  ring

/-- Every unit vector of `ℝ³` has an orthonormal frame of its orthogonal complement, giving
tangent-plane coordinates with Parseval's identity: extend `{x}` to an orthonormal basis. -/
theorem exists_tangent_frame (x : R3) (hx : ‖x‖ = 1) :
    ∃ e₁ e₂ : R3, ∀ y z : R3, ‖y‖ = 1 → ‖z‖ = 1 →
      (1 - ⟪x, y⟫ ^ 2 = ⟪e₁, y⟫ ^ 2 + ⟪e₂, y⟫ ^ 2) ∧
      (⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫ = ⟪e₁, y⟫ * ⟪e₁, z⟫ + ⟪e₂, y⟫ * ⟪e₂, z⟫) := by
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  let v : Fin 3 → R3 := fun _ => x
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by
      have hi := i.2; have hj := j.2
      simp only [Set.mem_singleton_iff] at hi hj
      rw [hi, hj])
    subst hij
    simp [Set.domRestrict, v, real_inner_self_eq_norm_sq, hx]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  have hb0 : b 0 = x := hb 0 (Set.mem_singleton 0)
  refine ⟨b 1, b 2, fun y z hy hz => ?_⟩
  have P := b.sum_inner_mul_inner y z
  have Py := b.sum_inner_mul_inner y y
  rw [Fin.sum_univ_three, hb0] at P Py
  rw [real_inner_self_eq_norm_sq, hy] at Py
  have c1 : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm _ _
  have c2 : ⟪y, b 1⟫ = ⟪b 1, y⟫ := real_inner_comm _ _
  have c3 : ⟪y, b 2⟫ = ⟪b 2, y⟫ := real_inner_comm _ _
  rw [c1, c2, c3] at P Py
  constructor
  · linear_combination -Py
  · linear_combination -P

/-- **Bachoc–Vallentin positivity for `S²`.** For unit vectors `x i`, the moment matrix
`Σ_{i,j,l} S_k(⟨xᵢ,xⱼ⟩, ⟨xᵢ,x_l⟩, ⟨xⱼ,x_l⟩)` is positive semidefinite (as a quadratic form). -/
theorem bv_positivity (m k : ℕ) {n : ℕ} (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) (w : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ l, w ⬝ᵥ (S3 m k ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫).mulVec w := by
  have hsym : ∀ i j, ⟪x j, x i⟫ = ⟪x i, x j⟫ := fun i j => real_inner_comm _ _
  have e := sum_S3_eq_sum_Y3 m k (fun i j => ⟪x i, x j⟫) hsym w
  beta_reduce at e
  rw [e]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨e₁, e₂, hfr⟩ := exists_tangent_frame (x i) (hx i)
  exact quad_Y3_nonneg m k (fun j => ⟪x i, x j⟫)
    (fun j l => ⟪x j, x l⟫) (fun j => ⟪e₁, x j⟫) (fun j => ⟪e₂, x j⟫)
    (fun j => (hfr (x j) (x j) (hx j) (hx j)).1)
    (fun j l => (hfr (x j) (x l) (hx j) (hx l)).2) w

/-- Pairing of a PSD matrix with the moment matrix is nonnegative. -/
theorem matDot_moment_nonneg (m k : ℕ) {n : ℕ} (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1)
    (F : Matrix (Fin m) (Fin m) ℝ) (hF : F.PosSemidef) :
    0 ≤ ∑ i, ∑ j, ∑ l, matDot F (S3 m k ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫) := by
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
    simp only [matDot, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_trivial,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [key3 (fun a b s => v s a * v s b * M a b)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have hswap : ∀ f : Fin n → Fin n → Fin n → Fin r → ℝ,
      ∑ i, ∑ j, ∑ l, ∑ s, f i j l s = ∑ s, ∑ i, ∑ j, ∑ l, f i j l s := by
    intro f
    calc ∑ i, ∑ j, ∑ l, ∑ s, f i j l s
        = ∑ i, ∑ j, ∑ s, ∑ l, f i j l s :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ j, ∑ l, f i j l s := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s, ∑ i, ∑ j, ∑ l, f i j l s := Finset.sum_comm
  simp only [hdot]
  rw [hswap]
  exact Finset.sum_nonneg fun s _ => bv_positivity m k x hx (v s)

/-! ### Combinatorics of ordered triple sums -/

section Comb

variable {n : ℕ}

/-- Sum over ordered triples of pairwise distinct indices. -/
def dsum (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0

theorem sum_all_eq (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ l, f i j l
      = dsum f + ∑ i, ∑ l, f i i l + ∑ i, ∑ j, f i j i + ∑ i, ∑ j, f i j j
          - 2 * ∑ i, f i i i := by
  have pt : ∀ i j l, f i j l
      = (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0) + (if i = j then f i j l else 0)
        + (if i = l then f i j l else 0) + (if j = l then f i j l else 0)
        - 2 * (if i = j then (if j = l then f i j l else 0) else 0) := by
    intro i j l
    by_cases h1 : i = j <;> by_cases h2 : i = l <;> by_cases h3 : j = l <;> simp_all <;> ring
  have e1 : ∑ i, ∑ j, ∑ l, (if i = j then f i j l else 0) = ∑ i, ∑ l, f i i l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  have e2 : ∑ i, ∑ j, ∑ l, (if i = l then f i j l else 0) = ∑ i, ∑ j, f i j i := by
    simp [Finset.sum_ite_eq]
  have e3 : ∑ i, ∑ j, ∑ l, (if j = l then f i j l else 0) = ∑ i, ∑ j, f i j j := by
    simp [Finset.sum_ite_eq]
  have e4 : ∑ i, ∑ j, ∑ l, (if i = j then (if j = l then f i j l else 0) else 0)
      = ∑ i, f i i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  calc ∑ i, ∑ j, ∑ l, f i j l
      = ∑ i, ∑ j, ∑ l, ((if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0) + (if i = j then f i j l else 0)
        + (if i = l then f i j l else 0) + (if j = l then f i j l else 0)
        - 2 * (if i = j then (if j = l then f i j l else 0) else 0)) := by
          simp only [← pt]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3, e4]
      rfl

end Comb

section Comb2

variable {n : ℕ}

theorem dsum_mono {f g : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → f i j l ≤ g i j l) : dsum f ≤ dsum g := by
  unfold dsum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  split_ifs with hc
  · exact h i j l hc.1 hc.2.1 hc.2.2
  · exact le_rfl

theorem dsum_add (f g : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f i j l + g i j l) = dsum f + dsum g := by
  unfold dsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem dsum_sub (f g : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f i j l - g i j l) = dsum f - dsum g := by
  unfold dsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem dsum_mul_left (c : ℝ) (f : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => c * f i j l) = c * dsum f := by
  unfold dsum
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem dsum_swap23 (f : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f i l j) = dsum f := by
  unfold dsum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : i ≠ a ∧ i ≠ b ∧ a ≠ b
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨h2, h1, h3.symm⟩

theorem dsum_cyc (f : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f j l i) = dsum f := by
  unfold dsum
  calc ∑ i, ∑ j, ∑ l, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f j l i else 0)
      = ∑ j, ∑ i, ∑ l, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f j l i else 0) := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f j l i else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · rw [ite_eq_left ⟨h.2.1.symm, h.2.2.symm, h.1⟩, ite_eq_left h]
      · rw [ite_eq_right, ite_eq_right h]
        rintro ⟨h1, h2, h3⟩
        exact h ⟨h3, h1.symm, h2.symm⟩

theorem card_third (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ.filter fun l : Fin n => i ≠ j ∧ i ≠ l ∧ j ≠ l).card = n - 2 := by
  have h : (Finset.univ.filter fun l : Fin n => i ≠ j ∧ i ≠ l ∧ j ≠ l)
      = (Finset.univ.erase i).erase j := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨fun h => h3 h.symm, fun h => h2 h.symm, trivial⟩
    · rintro ⟨h3, h2, _⟩
      exact ⟨hij, fun h => h2 h.symm, fun h => h3 h.symm⟩
  rw [h, Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem dsum_pair12 (hn : 2 ≤ n) (g : Fin n → Fin n → ℝ) :
    dsum (fun i j _ => g i j)
      = ((n : ℝ) - 2) * ∑ i, ∑ j, (if i ≠ j then g i j else 0) := by
  unfold dsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_left hij, ← Finset.sum_filter, Finset.sum_const, card_third hn i j hij, nsmul_eq_mul]
    push_cast [Nat.cast_sub hn]
    ring

theorem dsum_pair13 (hn : 2 ≤ n) (g : Fin n → Fin n → ℝ) :
    dsum (fun i _ l => g i l)
      = ((n : ℝ) - 2) * ∑ i, ∑ j, (if i ≠ j then g i j else 0) :=
  (dsum_swap23 (fun i j _ => g i j)).trans (dsum_pair12 hn g)

theorem dsum_pair23 (hn : 2 ≤ n) (g : Fin n → Fin n → ℝ) :
    dsum (fun _ j l => g j l)
      = ((n : ℝ) - 2) * ∑ i, ∑ j, (if i ≠ j then g i j else 0) :=
  (dsum_cyc (fun i j _ => g i j)).trans (dsum_pair12 hn g)

theorem dsum_const (hn : 2 ≤ n) (c : ℝ) :
    dsum (n := n) (fun _ _ _ => c) = c * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  rw [dsum_pair12 hn (fun _ _ => c)]
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (if i ≠ j then c else 0) = c * ((n : ℝ) - 1) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne,
      Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Comb2

section Comb3

variable {n : ℕ}

theorem sum_ne_eq_two_sum_Ioi (h : Fin n → Fin n → ℝ) (hsymm : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, (if i ≠ j then h i j else 0) = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, h i j := by
  have step1 : ∀ i : Fin n, ∑ j, (if i ≠ j then h i j else 0)
      = ∑ j, (if i < j then h i j else 0) + ∑ j, (if j < i then h i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · simp [heq]
    · simp [hgt, hgt.ne', not_lt_of_gt hgt]
  have hI : ∀ i : Fin n, ∑ j, (if i < j then h i j else 0) = ∑ j ∈ Finset.Ioi i, h i j := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  simp only [step1, Finset.sum_add_distrib, hI]
  have h2 : ∑ i : Fin n, ∑ j, (if j < i then h i j else 0)
      = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, h i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
    exact Finset.sum_congr rfl fun i _ => hsymm i j
  rw [h2]
  ring

end Comb3

section Comb4

variable {n : ℕ}

/-- The scalar reduced kernel: the marginal terms are chosen so that the sum over ordered
distinct triples is `(n - 2)` times the sum over all triples. -/
noncomputable def Rs (s : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (u v t : ℝ) : ℝ :=
  ((n : ℝ) - 2) * s u v t + (s u u 1 + s v v 1 + s t t 1) + s 1 1 1 / ((n : ℝ) - 1)

theorem sum_ne_eq_sub (a : Fin n → ℝ) (i : Fin n) :
    ∑ j, (if i ≠ j then a j else 0) = ∑ j, a j - a i := by
  have h1 : ∑ j, a j = ∑ j, (if i ≠ j then a j else 0) + ∑ j, (if i = j then a j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h]
  rw [h1, Finset.sum_ite_eq]
  simp

theorem dsum_Rs (hn : 3 ≤ n) (s : ℝ → ℝ → ℝ → ℝ)
    (hs12 : ∀ u v t, s u v t = s v u t) (hs23 : ∀ u v t, s u v t = s u t v)
    (τ : Fin n → Fin n → ℝ) (hsymm : ∀ i j, τ i j = τ j i) (hdiag : ∀ i, τ i i = 1) :
    dsum (fun i j l => Rs s n (τ i j) (τ i l) (τ j l))
      = ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s (τ i j) (τ i l) (τ j l) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    intro h
    linarith
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n → ℝ, ∀ i j, g i j = s (τ i j) (τ i j) 1 :=
    ⟨fun i j => s (τ i j) (τ i j) 1, fun _ _ => rfl⟩
  have hgd : ∀ i, g i i = s 1 1 1 := by intro i; rw [hg, hdiag]
  have hQ : ∑ i, ∑ j, (if i ≠ j then g i j else 0)
      = ∑ i, ∑ j, g i j - (n : ℝ) * s 1 1 1 := by
    simp only [sum_ne_eq_sub, hgd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hall := sum_all_eq (n := n) (fun i j l => s (τ i j) (τ i l) (τ j l))
  have e1 : ∑ i, ∑ l, s (τ i i) (τ i l) (τ i l) = ∑ i, ∑ j, g i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hdiag i, hs12 1 (τ i l) (τ i l), hs23 (τ i l) 1 (τ i l), hg]
  have e2 : ∑ i, ∑ j, s (τ i j) (τ i i) (τ j i) = ∑ i, ∑ j, g i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdiag i, hsymm j i, hs23 (τ i j) 1 (τ i j), hg]
  have e3 : ∑ i, ∑ j, s (τ i j) (τ i j) (τ j j) = ∑ i, ∑ j, g i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdiag j, hg]
  have e4 : ∑ i, s (τ i i) (τ i i) (τ i i) = (n : ℝ) * s 1 1 1 := by
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : dsum (fun i j l => Rs s n (τ i j) (τ i l) (τ j l))
      = ((n : ℝ) - 2) * dsum (fun i j l => s (τ i j) (τ i l) (τ j l))
        + (dsum (fun i j _ => g i j) + dsum (fun i _ l => g i l) + dsum (fun _ j l => g j l))
        + dsum (n := n) (fun _ _ _ => s 1 1 1 / ((n : ℝ) - 1)) := by
    have hfun : (fun i j l => Rs s n (τ i j) (τ i l) (τ j l))
        = fun i j l => (((n : ℝ) - 2) * s (τ i j) (τ i l) (τ j l) + (g i j + g i l + g j l))
            + s 1 1 1 / ((n : ℝ) - 1) := by
      funext i j l
      simp only [Rs, hg]
    rw [hfun, dsum_add, dsum_add, dsum_mul_left, dsum_add, dsum_add]
  rw [hR, dsum_pair12 hn2, dsum_pair13 hn2, dsum_pair23 hn2, dsum_const hn2, hQ, hall, e1, e2, e3,
    e4]
  field_simp
  ring

theorem dsum_H (hn : 3 ≤ n) (H : ℝ → ℝ) (c : ℝ) (τ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, τ i j = τ j i) :
    dsum (fun i j l => (H (τ i j) + H (τ i l) + H (τ j l)) / 3 - c)
      = 2 * ((n : ℝ) - 2) * ∑ i, ∑ j ∈ Finset.Ioi i, H (τ i j)
        - c * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hfun : (fun i j l => (H (τ i j) + H (τ i l) + H (τ j l)) / 3 - c)
      = fun i j l => (1 / 3 : ℝ) * (H (τ i j) + H (τ i l) + H (τ j l)) - c := by
    funext i j l; ring
  rw [hfun, dsum_sub, dsum_mul_left, dsum_add, dsum_add,
    dsum_pair12 hn2 (fun i j => H (τ i j)), dsum_pair13 hn2 (fun i j => H (τ i j)),
    dsum_pair23 hn2 (fun i j => H (τ i j)), dsum_const hn2,
    sum_ne_eq_two_sum_Ioi (fun i j => H (τ i j)) (fun i j => by rw [hsymm])]
  ring

end Comb4

section Final

variable {n : ℕ}

theorem dsum_nonneg {f : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → 0 ≤ f i j l) : 0 ≤ dsum f := by
  unfold dsum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ?_
  split_ifs with hc
  · exact h i j l hc.1 hc.2.1 hc.2.2
  · exact le_rfl

theorem inner_coords (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem normsq_coords (x : R3) (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have := real_inner_self_eq_norm_sq x
  rw [hx, inner_coords] at this
  nlinarith [this]

/-- The Gram determinant of three unit vectors in `ℝ³` is a square, hence nonnegative. -/
theorem gram_det_nonneg (x y z : R3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ - ⟪x, y⟫ ^ 2 - ⟪x, z⟫ ^ 2 - ⟪y, z⟫ ^ 2 := by
  have hx' := normsq_coords x hx; have hy' := normsq_coords y hy; have hz' := normsq_coords z hz
  rw [inner_coords, inner_coords, inner_coords]
  have key : 1 + 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2)
        * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2
        - (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) ^ 2 - (y 0 * z 0 + y 1 * z 1 + y 2 * z 2) ^ 2
      = (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0)
          + x 2 * (y 0 * z 1 - y 1 * z 0)) ^ 2 := by
    linear_combination
      (2*y 0^2*z 0^2 - y 0^2 + 2*y 0*y 1*z 0*z 1 + 2*y 0*y 2*z 0*z 2 - y 1^2*z 2^2
        + 2*y 1*y 2*z 1*z 2 - y 2^2*z 1^2 - z 0^2) * hx'
      + (2*x 0*x 1*z 0*z 1 + 2*x 0*x 2*z 0*z 2 - 2*x 1^2*z 0^2 - x 1^2*z 2^2 + x 1^2
        + 2*x 1*x 2*z 1*z 2 - 2*x 2^2*z 0^2 - x 2^2*z 1^2 + x 2^2 + z 0^2 - 1) * hy'
      + (2*x 0*x 1*y 0*y 1 + 2*x 0*x 2*y 0*y 2 + 2*x 1^2*y 1^2 + x 1^2*y 2^2 - x 1^2
        + 2*x 1*x 2*y 1*y 2 + x 2^2*y 1^2 + 2*x 2^2*y 2^2 - x 2^2 - y 1^2 - y 2^2) * hz'
  rw [key]; positivity

/-- The region of triples `(u, v, t)` of inner products of three unit vectors of `ℝ³`
(Gram matrix positive semidefinite). -/
def GramOK (u v t : ℝ) : Prop :=
  u ^ 2 ≤ 1 ∧ v ^ 2 ≤ 1 ∧ t ^ 2 ≤ 1 ∧ 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2

theorem gramOK_inner (x y z : R3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    GramOK ⟪x, y⟫ ⟪x, z⟫ ⟪y, z⟫ := by
  have h1 : ∀ a b : R3, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ ^ 2 ≤ 1 := by
    intro a b ha hb
    have := abs_real_inner_le_norm a b
    rw [ha, hb, mul_one] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  refine ⟨h1 x y hx hy, h1 x z hx hz, h1 y z hy hz, ?_⟩
  have := gram_det_nonneg x y z hx hy hz
  linarith

theorem matDot_add {m : ℕ} (F A B : Matrix (Fin m) (Fin m) ℝ) :
    matDot F (A + B) = matDot F A + matDot F B := by
  simp only [matDot, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem matDot_smul {m : ℕ} (F A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    matDot F (c • A) = c * matDot F A := by
  simp only [matDot, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The reduced matrix kernel `R_k` for `n` points. -/
noncomputable def Rk (n m k : ℕ) (u v t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((n : ℝ) - 2) • S3 m k u v t + (S3 m k u u 1 + S3 m k v v 1 + S3 m k t t 1)
    + (1 / ((n : ℝ) - 1)) • S3 m k 1 1 1

theorem matDot_Rk {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (n k : ℕ) (u v t : ℝ) :
    matDot F (Rk n m k u v t) = Rs (fun u v t => matDot F (S3 m k u v t)) n u v t := by
  simp only [Rk, Rs, matDot_add, matDot_smul]
  ring

theorem sum_matDot_Rk (K n : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (u v t : ℝ) :
    ∑ k ∈ Finset.range K, matDot (F k) (Rk n (m k) k u v t)
      = Rs (fun u v t => ∑ k ∈ Finset.range K, matDot (F k) (S3 (m k) k u v t)) n u v t := by
  simp only [matDot_Rk, Rs, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]

theorem sum4_swap {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : ι → ι → ι → κ → ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ k ∈ s, f i j l k = ∑ k ∈ s, ∑ i, ∑ j, ∑ l, f i j l k := by
  calc ∑ i, ∑ j, ∑ l, ∑ k ∈ s, f i j l k
      = ∑ i, ∑ j, ∑ k ∈ s, ∑ l, f i j l k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ k ∈ s, ∑ j, ∑ l, f i j l k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ s, ∑ i, ∑ j, ∑ l, f i j l k := Finset.sum_comm

/-- The exact three-point identity. -/
theorem three_point_identity (hn : 3 ≤ n) (s : ℝ → ℝ → ℝ → ℝ)
    (hs12 : ∀ u v t, s u v t = s v u t) (hs23 : ∀ u v t, s u v t = s u t v)
    (H : ℝ → ℝ) (e : ℝ) (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) :
    dsum (fun i j l => ((H ⟪x i, x j⟫ + H ⟪x i, x l⟫ + H ⟪x j, x l⟫) / 3
        - e / (n.choose 2 : ℝ)) - Rs s n ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫)
      + ((n : ℝ) - 2) * ∑ i, ∑ j, ∑ l, s ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫
    = 2 * ((n : ℝ) - 2) * (∑ i, ∑ j ∈ Finset.Ioi i, H ⟪x i, x j⟫ - e) := by
  have hsymm : ∀ i j, ⟪x i, x j⟫ = ⟪x j, x i⟫ := fun i j => (real_inner_comm _ _).symm
  have hdiag : ∀ i, ⟪x i, x i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i]; norm_num
  rw [dsum_sub, dsum_Rs hn s hs12 hs23 (fun i j => ⟪x i, x j⟫) hsymm hdiag,
    dsum_H hn H (e / (n.choose 2 : ℝ)) (fun i j => ⟪x i, x j⟫) hsymm]
  have hc : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by intro h; linarith
  have hn0 : (n : ℝ) ≠ 0 := by intro h; linarith
  rw [hc]
  field_simp
  ring

/-- **Three-point bound.** -/
theorem three_point_bound (hn : 3 ≤ n) (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    (H : ℝ → ℝ) (e : ℝ)
    (hpt : ∀ u v t : ℝ, GramOK u v t →
      ∑ k ∈ Finset.range K, matDot (F k) (Rk n (m k) k u v t)
        ≤ (H u + H v + H t) / 3 - e / (n.choose 2 : ℝ))
    (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1) :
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
    refine dsum_nonneg fun i j l _ _ _ => ?_
    have := hpt _ _ _ (gramOK_inner (x i) (x j) (x l) (hx i) (hx j) (hx l))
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

end Final

/-! ### The kernels at the diagonal `(1,1,1)` -/

theorem Q3_one_succ (k : ℕ) : Q3 (k + 1) 1 1 1 = 0 := by
  rcases k with _ | k
  · simp [Q3]
  · simp [Q3]

theorem S3_one_succ (m k : ℕ) : S3 m (k + 1) 1 1 1 = 0 := by
  ext a b
  simp [S3, Y3, Q3_one_succ]

theorem S3_one_zero (m : ℕ) : S3 m 0 1 1 1 = Matrix.of fun _ _ => 1 := by
  ext a b
  simp [S3, Y3, Q3]
  ring

section FinalZ

variable {n : ℕ}

/-- **Three-point bound with an extra zero-sum term.**  Same as `three_point_bound`, but the
pointwise inequality may use an additional function `Z` whose ordered-triple sum vanishes on `x`
(for instance the stationarity identities of a critical configuration). -/
theorem three_point_bound_Z (hn : 3 ≤ n) (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    (H : ℝ → ℝ) (e : ℝ) (Z : ℝ → ℝ → ℝ → ℝ)
    (hpt : ∀ u v t : ℝ, GramOK u v t →
      ∑ k ∈ Finset.range K, matDot (F k) (Rk n (m k) k u v t) + Z u v t
        ≤ (H u + H v + H t) / 3 - e / (n.choose 2 : ℝ))
    (x : Fin n → R3) (hx : ∀ i, ‖x i‖ = 1)
    (hZ : dsum (fun i j l => Z ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫) = 0) :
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
    have h1 : 0 ≤ dsum (fun i j l => (((H ⟪x i, x j⟫ + H ⟪x i, x l⟫ + H ⟪x j, x l⟫) / 3
        - e / (n.choose 2 : ℝ)) - Rs s n ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫)
        - Z ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫) := by
      refine dsum_nonneg fun i j l _ _ _ => ?_
      have := hpt _ _ _ (gramOK_inner (x i) (x j) (x l) (hx i) (hx j) (hx l))
      rw [sum_matDot_Rk] at this
      linarith
    rw [dsum_sub, hZ] at h1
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

end FinalZ


/- BEGIN M5 -/
section Critical

/-- The pair-potential energy `Σ_{i<j} H⟨y_i,y_j⟩` of `n` vectors. -/
noncomputable def EH {n : ℕ} (H : ℝ → ℝ) (y : Fin n → R3) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, H ⟪y i, y j⟫

theorem continuous_EH {n : ℕ} (H : ℝ → ℝ) (hH : Continuous H) : Continuous (EH (n := n) H) := by
  unfold EH
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact hH.comp (by fun_prop)

/-- Compactness: the polynomial (or any continuous) pair energy has a global minimiser on the
product of unit spheres. -/
theorem exists_min_EH {n : ℕ} (H : ℝ → ℝ) (hH : Continuous H) :
    ∃ y : Fin n → R3, (∀ i, ‖y i‖ = 1) ∧
      ∀ z : Fin n → R3, (∀ i, ‖z i‖ = 1) → EH H y ≤ EH H z := by
  let K : Set (Fin n → R3) := Set.univ.pi (fun _ => Metric.sphere (0 : R3) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hne : K.Nonempty := ⟨fun _ => EuclideanSpace.single 0 1, fun i _ => by simp⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (continuous_EH H hH).continuousOn
  refine ⟨y, fun i => by simpa using hy i (Set.mem_univ i), fun z hz => ?_⟩
  exact hmin (fun i _ => by simpa using hz i)

end Critical

section Critical

theorem EH_eq_half {n : ℕ} (H : ℝ → ℝ) (y : Fin n → R3) :
    EH H y = (1 / 2) * ∑ k, ∑ j ∈ Finset.univ.erase k, H ⟪y k, y j⟫ := by
  have h := sum_ne_eq_two_sum_Ioi (fun i j => H ⟪y i, y j⟫) (fun i j => by rw [real_inner_comm])
  have h2 : ∀ k : Fin n, ∑ j, (if k ≠ j then H ⟪y k, y j⟫ else 0)
      = ∑ j ∈ Finset.univ.erase k, H ⟪y k, y j⟫ := by
    intro k
    rw [← Finset.sum_erase Finset.univ (a := k)
      (f := fun j => if k ≠ j then H ⟪y k, y j⟫ else 0) (by simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [this]
  simp only [h2] at h
  unfold EH
  linarith

/-- Replacing the `i`-th vector by `a` only changes the terms containing `i`. -/
theorem EH_update {n : ℕ} (H : ℝ → ℝ) (y : Fin n → R3) (i : Fin n) (a : R3) :
    EH H (Function.update y i a)
      = ∑ j ∈ Finset.univ.erase i, H ⟪a, y j⟫
        + (1 / 2) * ∑ k ∈ Finset.univ.erase i,
            ∑ j ∈ (Finset.univ.erase i).erase k, H ⟪y k, y j⟫ := by
  rw [EH_eq_half, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi : ∑ j ∈ Finset.univ.erase i, H ⟪Function.update y i a i, Function.update y i a j⟫
      = ∑ j ∈ Finset.univ.erase i, H ⟪a, y j⟫ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk : ∀ k ∈ Finset.univ.erase i,
      ∑ j ∈ Finset.univ.erase k, H ⟪Function.update y i a k, Function.update y i a j⟫
      = H ⟪y k, a⟫ + ∑ j ∈ (Finset.univ.erase i).erase k, H ⟪y k, y j⟫ := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)]
    rw [Function.update_of_ne hki, Function.update_self, Finset.erase_right_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    rw [Function.update_of_ne hji]
  rw [hi, Finset.sum_congr rfl hk, Finset.sum_add_distrib]
  have hsym : ∑ k ∈ Finset.univ.erase i, H ⟪y k, a⟫ = ∑ j ∈ Finset.univ.erase i, H ⟪a, y j⟫ :=
    Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  rw [hsym]
  ring

/-- The great circle through `xi` in the direction `v` stays on the unit sphere. -/
theorem norm_greatCircle' {xi v : R3} (hx : ‖xi‖ = 1) (hv : ‖v‖ = 1) (hxv : ⟪xi, v⟫ = 0)
    (t : ℝ) : ‖Real.cos t • xi + Real.sin t • v‖ = 1 := by
  have hsq : ‖Real.cos t • xi + Real.sin t • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hxv,
      hx, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    simp [Real.cos_sq_add_sin_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

end Critical

section Critical

/-- First variation of the pair energy at a minimiser along a unit tangent vector. -/
theorem first_variation {n : ℕ} (H H' : ℝ → ℝ) (hH : ∀ t, HasDerivAt H (H' t) t)
    (y : Fin n → R3) (hy : ∀ i, ‖y i‖ = 1)
    (hmin : ∀ z : Fin n → R3, (∀ i, ‖z i‖ = 1) → EH H y ≤ EH H z)
    (i : Fin n) (v : R3) (hv : ‖v‖ = 1) (hvy : ⟪y i, v⟫ = 0) :
    ∑ j ∈ Finset.univ.erase i, H' ⟪y i, y j⟫ * ⟪v, y j⟫ = 0 := by
  set γ : ℝ → R3 := fun t => Real.cos t • y i + Real.sin t • v with hγ
  have hγn : ∀ t, ‖γ t‖ = 1 := fun t => norm_greatCircle' (hy i) hv hvy t
  have hγ0 : γ 0 = y i := by simp [hγ]
  have hloc : IsLocalMin (fun t => EH H (Function.update y i (γ t))) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    show EH H (Function.update y i (γ 0)) ≤ EH H (Function.update y i (γ t))
    rw [hγ0, Function.update_eq_self]
    refine hmin _ fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact hγn t
    · rw [Function.update_of_ne hk]; exact hy k
  have hin : ∀ (j : Fin n) (t : ℝ), ⟪γ t, y j⟫ = Real.cos t * ⟪y i, y j⟫ + Real.sin t * ⟪v, y j⟫ := by
    intro j t
    simp only [hγ, inner_add_left, real_inner_smul_left]
  have hterm : ∀ j : Fin n, HasDerivAt (fun t => H ⟪γ t, y j⟫)
      (H' ⟪y i, y j⟫ * ⟪v, y j⟫) 0 := by
    intro j
    have h1 : HasDerivAt (fun t => ⟪γ t, y j⟫) ⟪v, y j⟫ 0 := by
      have e : (fun t => ⟪γ t, y j⟫) = fun t => Real.cos t * ⟪y i, y j⟫ + Real.sin t * ⟪v, y j⟫ :=
        funext (hin j)
      rw [e]
      have := ((Real.hasDerivAt_cos 0).mul_const ⟪y i, y j⟫).add
        ((Real.hasDerivAt_sin 0).mul_const ⟪v, y j⟫)
      refine this.congr_deriv ?_
      simp
    have h0 : ⟪γ 0, y j⟫ = ⟪y i, y j⟫ := by rw [hγ0]
    have h2 : HasDerivAt H (H' ⟪y i, y j⟫) (⟪γ 0, y j⟫) := by rw [h0]; exact hH _
    exact h2.comp 0 h1
  have hderiv : HasDerivAt (fun t => EH H (Function.update y i (γ t)))
      (∑ j ∈ Finset.univ.erase i, H' ⟪y i, y j⟫ * ⟪v, y j⟫) 0 := by
    have hfun : (fun t => EH H (Function.update y i (γ t)))
        = fun t => (∑ j ∈ Finset.univ.erase i, H ⟪γ t, y j⟫)
          + (1 / 2) * ∑ k ∈ Finset.univ.erase i,
            ∑ j ∈ (Finset.univ.erase i).erase k, H ⟪y k, y j⟫ :=
      funext fun t => EH_update H y i (γ t)
    rw [hfun]
    exact (HasDerivAt.fun_sum fun j _ => hterm j).add_const _
  exact hloc.hasDerivAt_eq_zero hderiv

/-- First variation along an arbitrary tangent vector. -/
theorem first_variation' {n : ℕ} (H H' : ℝ → ℝ) (hH : ∀ t, HasDerivAt H (H' t) t)
    (y : Fin n → R3) (hy : ∀ i, ‖y i‖ = 1)
    (hmin : ∀ z : Fin n → R3, (∀ i, ‖z i‖ = 1) → EH H y ≤ EH H z)
    (i : Fin n) (v : R3) (hvy : ⟪y i, v⟫ = 0) :
    ∑ j ∈ Finset.univ.erase i, H' ⟪y i, y j⟫ * ⟪v, y j⟫ = 0 := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hux : ⟪y i, ‖v‖⁻¹ • v⟫ = 0 := by rw [real_inner_smul_right, hvy, mul_zero]
    have h := first_variation H H' hH y hy hmin i _ hu hux
    simp only [real_inner_smul_left, ← Finset.mul_sum] at h
    have : ∑ j ∈ Finset.univ.erase i, H' ⟪y i, y j⟫ * ⟪v, y j⟫ = 0 := by
      have h' : ‖v‖⁻¹ * ∑ j ∈ Finset.univ.erase i, H' ⟪y i, y j⟫ * ⟪v, y j⟫ = 0 := by
        rw [← h]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 (inv_ne_zero hn.ne')
      · exact h1
    exact this

/-- **Force balance** at a minimiser of the pair energy: for all `i, k`,
`Σ_{j≠i} H'(t_ij) (t_jk − t_ij t_ik) = 0`. -/
theorem critical_of_min {n : ℕ} (H H' : ℝ → ℝ) (hH : ∀ t, HasDerivAt H (H' t) t)
    (y : Fin n → R3) (hy : ∀ i, ‖y i‖ = 1)
    (hmin : ∀ z : Fin n → R3, (∀ i, ‖z i‖ = 1) → EH H y ≤ EH H z) (i k : Fin n) :
    ∑ j ∈ Finset.univ.erase i,
      H' ⟪y i, y j⟫ * (⟪y j, y k⟫ - ⟪y i, y j⟫ * ⟪y i, y k⟫) = 0 := by
  have hi1 : ⟪y i, y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy i]; norm_num
  have hvy : ⟪y i, y k - ⟪y i, y k⟫ • y i⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hi1]; ring
  have h := first_variation' H H' hH y hy hmin i _ hvy
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm (y k) (y j)]
  ring

end Critical

section CriticalZ

variable {n : ℕ}

/-- The stationarity multiplier kernel: `w(v) (a(u)(t − uv) + a(v)(1 − v²)/(n − 2))`,
where `a = H'` and `(u, v, t) = (t_ij, t_il, t_jl)`. -/
noncomputable def Zw (n : ℕ) (a w : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  w v * (a u * (t - u * v) + a v * (1 - v ^ 2) / ((n : ℝ) - 2))

theorem sum_third_eq (i l : Fin n) (hil : i ≠ l) (f : Fin n → ℝ) :
    ∑ j, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f j else 0)
      = ∑ j ∈ (Finset.univ.erase i).erase l, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h3, fun h => h1 h.symm⟩
  · rintro ⟨h3, h1⟩
    exact ⟨fun h => h1 h.symm, hil, h3⟩

/-- **Zero-sum identity for critical configurations.** If the Gram data `τ` satisfies the force
balance conditions `Σ_{j≠i} a(τ_ij)(τ_jl − τ_ij τ_il) = 0`, then the multiplier kernel `Zw`
sums to zero over ordered triples of distinct indices. -/
theorem dsum_Zw_eq_zero (hn : 3 ≤ n) (a w : ℝ → ℝ) (τ : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, τ i i = 1)
    (hcrit : ∀ i l, ∑ j ∈ Finset.univ.erase i, a (τ i j) * (τ j l - τ i j * τ i l) = 0) :
    dsum (fun i j l => Zw n a w (τ i j) (τ i l) (τ j l)) = 0 := by
  have hn2 : 2 ≤ n := by omega
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ((n : ℝ) - 2) ≠ 0 := by intro h; linarith
  set G : Fin n → Fin n → ℝ := fun i l => w (τ i l) * (a (τ i l) * (1 - τ i l ^ 2) / ((n : ℝ) - 2))
    with hG
  have hsplit : (fun i j l => Zw n a w (τ i j) (τ i l) (τ j l))
      = fun i j l => (fun i j l => w (τ i l) * (a (τ i j) * (τ j l - τ i j * τ i l))) i j l
          + (fun i _ l => G i l) i j l := by
    funext i j l
    simp only [Zw, hG]
    ring
  rw [hsplit, dsum_add, dsum_pair13 hn2 G]
  -- the first part
  have hV : ∀ i l : Fin n, ∑ j, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then
        w (τ i l) * (a (τ i j) * (τ j l - τ i j * τ i l)) else 0)
      = if i ≠ l then - (w (τ i l) * (a (τ i l) * (1 - τ i l ^ 2))) else 0 := by
    intro i l
    by_cases hil : i = l
    · subst hil; simp
    · rw [sum_third_eq i l hil, ite_eq_left hil, ← Finset.mul_sum]
      have hc := hcrit i l
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨fun h => hil h.symm, Finset.mem_univ l⟩),
        hdiag l] at hc
      have : ∑ j ∈ (Finset.univ.erase i).erase l, a (τ i j) * (τ j l - τ i j * τ i l)
          = - (a (τ i l) * (1 - τ i l ^ 2)) := by
        have h' : a (τ i l) * (1 - τ i l * τ i l) = a (τ i l) * (1 - τ i l ^ 2) := by ring
        linarith
      rw [this]
      ring
  have hd1 : dsum (fun i j l => w (τ i l) * (a (τ i j) * (τ j l - τ i j * τ i l)))
      = ∑ i, ∑ l, (if i ≠ l then - (w (τ i l) * (a (τ i l) * (1 - τ i l ^ 2))) else 0) := by
    unfold dsum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => hV i l
  rw [hd1]
  have hd2 : ((n : ℝ) - 2) * ∑ i, ∑ j, (if i ≠ j then G i j else 0)
      = ∑ i, ∑ l, (if i ≠ l then w (τ i l) * (a (τ i l) * (1 - τ i l ^ 2)) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i ≠ l
    · rw [ite_eq_left hil, ite_eq_left hil]
      simp only [hG]
      field_simp
    · rw [ite_eq_right hil, ite_eq_right hil]
      ring
  rw [hd2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hil : i ≠ l <;> simp [hil]

end CriticalZ

section CriticalZsym

variable {n : ℕ}

theorem dsum_swap12 (f : Fin n → Fin n → Fin n → ℝ) :
    dsum (fun i j l => f j i l) = dsum f := by
  unfold dsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [ite_eq_left ⟨h.1.symm, h.2.2, h.2.1⟩, ite_eq_left h]
  · rw [ite_eq_right, ite_eq_right h]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨h1.symm, h3, h2⟩

section Perm

variable (τ : Fin n → Fin n → ℝ) (hτ : ∀ i j, τ j i = τ i j) (f : ℝ → ℝ → ℝ → ℝ)

include hτ

/-- The six permutations of the three pair variables leave the ordered-triple sum unchanged
(for a symmetric Gram array `τ`). -/
theorem dsum_perm_vut :
    dsum (fun i j l => f (τ i l) (τ i j) (τ j l)) = dsum (fun i j l => f (τ i j) (τ i l) (τ j l)) := by
  rw [← dsum_swap23 (fun i j l => f (τ i j) (τ i l) (τ j l))]
  congr 1; funext i j l; rw [hτ l j]

theorem dsum_perm_utv :
    dsum (fun i j l => f (τ i j) (τ j l) (τ i l)) = dsum (fun i j l => f (τ i j) (τ i l) (τ j l)) := by
  rw [← dsum_swap12 (fun i j l => f (τ i j) (τ i l) (τ j l))]
  congr 1; funext i j l; rw [hτ j i]

theorem dsum_perm_tuv :
    dsum (fun i j l => f (τ j l) (τ i j) (τ i l)) = dsum (fun i j l => f (τ i j) (τ i l) (τ j l)) := by
  rw [← dsum_cyc (fun i j l => f (τ i j) (τ i l) (τ j l))]
  congr 1; funext i j l; rw [hτ j i, hτ l i]

theorem dsum_perm_vtu :
    dsum (fun i j l => f (τ i l) (τ j l) (τ i j)) = dsum (fun i j l => f (τ i j) (τ i l) (τ j l)) := by
  rw [← dsum_cyc (fun i j l => f (τ i j) (τ i l) (τ j l)), ← dsum_cyc
    (fun i j l => f (τ j l) (τ j i) (τ l i))]
  congr 1; funext i j l; rw [hτ i l, hτ j l]

theorem dsum_perm_tvu :
    dsum (fun i j l => f (τ j l) (τ i l) (τ i j)) = dsum (fun i j l => f (τ i j) (τ i l) (τ j l)) := by
  rw [← dsum_perm_tuv τ hτ f, ← dsum_swap23 (fun i j l => f (τ j l) (τ i j) (τ i l))]
  congr 1; funext i j l; rw [hτ l j]

end Perm

end CriticalZsym

section CriticalFinal

variable {n : ℕ}

/-- The symmetrised stationarity multiplier kernel (average of `Zw` over the six permutations
of its three arguments). -/
noncomputable def Zsym (n : ℕ) (a w : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (Zw n a w u v t + Zw n a w u t v + Zw n a w v u t
    + Zw n a w v t u + Zw n a w t u v + Zw n a w t v u)

theorem dsum_Zsym_eq_zero (hn : 3 ≤ n) (a w : ℝ → ℝ) (τ : Fin n → Fin n → ℝ)
    (hτ : ∀ i j, τ j i = τ i j) (hdiag : ∀ i, τ i i = 1)
    (hcrit : ∀ i l, ∑ j ∈ Finset.univ.erase i, a (τ i j) * (τ j l - τ i j * τ i l) = 0) :
    dsum (fun i j l => Zsym n a w (τ i j) (τ i l) (τ j l)) = 0 := by
  have h0 := dsum_Zw_eq_zero hn a w τ hdiag hcrit
  simp only [Zsym]
  rw [dsum_mul_left, dsum_add, dsum_add, dsum_add, dsum_add, dsum_add,
    dsum_perm_utv τ hτ (Zw n a w), dsum_perm_vut τ hτ (Zw n a w), dsum_perm_vtu τ hτ (Zw n a w),
    dsum_perm_tuv τ hτ (Zw n a w), dsum_perm_tvu τ hτ (Zw n a w)]
  rw [h0]
  ring

/-- **Three-point bound with stationarity multipliers.**  A certificate consisting of PSD blocks
`F k` and one weight function `w` (the stationarity multiplier, of either sign) proves
`e ≤ Σ_{i<j} H⟨y_i,y_j⟩` for *every* configuration of unit vectors, provided the pointwise
inequality holds on the Gram region.  The proof takes a global minimiser of the pair energy
(which exists by compactness), which is critical, and applies the three-point bound to it. -/
theorem bound_of_critical (hn : 3 ≤ n) (K : ℕ) (m : ℕ → ℕ)
    (F : (k : ℕ) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, k < K → (F k).PosSemidef)
    (H H' : ℝ → ℝ) (hH : ∀ t, HasDerivAt H (H' t) t) (e : ℝ) (w : ℝ → ℝ)
    (hpt : ∀ u v t : ℝ, GramOK u v t →
      ∑ k ∈ Finset.range K, matDot (F k) (Rk n (m k) k u v t) + Zsym n H' w u v t
        ≤ (H u + H v + H t) / 3 - e / (n.choose 2 : ℝ))
    (y : Fin n → R3) (hy : ∀ i, ‖y i‖ = 1) : e ≤ EH H y := by
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun t => (hH t).continuousAt
  obtain ⟨y0, hy0, hmin⟩ := exists_min_EH (n := n) H hcont
  have hτ : ∀ i j, ⟪y0 j, y0 i⟫ = ⟪y0 i, y0 j⟫ := fun i j => real_inner_comm _ _
  have hdiag : ∀ i, ⟪y0 i, y0 i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hy0 i]; norm_num
  have hZ := dsum_Zsym_eq_zero hn H' w (fun i j => ⟪y0 i, y0 j⟫) hτ hdiag
    (fun i l => critical_of_min H H' hH y0 hy0 hmin i l)
  have := three_point_bound_Z hn K m F hF H e (Zsym n H' w) hpt y0 hy0 hZ
  exact this.trans (hmin y hy)

end CriticalFinal

/- END M5 -/

end ThreePoint


end ThomsonN5
