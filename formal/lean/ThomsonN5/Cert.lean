import ThomsonN5.Kron

/-! Ported verbatim from the N = 7 package (Solution.lean lines 2067-2819); generic in N. -/

open Real

namespace ThomsonN5

/- BEGIN CERT1 -/
section Cert1Block

open Kron Kron.Ex

namespace Cert

open ThreePoint

/-! ## `Q_k` as a polynomial expression -/

/-- `Q_k` as an expression. -/
def q3E : ℕ → Ex
  | 0 => c 1
  | 1 => sub T (mul U V)
  | k + 2 => sub (mul (smul 2 (sub T (mul U V))) (q3E (k + 1)))
      (mul (mul (sub (c 1) (sq U)) (sub (c 1) (sq V))) (q3E k))

lemma ev_q3E (u v t : ℝ) : ∀ k, (q3E k).ev u v t = Q3 k u v t
  | 0 => by simp [q3E, Q3]
  | 1 => by simp [q3E, Q3]
  | k + 2 => by
    simp only [q3E, Q3, ev_sub, ev_mul, ev_smul, ev_T, ev_U, ev_V, ev_c, ev_sq,
      ev_q3E u v t (k + 1), ev_q3E u v t k]
    push_cast
    ring

/-! ## Quadratic forms: `L D Lᵀ` plus a diagonally dominant remainder -/

lemma qform_dd_nonneg (r : ℕ) (Δ : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hs : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.range r, Δ i j = Δ j i)
    (hdd : ∀ i ∈ Finset.range r,
      ∑ j ∈ Finset.range r, (if i = j then 0 else |Δ i j|) ≤ Δ i i) :
    0 ≤ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, x i * Δ i j * x j := by
  set s := Finset.range r with hs_def
  have key : ∀ i j, (if i = j then Δ i i * x i ^ 2 else 0)
      - (if i = j then 0 else |Δ i j|) * (x i ^ 2 + x j ^ 2) / 2 ≤ x i * Δ i j * x j := by
    intro i j
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]; nlinarith
    · rw [if_neg h, if_neg h]
      have h1 : 2 * (|x i| * |x j|) ≤ |x i| ^ 2 + |x j| ^ 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|)]
      rw [sq_abs, sq_abs] at h1
      have h2 : |x i * Δ i j * x j| = |Δ i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; ring
      have h3 : -(x i * Δ i j * x j) ≤ |x i * Δ i j * x j| := neg_le_abs _
      rw [h2] at h3
      have h4 : 0 ≤ |Δ i j| := abs_nonneg _
      nlinarith
  have hsum := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => key i j
  refine le_trans ?_ hsum
  simp only [Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then Δ i i * x i ^ 2 else 0)
      = ∑ i ∈ s, Δ i i * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq]; simp [hi]
  set o : ℕ → ℕ → ℝ := fun i j => if i = j then 0 else |Δ i j| with ho
  have osymm : ∀ i ∈ s, ∀ j ∈ s, o j i = o i j := by
    intro i hi j hj
    simp only [ho]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ j = i := fun e => h e.symm
      rw [if_neg h, if_neg h', hs i hi j hj]
  have e2 : ∑ i ∈ s, ∑ j ∈ s, o i j * (x i ^ 2 + x j ^ 2) / 2
      = ∑ i ∈ s, (∑ j ∈ s, o i j) * x i ^ 2 := by
    have ha : ∑ i ∈ s, ∑ j ∈ s, o i j * (x i ^ 2 + x j ^ 2) / 2
        = ∑ i ∈ s, ∑ j ∈ s, o i j * x i ^ 2 / 2 + ∑ i ∈ s, ∑ j ∈ s, o i j * x j ^ 2 / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hb : ∑ i ∈ s, ∑ j ∈ s, o i j * x j ^ 2 / 2 = ∑ i ∈ s, ∑ j ∈ s, o i j * x i ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [osymm j hj i hi]
    have hc : ∑ i ∈ s, ∑ j ∈ s, o i j * x i ^ 2 / 2
        = (∑ i ∈ s, (∑ j ∈ s, o i j) * x i ^ 2) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
    rw [ha, hb, hc]; ring
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  have := hdd i hi
  nlinarith [sq_nonneg (x i)]

/-! ## Integer data of a positive semidefinite block -/

/-- Integer data of the block `M = ∑_q d_q l_q l_qᵀ + Δ`: pivots `d`, columns `l`, remainder `Δ`. -/
structure Blk where
  d : List ℤ
  l : List (List ℤ)
  Δ : List (List ℤ)

namespace Blk

/-- Pivot `q`. -/
def dq (b : Blk) (q : ℕ) : ℤ := b.d.getD q 0

/-- Entry `a` of column `q`. -/
def lq (b : Blk) (q a : ℕ) : ℤ := (b.l.getD q []).getD a 0

/-- Entry `(a, c)` of the remainder. -/
def del (b : Blk) (a c : ℕ) : ℤ := (b.Δ.getD a []).getD c 0

/-- The integer Gram matrix entry `∑_q d_q l_qa l_qc + Δ_ac` (`q < r`). -/
def ent (r : ℕ) (b : Blk) (a c : ℕ) : ℤ :=
  ((List.range r).map fun q => b.dq q * b.lq q a * b.lq q c).sum + b.del a c

/-- The computable check: pivots nonnegative, `Δ` symmetric and diagonally dominant. -/
def ok (r : ℕ) (b : Blk) : Bool :=
  (List.range r).all fun i =>
    decide (0 ≤ b.dq i) &&
    (List.range r).all (fun j => decide (b.del i j = b.del j i)) &&
    decide (((List.range r).map fun j => if i = j then (0 : ℤ) else |b.del i j|).sum ≤ b.del i i)

lemma list_sum_range_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ((List.range r).map f).sum = ∑ i ∈ Finset.range r, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma ok_parts {r : ℕ} {b : Blk} (h : b.ok r = true) :
    (∀ i ∈ Finset.range r, 0 ≤ b.dq i) ∧
    (∀ i ∈ Finset.range r, ∀ j ∈ Finset.range r, b.del i j = b.del j i) ∧
    (∀ i ∈ Finset.range r,
      ∑ j ∈ Finset.range r, (if i = j then (0 : ℤ) else |b.del i j|) ≤ b.del i i) := by
  simp only [ok, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun i hi => (h i (Finset.mem_range.1 hi)).1.1, fun i hi j hj => ?_, fun i hi => ?_⟩
  · exact (h i (Finset.mem_range.1 hi)).1.2 j (Finset.mem_range.1 hj)
  · have := (h i (Finset.mem_range.1 hi)).2
    rwa [list_sum_range_map] at this

/-- Nonnegativity of the quadratic form of a checked block. -/
lemma qf_nonneg {r : ℕ} {b : Blk} (h : b.ok r = true) (x : ℕ → ℝ) :
    0 ≤ ∑ q ∈ Finset.range r, (b.dq q : ℝ) * (∑ a ∈ Finset.range r, (b.lq q a : ℝ) * x a) ^ 2
      + ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, x a * (b.del a c : ℝ) * x c := by
  obtain ⟨hd, hs, hdd⟩ := ok_parts h
  refine add_nonneg (Finset.sum_nonneg fun q hq => ?_) ?_
  · exact mul_nonneg (by exact_mod_cast hd q hq) (sq_nonneg _)
  · refine qform_dd_nonneg r (fun a c => (b.del a c : ℝ)) x
      (fun i hi j hj => by simp only [hs i hi j hj]) (fun i hi => ?_)
    have := hdd i hi
    have h2 : ((∑ j ∈ Finset.range r, (if i = j then (0 : ℤ) else |b.del i j|) : ℤ) : ℝ)
        ≤ ((b.del i i : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

end Blk

end Cert

end Cert1Block

/- BEGIN CERT3FILE -/
section Cert3Block

open Kron Kron.Ex

namespace Cert

open ThreePoint

/-! ## Helpers: zero-skipping scaling, monomial-preserving substitution -/

/-- `a * e`, skipping the multiplication when `a = 0`. -/
def smulNZ (a : ℤ) (e : Ex) : Ex := if a = 0 then c 0 else smul a e

lemma ev_smulNZ (a : ℤ) (e : Ex) (u v t : ℝ) : (smulNZ a e).ev u v t = a * e.ev u v t := by
  unfold smulNZ
  split_ifs with h
  · simp [h]
  · simp

/-- Substitute the variables with codes `(i, j, k)` (`0, 1, 2 ↦ u, v, t`, otherwise `1`) for
`(u, v, t)`, monomial by monomial (so that no products of large monomials arise). -/
def sbst (i j k : ℕ) : Ex → Ex
  | .c n => .c n
  | .mon a b d =>
    .mon ((if i = 0 then a else 0) + (if j = 0 then b else 0) + (if k = 0 then d else 0))
      ((if i = 1 then a else 0) + (if j = 1 then b else 0) + (if k = 1 then d else 0))
      ((if i = 2 then a else 0) + (if j = 2 then b else 0) + (if k = 2 then d else 0))
  | .add p q => .add (sbst i j k p) (sbst i j k q)
  | .mul p q => .mul (sbst i j k p) (sbst i j k q)

lemma varVal_pow (u v t : ℝ) (i a : ℕ) :
    varVal u v t i ^ a = u ^ (if i = 0 then a else 0) * v ^ (if i = 1 then a else 0)
      * t ^ (if i = 2 then a else 0) := by
  match i with
  | 0 => simp [varVal]
  | 1 => simp [varVal]
  | 2 => simp [varVal]
  | i + 3 => simp [varVal]

lemma ev_sbst (i j k : ℕ) (e : Ex) (u v t : ℝ) :
    (sbst i j k e).ev u v t = e.ev (varVal u v t i) (varVal u v t j) (varVal u v t k) := by
  induction e with
  | c n => simp [sbst]
  | mon a b d =>
    simp only [sbst, ev_mon, pow_add, varVal_pow]
    ring
  | add p q ihp ihq => simp [sbst, ihp, ihq]
  | mul p q ihp ihq => simp [sbst, ihp, ihq]

/-! ## The `F`-blocks: `Λ · Fp(u,v)` -/

/-- `Λ · Fp(u, v)` for the block `F = M / Λ`, as an expression. -/
def fpE (r : ℕ) (b : Blk) : Ex :=
  add (sumRange r fun q => smulNZ (b.dq q)
        (mul (sumRange r fun a => smulNZ (b.lq q a) (mon a 0 0))
             (sumRange r fun a => smulNZ (b.lq q a) (mon 0 a 0))))
      (sumRange r fun a => sumRange r fun c => smulNZ (b.del a c) (mon a c 0))

lemma sum3_comm (r : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, ∑ q ∈ Finset.range r, f a c q
      = ∑ q ∈ Finset.range r, ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, f a c q := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

lemma cast_ent (r : ℕ) (b : Blk) (a c : ℕ) :
    (b.ent r a c : ℝ) = (∑ q ∈ Finset.range r, (b.dq q : ℝ) * b.lq q a * b.lq q c)
      + b.del a c := by
  simp only [Blk.ent, Int.cast_add, Blk.list_sum_range_map]
  push_cast
  rfl

lemma ev_fpE (r : ℕ) (b : Blk) (u v t : ℝ) :
    (fpE r b).ev u v t
      = ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, (b.ent r a c : ℝ) * u ^ a * v ^ c := by
  simp only [fpE, ev_add, ev_sumRange, ev_smulNZ, ev_mul, ev_mon, pow_zero, mul_one, one_mul]
  have h1 : ∀ q ∈ Finset.range r, (b.dq q : ℝ) * ((∑ a ∈ Finset.range r, (b.lq q a : ℝ) * u ^ a)
      * (∑ c ∈ Finset.range r, (b.lq q c : ℝ) * v ^ c))
      = ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r,
        (b.dq q : ℝ) * b.lq q a * b.lq q c * u ^ a * v ^ c := by
    intro q _
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ a ∈ Finset.range r, ∀ c ∈ Finset.range r, (b.ent r a c : ℝ) * u ^ a * v ^ c
      = (∑ q ∈ Finset.range r, (b.dq q : ℝ) * b.lq q a * b.lq q c * u ^ a * v ^ c)
        + (b.del a c : ℝ) * (u ^ a * v ^ c) := by
    intro a _ c _
    rw [cast_ent, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => h2 a ha c hc]
  simp only [Finset.sum_add_distrib]
  rw [← sum3_comm r (fun a c q => (b.dq q : ℝ) * b.lq q a * b.lq q c * u ^ a * v ^ c)]

/-! ## Block matrices and their quadratic forms -/

lemma sum_fin_eq_range (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m, f a b = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, f a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range m, f a b) m]
  exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (fun b => f a b) m

/-- `Λ · Fp_k(u,v,t)`, where `Fp_k = ∑_{ab} F_{ab} uᵃ vᵇ Q_k`. -/
def fkE (r : ℕ) (b : Blk) (k : ℕ) : Ex := mul (fpE r b) (q3E k)

lemma ev_fkE (r : ℕ) (b : Blk) (k : ℕ) (u v t : ℝ) :
    (fkE r b k).ev u v t = ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r,
      (b.ent r a c : ℝ) * (u ^ a * v ^ c * Q3 k u v t) := by
  rw [fkE, ev_mul, ev_fpE, ev_q3E, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The real matrix of an `F`-block: `(∑_q d_q l_q l_qᵀ + Δ) / Λ`. -/
noncomputable def fmat (r Lam : ℕ) (b : Blk) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a c => (b.ent r a c : ℝ) / Lam

lemma matDot_fmat_Y3 (r Lam : ℕ) (b : Blk) (k : ℕ) (u v t : ℝ) :
    matDot (fmat r Lam b) (Y3 r k u v t) = (fkE r b k).ev u v t / Lam := by
  have h := sum_fin_eq_range r
    (fun a c => (b.ent r a c : ℝ) / Lam * (u ^ a * v ^ c * Q3 k u v t))
  simp only [matDot, fmat, Y3, Matrix.of_apply]
  refine h.trans ?_
  rw [ev_fkE, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma Blk.ent_comm {r : ℕ} {b : Blk} (h : b.ok r = true) {a c : ℕ} (ha : a < r) (hc : c < r) :
    b.ent r a c = b.ent r c a := by
  obtain ⟨-, hs, -⟩ := Blk.ok_parts h
  simp only [Blk.ent, hs a (Finset.mem_range.2 ha) c (Finset.mem_range.2 hc),
    Blk.list_sum_range_map]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by ring

lemma Blk.qf_ent (r : ℕ) (b : Blk) (x : ℕ → ℝ) :
    ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, x a * (b.ent r a c : ℝ) * x c
      = ∑ q ∈ Finset.range r, (b.dq q : ℝ) * (∑ a ∈ Finset.range r, (b.lq q a : ℝ) * x a) ^ 2
        + ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, x a * (b.del a c : ℝ) * x c := by
  have h1 : ∀ a c, x a * (b.ent r a c : ℝ) * x c
      = (∑ q ∈ Finset.range r, (b.dq q : ℝ) * (b.lq q a * x a) * (b.lq q c * x c))
        + x a * (b.del a c : ℝ) * x c := by
    intro a c
    rw [cast_ent, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  rw [sum3_comm r (fun a c q => (b.dq q : ℝ) * (b.lq q a * x a) * (b.lq q c * x c))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [_root_.sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

lemma Blk.qf_ent_nonneg {r : ℕ} {b : Blk} (h : b.ok r = true) (x : ℕ → ℝ) :
    0 ≤ ∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, x a * (b.ent r a c : ℝ) * x c := by
  rw [Blk.qf_ent]
  exact Blk.qf_nonneg h x

lemma fmat_psd {r : ℕ} (Lam : ℕ) {b : Blk} (h : b.ok r = true) : (fmat r Lam b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [fmat, Matrix.of_apply, star_trivial]
    rw [Blk.ent_comm h j.2 i.2]
  · intro x
    set x' : ℕ → ℝ := fun a => if ha : a < r then x ⟨a, ha⟩ else 0 with hx'
    have h0 := div_nonneg (Blk.qf_ent_nonneg h x') (Nat.cast_nonneg (α := ℝ) Lam)
    have hx'' : ∀ i : Fin r, x' i = x i := fun i => by simp [hx', i.2]
    have h1 : (∑ a ∈ Finset.range r, ∑ c ∈ Finset.range r, x' a * (b.ent r a c : ℝ) * x' c)
        / Lam = ∑ a : Fin r, ∑ c : Fin r, x a * ((b.ent r a c : ℝ) / Lam * x c) := by
      rw [← sum_fin_eq_range r (fun a c => x' a * (b.ent r a c : ℝ) * x' c), Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hx'', hx'']
      ring
    rw [h1] at h0
    simpa [dotProduct, Matrix.mulVec, fmat, Matrix.of_apply, star_trivial, Finset.mul_sum]
      using h0

/-! ## Symmetrisation and the `F`-part of the identity -/

/-- The sum over the six orderings of the arguments. -/
def six (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f x y z + f x z y + f y x z + f y z x + f z x y + f z y x

lemma matDot_S3 {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (x y z : ℝ) :
    matDot F (S3 m k x y z) = (1 / 6) * six (fun a b c => matDot F (Y3 m k a b c)) x y z := by
  simp only [S3, matDot_smul, matDot_add, six]

/-- The six-fold sum of `e` at the variables with codes `(i, j, k)`. -/
def sixE (i j k : ℕ) (e : Ex) : Ex :=
  add (add (add (add (add (sbst i j k e) (sbst i k j e)) (sbst j i k e)) (sbst j k i e))
    (sbst k i j e)) (sbst k j i e)

lemma ev_sixE (i j k : ℕ) (e : Ex) (u v t : ℝ) :
    (sixE i j k e).ev u v t
      = six (fun a b c => e.ev a b c) (varVal u v t i) (varVal u v t j) (varVal u v t k) := by
  simp only [sixE, ev_add, ev_sbst, six]

/-- The `F`-part of the identity, `6 (n-1) Λ ∑_k ⟨F_k, R_k⟩`, from the expressions
`Λ · Fp_k` (`fs k`). -/
def ftotE (n K : ℕ) (fs : ℕ → Ex) : Ex :=
  sumRange K fun k =>
    add (add (smul (((n : ℤ) - 1) * ((n : ℤ) - 2)) (sixE 0 1 2 (fs k)))
      (smul ((n : ℤ) - 1) (add (add (sixE 0 0 3 (fs k)) (sixE 1 1 3 (fs k)))
        (sixE 2 2 3 (fs k)))))
      (sixE 3 3 3 (fs k))

/-- The value of the `k`-th summand of `ftotE`. -/
noncomputable def ftotTerm (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ((n : ℝ) - 2) * six g u v t
    + ((n : ℝ) - 1) * (six g u u 1 + six g v v 1 + six g t t 1) + six g 1 1 1

lemma ev_ftotE (n K : ℕ) (fs : ℕ → Ex) (u v t : ℝ) :
    (ftotE n K fs).ev u v t
      = ∑ k ∈ Finset.range K, ftotTerm n (fun a b c => (fs k).ev a b c) u v t := by
  simp only [ftotE, ev_sumRange, ev_add, ev_smul, ev_sixE, ftotTerm, varVal]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

lemma key_F {r Lam : ℕ} (b : Blk) (k n : ℕ) (hL : (Lam : ℝ) ≠ 0) (hn : (n : ℝ) - 1 ≠ 0)
    (u v t : ℝ) :
    6 * ((n : ℝ) - 1) * Lam * matDot (fmat r Lam b) (Rk n r k u v t)
      = ftotTerm n (fun a b' c => (fkE r b k).ev a b' c) u v t := by
  rw [matDot_Rk]
  simp only [Rs, matDot_S3, matDot_fmat_Y3, six, ftotTerm]
  field_simp

/-! ## SOS blocks with multipliers -/

/-- The exponent triple of the `a`-th basis monomial. -/
def zt (zs : List (ℕ × ℕ × ℕ)) (a : ℕ) : ℕ × ℕ × ℕ := zs.getD a (0, 0, 0)

/-- The `a`-th basis monomial as an expression. -/
def zmon (zs : List (ℕ × ℕ × ℕ)) (a : ℕ) : Ex := mon (zt zs a).1 (zt zs a).2.1 (zt zs a).2.2

/-- The product of the `a`-th and `c`-th basis monomials, as a single monomial. -/
def zzmon (zs : List (ℕ × ℕ × ℕ)) (a c : ℕ) : Ex :=
  mon ((zt zs a).1 + (zt zs c).1) ((zt zs a).2.1 + (zt zs c).2.1) ((zt zs a).2.2 + (zt zs c).2.2)

/-- The value of the `a`-th basis monomial. -/
noncomputable def zval (zs : List (ℕ × ℕ × ℕ)) (u v t : ℝ) (a : ℕ) : ℝ :=
  u ^ (zt zs a).1 * v ^ (zt zs a).2.1 * t ^ (zt zs a).2.2

/-- The quadratic form `∑_q d_q (l_q · z)² + zᵀ Δ z` of a block in the monomials `zs`. -/
def sqfE (b : Blk) (zs : List (ℕ × ℕ × ℕ)) : Ex :=
  add (sumRange zs.length fun q => smulNZ (b.dq q)
        (Ex.sq (sumRange zs.length fun a => smulNZ (b.lq q a) (zmon zs a))))
      (sumRange zs.length fun a => sumRange zs.length fun c =>
        smulNZ (b.del a c) (zzmon zs a c))

lemma ev_sqfE (b : Blk) (zs : List (ℕ × ℕ × ℕ)) (u v t : ℝ) :
    (sqfE b zs).ev u v t
      = ∑ q ∈ Finset.range zs.length, (b.dq q : ℝ)
          * (∑ a ∈ Finset.range zs.length, (b.lq q a : ℝ) * zval zs u v t a) ^ 2
        + ∑ a ∈ Finset.range zs.length, ∑ c ∈ Finset.range zs.length,
          zval zs u v t a * (b.del a c : ℝ) * zval zs u v t c := by
  simp only [sqfE, ev_add, ev_sumRange, ev_smulNZ, ev_sq, zmon, zzmon, ev_mon, zval, pow_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma sqfE_nonneg {b : Blk} {zs : List (ℕ × ℕ × ℕ)} (h : b.ok zs.length = true) (u v t : ℝ) :
    0 ≤ (sqfE b zs).ev u v t := by
  rw [ev_sqfE]
  exact Blk.qf_nonneg h (zval zs u v t)

/-- Gram triples inside the cut `a = an / ad`: all three entries are `≥ a` (the plain case is
`an = -1`, `ad = 1`). -/
def GramCut (an : ℤ) (ad : ℕ) (u v t : ℝ) : Prop :=
  GramOK u v t ∧ (an : ℝ) ≤ ad * u ∧ (an : ℝ) ≤ ad * v ∧ (an : ℝ) ≤ ad * t

/-- The multiplier with code `j`: `1-u²`, `1-v²`, `1-t²`, the Gram determinant, `1∓u`, `1∓v`,
`1∓t` (codes `0`-`9`), and the cut multipliers `ad·u-an`, `ad·v-an`, `ad·t-an` (codes `10`-`12`);
every other code is the constant `1`. -/
def codeE (an : ℤ) (ad : ℕ) : ℕ → Ex
  | 0 => sub (c 1) (Ex.sq U)
  | 1 => sub (c 1) (Ex.sq V)
  | 2 => sub (c 1) (Ex.sq T)
  | 3 => sub (add (c 1) (smul 2 (mul U (mul V T)))) (add (Ex.sq U) (add (Ex.sq V) (Ex.sq T)))
  | 4 => sub (c 1) U
  | 5 => add (c 1) U
  | 6 => sub (c 1) V
  | 7 => add (c 1) V
  | 8 => sub (c 1) T
  | 9 => add (c 1) T
  | 10 => sub (smul ad U) (c an)
  | 11 => sub (smul ad V) (c an)
  | 12 => sub (smul ad T) (c an)
  | _ => c 1

lemma codeE_nonneg (an : ℤ) (ad : ℕ) (code : ℕ) {u v t : ℝ} (h : GramCut an ad u v t) :
    0 ≤ (codeE an ad code).ev u v t := by
  obtain ⟨⟨hu, hv, ht, hd⟩, hau, hav, hat⟩ := h
  have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu)
  have hv' := abs_le.1 ((sq_le_one_iff_abs_le_one v).1 hv)
  have ht' := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht)
  match code with
  | 0 => simp only [codeE, ev_sub, ev_c, ev_sq, ev_U]; push_cast; linarith
  | 1 => simp only [codeE, ev_sub, ev_c, ev_sq, ev_V]; push_cast; linarith
  | 2 => simp only [codeE, ev_sub, ev_c, ev_sq, ev_T]; push_cast; linarith
  | 3 =>
    simp only [codeE, ev_sub, ev_add, ev_c, ev_smul, ev_mul, ev_sq, ev_U, ev_V, ev_T]
    push_cast
    linarith
  | 4 => simp only [codeE, ev_sub, ev_c, ev_U]; push_cast; linarith [hu'.2]
  | 5 => simp only [codeE, ev_add, ev_c, ev_U]; push_cast; linarith [hu'.1]
  | 6 => simp only [codeE, ev_sub, ev_c, ev_V]; push_cast; linarith [hv'.2]
  | 7 => simp only [codeE, ev_add, ev_c, ev_V]; push_cast; linarith [hv'.1]
  | 8 => simp only [codeE, ev_sub, ev_c, ev_T]; push_cast; linarith [ht'.2]
  | 9 => simp only [codeE, ev_add, ev_c, ev_T]; push_cast; linarith [ht'.1]
  | 10 => simp only [codeE, ev_sub, ev_smul, ev_c, ev_U]; push_cast; linarith
  | 11 => simp only [codeE, ev_sub, ev_smul, ev_c, ev_V]; push_cast; linarith
  | 12 => simp only [codeE, ev_sub, ev_smul, ev_c, ev_T]; push_cast; linarith
  | j + 13 => simp only [codeE, ev_c]; norm_num

/-- The product of the multipliers with the given codes (`[]` is `1`). -/
def gE (an : ℤ) (ad : ℕ) (g : List ℕ) : Ex :=
  g.foldr (fun code acc => mul (codeE an ad code) acc) (c 1)

lemma gE_nonneg (an : ℤ) (ad : ℕ) (g : List ℕ) {u v t : ℝ} (h : GramCut an ad u v t) :
    0 ≤ (gE an ad g).ev u v t := by
  induction g with
  | nil => simp [gE]
  | cons code g ih =>
    simp only [gE, List.foldr_cons, ev_mul] at ih ⊢
    exact mul_nonneg (codeE_nonneg an ad code h) ih

lemma gramOK_swap12 {u v t : ℝ} (h : GramOK u v t) : GramOK v u t := by
  obtain ⟨hu, hv, ht, hd⟩ := h
  exact ⟨hv, hu, ht, by linarith⟩

lemma gramOK_swap23 {u v t : ℝ} (h : GramOK u v t) : GramOK u t v := by
  obtain ⟨hu, hv, ht, hd⟩ := h
  exact ⟨hu, ht, hv, by linarith⟩

lemma gramCut_swap12 {an : ℤ} {ad : ℕ} {u v t : ℝ} (h : GramCut an ad u v t) :
    GramCut an ad v u t :=
  ⟨gramOK_swap12 h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma gramCut_swap23 {an : ℤ} {ad : ℕ} {u v t : ℝ} (h : GramCut an ad u v t) :
    GramCut an ad u t v :=
  ⟨gramOK_swap23 h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- The variable permutation with code `s` (`0, …, 5`), as a triple of variable codes. -/
def perm3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 1)
  | 2 => (1, 0, 2)
  | 3 => (1, 2, 0)
  | 4 => (2, 0, 1)
  | _ => (2, 1, 0)

lemma gramCut_perm3 (an : ℤ) (ad : ℕ) (s : ℕ) {u v t : ℝ} (h : GramCut an ad u v t) :
    GramCut an ad (varVal u v t (perm3 s).1) (varVal u v t (perm3 s).2.1)
      (varVal u v t (perm3 s).2.2) := by
  match s with
  | 0 => simpa [perm3, varVal] using h
  | 1 => simpa [perm3, varVal] using gramCut_swap23 h
  | 2 => simpa [perm3, varVal] using gramCut_swap12 h
  | 3 => simpa [perm3, varVal] using gramCut_swap23 (gramCut_swap12 h)
  | 4 => simpa [perm3, varVal] using gramCut_swap12 (gramCut_swap23 h)
  | s + 5 => simpa [perm3, varVal] using gramCut_swap12 (gramCut_swap23 (gramCut_swap12 h))

/-- An SOS block: multiplier codes `g`, variable permutation `σ`, monomial basis `z`, and the
positive semidefinite Gram data `B`. -/
structure SBlk where
  g : List ℕ
  σ : ℕ
  z : List (ℕ × ℕ × ℕ)
  B : Blk

/-- The polynomial `Λ · g(σx) · (zᵀ S z)(σx)` of an SOS block. -/
def sblkE (an : ℤ) (ad : ℕ) (s : SBlk) : Ex :=
  sbst (perm3 s.σ).1 (perm3 s.σ).2.1 (perm3 s.σ).2.2 (mul (gE an ad s.g) (sqfE s.B s.z))

lemma sblkE_nonneg (an : ℤ) (ad : ℕ) {s : SBlk} (h : s.B.ok s.z.length = true) {u v t : ℝ}
    (hg : GramCut an ad u v t) : 0 ≤ (sblkE an ad s).ev u v t := by
  rw [sblkE, ev_sbst, ev_mul]
  exact mul_nonneg (gE_nonneg an ad s.g (gramCut_perm3 an ad s.σ hg)) (sqfE_nonneg h _ _ _)

/-! ## The certificate and its soundness -/

open scoped RealInnerProductSpace

/-- The empty block. -/
def Blk.empty : Blk := ⟨[], [], []⟩

/-- The polynomial `∑_j h_j (u^j + v^j + t^j)`. -/
def hE (h : List ℤ) : Ex :=
  sumRange h.length fun j => smulNZ (h.getD j 0) (add (add (mon j 0 0) (mon 0 j 0)) (mon 0 0 j))

lemma ev_hE (h : List ℤ) (u v t : ℝ) :
    (hE h).ev u v t
      = ∑ j ∈ Finset.range h.length, (h.getD j 0 : ℝ) * (u ^ j + v ^ j + t ^ j) := by
  simp only [hE, ev_sumRange, ev_smulNZ, ev_add, ev_mon, pow_zero, mul_one, one_mul]

/-- A three-point certificate for `n` points: `H(x) = ∑_j h_j x^j / Λ`, `e = eps / Λ`, the cut
`a = an / ad` (`an = -1`, `ad = 1` for no cut), the `F`-blocks `F_k` (in the basis `uᵃ vᵇ Q_k`) and
the SOS blocks, all over the common denominator `Λ = Lam`. -/
structure Cert3 where
  n : ℕ
  Lam : ℕ
  an : ℤ
  ad : ℕ
  h : List ℤ
  eps : ℤ
  F : List Blk
  S : List SBlk

namespace Cert3

/-- The `k`-th `F`-block. -/
def blk (cf : Cert3) (k : ℕ) : Blk := cf.F.getD k Blk.empty

/-- The size of the `k`-th `F`-block. -/
def m (cf : Cert3) (k : ℕ) : ℕ := (cf.blk k).Δ.length

/-- The number of `F`-blocks. -/
def K (cf : Cert3) : ℕ := cf.F.length

/-- The `k`-th `F`-matrix. -/
noncomputable def Fm (cf : Cert3) (k : ℕ) : Matrix (Fin (cf.m k)) (Fin (cf.m k)) ℝ :=
  fmat (cf.m k) cf.Lam (cf.blk k)

/-- The polynomial minorant `H`. -/
noncomputable def Hf (cf : Cert3) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range cf.h.length, (cf.h.getD j 0 : ℝ) * x ^ j) / cf.Lam

/-- The polynomial identity, scaled by `6 (n-1) C(n,2) Λ`, as an expression. -/
def idE (cf : Cert3) : Ex :=
  sub (sub (sub (smul (2 * ((cf.n : ℤ) - 1) * (cf.n.choose 2 : ℕ)) (hE cf.h))
        (c (6 * ((cf.n : ℤ) - 1) * cf.eps)))
      (smul (cf.n.choose 2 : ℕ) (ftotE cf.n cf.K fun k => fkE (cf.m k) (cf.blk k) k)))
    (smul (6 * ((cf.n : ℤ) - 1) * (cf.n.choose 2 : ℕ)) (sumE (cf.S.map (sblkE cf.an cf.ad))))

end Cert3

/-- The Kronecker check that an expression vanishes identically. -/
def chk (e : Ex) : Bool :=
  decide (e.kev (Nat.log2 e.l1 + 1) (max e.dx (max e.dy e.dz) + 1) = 0)

lemma chk_sound {e : Ex} (h : chk e = true) (u v t : ℝ) : e.ev u v t = 0 := by
  have hk := of_decide_eq_true h
  refine Ex.ev_eq_zero_of_kev e (Nat.log2 e.l1 + 1) (max e.dx (max e.dy e.dz) + 1)
    ?_ ?_ ?_ ?_ hk u v t
  · omega
  · omega
  · omega
  · exact Nat.lt_log2_self

namespace Cert3

/-- The computable check. -/
def check (cf : Cert3) : Bool :=
  decide (3 ≤ cf.n) && decide (0 < cf.Lam) && decide (0 < cf.ad) &&
  (List.range cf.K).all (fun k => (cf.blk k).ok (cf.m k)) &&
  cf.S.all (fun s => s.B.ok s.z.length) && chk cf.idE

lemma check_parts {cf : Cert3} (h : cf.check = true) :
    3 ≤ cf.n ∧ 0 < cf.Lam ∧ 0 < cf.ad ∧ (∀ k < cf.K, (cf.blk k).ok (cf.m k) = true) ∧
    (cf.S.all (fun s => s.B.ok s.z.length) = true) ∧ chk cf.idE = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h2', fun k hk => ?_, h4, h5⟩
  exact (List.all_eq_true.mp h3) k (List.mem_range.mpr hk)

end Cert3

lemma sos_sum_nonneg (an : ℤ) (ad : ℕ) (S : List SBlk)
    (hS : S.all (fun s => s.B.ok s.z.length) = true) {u v t : ℝ} (hg : GramCut an ad u v t) :
    0 ≤ ((S.map (sblkE an ad)).map fun e => e.ev u v t).sum := by
  refine List.sum_nonneg fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨e, ⟨s, hs, rfl⟩, rfl⟩ := hx
  exact sblkE_nonneg an ad (List.all_eq_true.mp hS s hs) hg

/-- The real-number algebra at the end of the soundness proof. -/
lemma final_ineq {n' C Λ Hs eps A Ssum : ℝ} (hn : 3 ≤ n') (hC : 0 < C) (hΛ : 0 < Λ)
    (hS : 0 ≤ Ssum)
    (hev : 2 * (n' - 1) * C * Hs - 6 * (n' - 1) * eps - C * (6 * (n' - 1) * Λ * A)
      - 6 * (n' - 1) * C * Ssum = 0) :
    A ≤ (Hs / Λ) / 3 - (eps / Λ) / C := by
  have h2 : 2 * (n' - 1) ≠ 0 := by
    have : 0 < 2 * (n' - 1) := by linarith
    exact this.ne'
  have hz : Hs * C - 3 * eps - 3 * Λ * C * A - 3 * C * Ssum = 0 := by
    refine mul_left_cancel₀ h2 ?_
    linear_combination hev
  have e : (Hs / Λ) / 3 - (eps / Λ) / C - A - Ssum / Λ
      = (Hs * C - 3 * eps - 3 * Λ * C * A - 3 * C * Ssum) / (3 * Λ * C) := by
    have hΛ' : Λ ≠ 0 := hΛ.ne'
    have hC' : C ≠ 0 := hC.ne'
    field_simp
  rw [hz, zero_div] at e
  have : 0 ≤ Ssum / Λ := div_nonneg hS hΛ.le
  linarith

namespace Cert3

lemma Hf_sum (cf : Cert3) (u v t : ℝ) :
    cf.Hf u + cf.Hf v + cf.Hf t
      = (∑ j ∈ Finset.range cf.h.length, (cf.h.getD j 0 : ℝ) * (u ^ j + v ^ j + t ^ j))
        / cf.Lam := by
  unfold Hf
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pointwise inequality on Gram triples of the cut. -/
lemma hpt_gramCut (cf : Cert3) (hc : cf.check = true) {u v t : ℝ} (hg : GramCut cf.an cf.ad u v t) :
    ∑ k ∈ Finset.range cf.K, matDot (cf.Fm k) (Rk cf.n (cf.m k) k u v t)
      ≤ (cf.Hf u + cf.Hf v + cf.Hf t) / 3 - ((cf.eps : ℝ) / cf.Lam) / (cf.n.choose 2 : ℕ) := by
  obtain ⟨hn, hL, hA, hF, hS, hz⟩ := check_parts hc
  have hev := chk_sound hz u v t
  simp only [idE, ev_sub, ev_smul, ev_c, ev_hE, ev_ftotE, ev_sumE] at hev
  have hnr : (3 : ℝ) ≤ cf.n := by exact_mod_cast hn
  have hn1 : (cf.n : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (cf.n : ℝ) - 1 := by linarith
    exact this.ne'
  have hLpos : (0 : ℝ) < cf.Lam := by exact_mod_cast hL
  have hC : (0 : ℝ) < (cf.n.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hFp : ∑ k ∈ Finset.range cf.K,
        ftotTerm cf.n (fun a b c => (fkE (cf.m k) (cf.blk k) k).ev a b c) u v t
      = 6 * ((cf.n : ℝ) - 1) * cf.Lam
        * ∑ k ∈ Finset.range cf.K, matDot (cf.Fm k) (Rk cf.n (cf.m k) k u v t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (key_F (cf.blk k) k cf.n hLpos.ne' hn1 u v t).symm
  rw [hFp] at hev
  push_cast at hev
  rw [Hf_sum]
  exact final_ineq hnr hC hLpos (sos_sum_nonneg cf.an cf.ad cf.S hS hg) hev

lemma gramCut_of_le {cf : Cert3} (hA : 0 < cf.ad) {u v t : ℝ} (hg : GramOK u v t)
    (hu : (cf.an : ℝ) / cf.ad ≤ u) (hv : (cf.an : ℝ) / cf.ad ≤ v)
    (ht : (cf.an : ℝ) / cf.ad ≤ t) : GramCut cf.an cf.ad u v t := by
  have hp : (0 : ℝ) < cf.ad := by exact_mod_cast hA
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hp] at hu; linarith
  · rw [div_le_iff₀ hp] at hv; linarith
  · rw [div_le_iff₀ hp] at ht; linarith

/-- The pointwise inequality required by `three_point_bound_cut` (cut `a = an / ad`). -/
lemma hpt_cut (cf : Cert3) (hc : cf.check = true) {u v t : ℝ} (hg : GramOK u v t)
    (hu : (cf.an : ℝ) / cf.ad ≤ u) (hv : (cf.an : ℝ) / cf.ad ≤ v)
    (ht : (cf.an : ℝ) / cf.ad ≤ t) :
    ∑ k ∈ Finset.range cf.K, matDot (cf.Fm k) (Rk cf.n (cf.m k) k u v t)
      ≤ (cf.Hf u + cf.Hf v + cf.Hf t) / 3 - ((cf.eps : ℝ) / cf.Lam) / (cf.n.choose 2 : ℕ) :=
  hpt_gramCut cf hc (gramCut_of_le (check_parts hc).2.2.1 hg hu hv ht)

/-- The pointwise inequality required by `three_point_bound` (no cut: `an / ad ≤ -1`). -/
lemma hpt (cf : Cert3) (hc : cf.check = true) (hcut : (cf.an : ℝ) / cf.ad ≤ -1) {u v t : ℝ}
    (hg : GramOK u v t) :
    ∑ k ∈ Finset.range cf.K, matDot (cf.Fm k) (Rk cf.n (cf.m k) k u v t)
      ≤ (cf.Hf u + cf.Hf v + cf.Hf t) / 3 - ((cf.eps : ℝ) / cf.Lam) / (cf.n.choose 2 : ℕ) := by
  obtain ⟨hu, hv, ht, hd⟩ := hg
  have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu)
  have hv' := abs_le.1 ((sq_le_one_iff_abs_le_one v).1 hv)
  have ht' := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht)
  exact hpt_cut cf hc ⟨hu, hv, ht, hd⟩ (by linarith) (by linarith) (by linarith)

/-- **Soundness of the checker (no cut).** -/
theorem sound (cf : Cert3) (hc : cf.check = true) (hcut : (cf.an : ℝ) / cf.ad ≤ -1)
    (x : Fin cf.n → R3) (hx : ∀ i, ‖x i‖ = 1) :
    (cf.eps : ℝ) / cf.Lam ≤ ∑ i, ∑ j ∈ Finset.Ioi i, cf.Hf ⟪x i, x j⟫ := by
  obtain ⟨hn, hL, hA, hF, hS, hz⟩ := check_parts hc
  exact three_point_bound hn cf.K cf.m cf.Fm
    (fun k hk => fmat_psd cf.Lam (hF k hk)) cf.Hf _ (fun u v t hg => hpt cf hc hcut hg) x hx

end Cert3

end Cert

end Cert3Block

/- END CERT3 -/



end ThomsonN5
