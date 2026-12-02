import ThomsonN5.Coerce

/-! Ported verbatim from the N = 7 package (Solution.lean lines 13760-14042); generic in N. -/

open Real

section Asm_CertF
/-! # Fast (linear-traversal) checking of sum-of-squares blocks

The blocks `⟨d, l, Δ⟩` of `Cert1` are read by random access (`List.getD`), which costs `O(r³)`
kernel steps per block.  Here the same quadratic form and the same positivity check are
implemented by traversing the coefficient lists once, and proved equivalent to the random-access
versions.  Also: packed integer data (one natural-number literal per array, decoded in the kernel).
-/

namespace ThomsonN5

open Kron Kron.Ex
namespace Cert

open ThreePoint

/-! ## Packed integer data -/

/-- `n` signed fields of `B` bits (offset binary, least significant first) packed in `x`. -/
def unpackI (B : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, x =>
    (((x % (1 <<< B) : ℕ) : ℤ) - ((1 <<< (B - 1) : ℕ) : ℤ)) :: unpackI B n (x >>> B)

/-- `rows` rows of `cols` fields of `B` bits each. -/
def unpackM (B cols : ℕ) : ℕ → ℕ → List (List ℤ)
  | 0, _ => []
  | rows + 1, x =>
    unpackI B cols (x % (1 <<< (B * cols))) :: unpackM B cols rows (x >>> (B * cols))

/-- A block `⟨d, l, Δ⟩` of size `r` from three packed integers with field widths `Bd Bl BD`. -/
def mkBlk (r Bd Bl BD xd xl xD : ℕ) : Blk :=
  ⟨unpackI Bd r xd, unpackM Bl r r xl, unpackM BD r r xD⟩

/-! ## The quadratic form of a block, by list traversal -/

/-- The value of the monomial with exponent triple `τ`. -/
noncomputable def mv (u v t : ℝ) (τ : ℕ × ℕ × ℕ) : ℝ := u ^ τ.1 * v ^ τ.2.1 * t ^ τ.2.2

/-- `∑_a x_a z_a` where `z_a` runs through the monomials `τs` (missing `x_a` count as `0`). -/
def linF : List (ℕ × ℕ × ℕ) → List ℤ → Ex
  | [], _ => c 0
  | τ :: τs, xs => add (smulNZ (xs.headD 0) (mon τ.1 τ.2.1 τ.2.2)) (linF τs xs.tail)

/-- `∑_q d_q (l_q · z)²` with `q` running through the list `fs` (only its length matters). -/
def sqF (zs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → List ℤ → List (List ℤ) → Ex
  | [], _, _ => c 0
  | _ :: fs, ds, ls =>
    add (smulNZ (ds.headD 0) (sq (linF zs (ls.headD [])))) (sqF zs fs ds.tail ls.tail)

/-- `∑_c x_c z_a z_c` along a row. -/
def rowF (ta : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → List ℤ → Ex
  | [], _ => c 0
  | τ :: τs, xs =>
    add (smulNZ (xs.headD 0) (mon (ta.1 + τ.1) (ta.2.1 + τ.2.1) (ta.2.2 + τ.2.2)))
      (rowF ta τs xs.tail)

/-- `∑_{a,c} Δ_{ac} z_a z_c`. -/
def quadF (zs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → List (List ℤ) → Ex
  | [], _ => c 0
  | ta :: tas, rows => add (rowF ta zs (rows.headD [])) (quadF zs tas rows.tail)

/-- The quadratic form `∑_q d_q (l_q · z)² + zᵀ Δ z` of a block, built by list traversal. -/
def sqfF (b : Blk) (zs : List (ℕ × ℕ × ℕ)) : Ex :=
  add (sqF zs zs b.d b.l) (quadF zs zs b.Δ)

lemma getD_tail_succ (xs : List ℤ) (a : ℕ) : xs.tail.getD a 0 = xs.getD (a + 1) 0 := by
  cases xs <;> simp

lemma getD_tail_succ' (xs : List (List ℤ)) (a : ℕ) : xs.tail.getD a [] = xs.getD (a + 1) [] := by
  cases xs <;> simp

lemma ev_linF (u v t : ℝ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    (linF τs xs).ev u v t
      = ∑ a ∈ Finset.range τs.length, (xs.getD a 0 : ℝ) * mv u v t (τs.getD a (0, 0, 0)) := by
  intro τs
  induction τs with
  | nil => intro xs; simp [linF]
  | cons τ τs ih =>
    intro xs
    rw [List.length_cons, Finset.sum_range_succ', linF, ev_add, ev_smulNZ, ih xs.tail]
    simp only [ev_mon, mv, List.getD_cons_succ, List.getD_cons_zero, getD_tail_succ]
    rw [add_comm]
    congr 1
    cases xs <;> simp

lemma ev_rowF (u v t : ℝ) (ta : ℕ × ℕ × ℕ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    (rowF ta τs xs).ev u v t
      = ∑ a ∈ Finset.range τs.length,
          (xs.getD a 0 : ℝ) * (mv u v t ta * mv u v t (τs.getD a (0, 0, 0))) := by
  intro τs
  induction τs with
  | nil => intro xs; simp [rowF]
  | cons τ τs ih =>
    intro xs
    rw [List.length_cons, Finset.sum_range_succ', rowF, ev_add, ev_smulNZ, ih xs.tail]
    simp only [ev_mon, mv, List.getD_cons_succ, List.getD_cons_zero, getD_tail_succ, pow_add]
    rw [add_comm]
    congr 1
    cases xs <;> simp [mul_comm, mul_left_comm, mul_assoc]

lemma ev_quadF (u v t : ℝ) (zs : List (ℕ × ℕ × ℕ)) : ∀ (tas : List (ℕ × ℕ × ℕ))
    (rows : List (List ℤ)),
    (quadF zs tas rows).ev u v t
      = ∑ a ∈ Finset.range tas.length, ∑ c ∈ Finset.range zs.length,
          ((rows.getD a []).getD c 0 : ℝ)
            * (mv u v t (tas.getD a (0, 0, 0)) * mv u v t (zs.getD c (0, 0, 0))) := by
  intro tas
  induction tas with
  | nil => intro rows; simp [quadF]
  | cons ta tas ih =>
    intro rows
    rw [List.length_cons, Finset.sum_range_succ', quadF, ev_add, ev_rowF, ih rows.tail]
    simp only [getD_tail_succ']
    rw [add_comm]
    congr 1
    cases rows <;> simp

lemma ev_sqF (u v t : ℝ) (zs : List (ℕ × ℕ × ℕ)) : ∀ (fs : List (ℕ × ℕ × ℕ)) (ds : List ℤ)
    (ls : List (List ℤ)),
    (sqF zs fs ds ls).ev u v t
      = ∑ q ∈ Finset.range fs.length, (ds.getD q 0 : ℝ)
          * (∑ a ∈ Finset.range zs.length, ((ls.getD q []).getD a 0 : ℝ)
              * mv u v t (zs.getD a (0, 0, 0))) ^ 2 := by
  intro fs
  induction fs with
  | nil => intro ds ls; simp [sqF]
  | cons f fs ih =>
    intro ds ls
    rw [List.length_cons, Finset.sum_range_succ', sqF, ev_add, ev_smulNZ, ev_sq, ev_linF,
      ih ds.tail ls.tail]
    simp only [getD_tail_succ, getD_tail_succ']
    rw [add_comm]
    congr 1
    cases ds <;> cases ls <;> simp

/-- The list-traversal form of a block has the same value as the random-access form. -/
lemma ev_sqfF (b : Blk) (zs : List (ℕ × ℕ × ℕ)) (u v t : ℝ) :
    (sqfF b zs).ev u v t = (sqfE b zs).ev u v t := by
  rw [sqfF, ev_add, ev_sqF, ev_quadF, ev_sqfE]
  have h2 : (∑ a ∈ Finset.range zs.length, ∑ c ∈ Finset.range zs.length,
        ((b.Δ.getD a []).getD c 0 : ℝ)
          * (mv u v t (zs.getD a (0, 0, 0)) * mv u v t (zs.getD c (0, 0, 0))))
      = ∑ a ∈ Finset.range zs.length, ∑ c ∈ Finset.range zs.length,
        zval zs u v t a * (b.del a c : ℝ) * zval zs u v t c := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Blk.del, zval, zt, mv]
    ring
  rw [h2]
  rfl

/-! ## The positivity check, by list traversal -/

/-- The first `n` columns of a matrix, as rows (short rows padded with `0`). -/
def transposeSq : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, M => (M.map fun row => row.headD 0) :: transposeSq n (M.map List.tail)

/-- `∑_{j ≠ i} |x_j|` along a list whose first position is `k`. -/
def offAbs (i : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, x :: xs => (if i = k then 0 else |x|) + offAbs i (k + 1) xs

/-- Diagonal dominance of all rows (row `i` counted from `k`). -/
def domAll : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | k, row :: rows => decide (offAbs k 0 row ≤ row.getD k 0) && domAll (k + 1) rows

/-- The fast computable check: pivots nonnegative, `Δ` symmetric and diagonally dominant. -/
def okF (r : ℕ) (b : Blk) : Bool :=
  b.d.all (fun x => decide (0 ≤ x)) &&
  decide (b.Δ.map (List.take r) = transposeSq r b.Δ) &&
  domAll 0 b.Δ

lemma getD_map_list (f : List ℤ → List ℤ) (hf : f [] = []) (M : List (List ℤ)) (i : ℕ) :
    (M.map f).getD i [] = f (M.getD i []) := by
  have := List.getD_map M ([] : List ℤ) (n := i) f
  rwa [hf] at this

lemma transposeSq_getD : ∀ (n : ℕ) (M : List (List ℤ)) (i : ℕ), i < n → ∀ j,
    ((transposeSq n M).getD i []).getD j 0 = (M.getD j []).getD i 0 := by
  intro n
  induction n with
  | zero => intro M i hi; omega
  | succ n ih =>
    intro M i hi j
    cases i with
    | zero =>
      simp only [transposeSq, List.getD_cons_zero]
      have := List.getD_map M ([] : List ℤ) (n := j) (fun row => row.headD 0)
      simp only [List.headD_nil] at this
      rw [this]
      generalize M.getD j [] = row
      cases row <;> simp
    | succ i =>
      simp only [transposeSq, List.getD_cons_succ]
      rw [ih (M.map List.tail) i (by omega) j, getD_map_list List.tail rfl]
      generalize M.getD j [] = row
      cases row <;> simp

lemma offAbs_eq (i : ℕ) : ∀ (row : List ℤ) (k : ℕ), offAbs i k row
    = ∑ j ∈ Finset.range row.length, (if i = k + j then (0 : ℤ) else |row.getD j 0|) := by
  intro row
  induction row with
  | nil => intro k; simp [offAbs]
  | cons x xs ih =>
    intro k
    rw [List.length_cons, Finset.sum_range_succ', offAbs, ih (k + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by omega]

lemma sum_range_le_offAbs (i r : ℕ) (row : List ℤ) :
    ∑ j ∈ Finset.range r, (if i = j then (0 : ℤ) else |row.getD j 0|) ≤ offAbs i 0 row := by
  rw [offAbs_eq]
  simp only [zero_add]
  set g : ℕ → ℤ := fun j => if i = j then (0 : ℤ) else |row.getD j 0| with hg
  have hnn : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; split_ifs <;> simp
  have hz : ∀ j, row.length ≤ j → g j = 0 := fun j hj => by
    simp only [hg, List.getD_eq_default _ _ hj]; split_ifs <;> simp
  calc ∑ j ∈ Finset.range r, g j ≤ ∑ j ∈ Finset.range (r + row.length), g j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (Nat.le_add_right _ _)) fun j _ _ => hnn j
    _ = ∑ j ∈ Finset.range row.length, g j := by
        symm
        refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left _ _)) ?_
        intro j hj hj'
        exact hz j (by simpa using hj')

lemma domAll_spec : ∀ (M : List (List ℤ)) (k : ℕ), domAll k M = true → ∀ i,
    offAbs (k + i) 0 (M.getD i []) ≤ (M.getD i []).getD (k + i) 0 := by
  intro M
  induction M with
  | nil => intro k _ i; simp [offAbs]
  | cons row rows ih =>
    intro k h i
    simp only [domAll, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (k + 1) h.2 i
      simpa [show k + (i + 1) = k + 1 + i by omega] using this

lemma getD_nonneg_of_all : ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → ∀ i, 0 ≤ l.getD i 0 := by
  intro l
  induction l with
  | nil => intro _ i; simp
  | cons x xs ih =>
    intro h i
    cases i with
    | zero => simpa using h x (by simp)
    | succ i => simpa using ih (fun y hy => h y (by simp [hy])) i

/-- Soundness of the fast check: it implies the random-access check of `Cert1`. -/
lemma okF_sound {r : ℕ} {b : Blk} (h : okF r b = true) : b.ok r = true := by
  simp only [okF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hsym⟩, hdom⟩ := h
  have hsym' : ∀ i < r, ∀ j < r, b.del i j = b.del j i := by
    intro i hi j hj
    have h1 : ((b.Δ.map (List.take r)).getD i []).getD j 0 = (b.Δ.getD i []).getD j 0 := by
      rw [getD_map_list (List.take r) (by simp)]
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hsym] at h1
    rw [transposeSq_getD r b.Δ i hi j] at h1
    simp only [Blk.del]
    exact h1.symm
  simp only [Blk.ok, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  intro i hi
  refine ⟨⟨?_, fun j hj => hsym' i hi j hj⟩, ?_⟩
  · exact getD_nonneg_of_all hd i
  · rw [Blk.list_sum_range_map (fun j => if i = j then (0 : ℤ) else |b.del i j|) r]
    have h2 := domAll_spec b.Δ 0 hdom i
    simp only [zero_add] at h2
    refine le_trans (sum_range_le_offAbs i r (b.Δ.getD i [])) (le_trans h2 ?_)
    simp [Blk.del]

end Cert
end ThomsonN5

end Asm_CertF

