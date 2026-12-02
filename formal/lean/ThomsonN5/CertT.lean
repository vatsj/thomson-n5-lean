import ThomsonN5.CertF
import ThomsonN5.Typed3

/-! Typed certificate checker `TCert` for `n = 5` (ring size 3). Adapted from the N = 7 package
(Solution.lean lines 14043-15098) by `certs/port_certT.py`. Changes: `lamAE` is `3 Λ lamA` (was `5 Λ`),
`lamBE` is `2 Λ lamB` (was `4 Λ`), `lamGE` is `Λ lamG` (was `30 Λ`), with the `n = 3` slack formulas of
`Typed3`; `sound_lo` is for `Fin 5`. Everything else is verbatim. -/

open Real

section Asm_CertT
namespace ThomsonN5

open Kron Kron.Ex
namespace Cert

open ThreePoint

/-! ## Multiplier atoms of the typed certificates -/

/-- The multiplier with code `j`: those of `codeE` (`G` is code `3`, `1 - x` are codes `4, 6, 8`,
the cut `ad·x - an` are codes `10, 11, 12`), and code `13`, the band `bn - bd·u`. -/
def codeT (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (j : ℕ) : Ex :=
  if j = 13 then sub (c bn) (smul bd U) else codeE an ad j

lemma codeT_nonneg (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (j : ℕ) {u v t : ℝ}
    (h : GramCut an ad u v t) (hb : (bd : ℝ) * u ≤ bn) :
    0 ≤ (codeT an ad bn bd j).ev u v t := by
  unfold codeT
  split_ifs with hj
  · simp only [ev_sub, ev_c, ev_smul, ev_U]
    push_cast
    linarith
  · exact codeE_nonneg an ad j h

/-- The product of the multipliers with the given codes (`[]` is `1`). -/
def gT (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (g : List ℕ) : Ex :=
  g.foldr (fun code acc => mul (codeT an ad bn bd code) acc) (c 1)

lemma gT_nonneg (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (g : List ℕ) {u v t : ℝ}
    (h : GramCut an ad u v t) (hb : (bd : ℝ) * u ≤ bn) :
    0 ≤ (gT an ad bn bd g).ev u v t := by
  induction g with
  | nil => simp [gT]
  | cons code g ih =>
    simp only [gT, List.foldr_cons, ev_mul] at ih ⊢
    exact mul_nonneg (codeT_nonneg an ad bn bd code h hb) ih

/-- A typed SOS block: multiplier codes `g`, monomial basis `z`, and the Gram data (pivots `d`,
columns `l`, remainder `Δ`) packed into three integers `xd xl xD` with field widths `Bd Bl BD`
(`r` is the size of the block). -/
structure TBlk where
  g : List ℕ
  z : List (ℕ × ℕ × ℕ)
  r : ℕ
  Bd : ℕ
  Bl : ℕ
  BD : ℕ
  xd : ℕ
  xl : ℕ
  xD : ℕ

/-- The Gram data of a typed block. -/
def TBlk.B (s : TBlk) : Blk := mkBlk s.r s.Bd s.Bl s.BD s.xd s.xl s.xD

/-- The polynomial `g · (zᵀ M z)` of a typed SOS block. -/
def tblkE (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (s : TBlk) : Ex :=
  mul (gT an ad bn bd s.g) (sqfF s.B s.z)

lemma tblkE_nonneg (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) {s : TBlk}
    (h : okF s.z.length s.B = true) {u v t : ℝ} (hg : GramCut an ad u v t)
    (hb : (bd : ℝ) * u ≤ bn) : 0 ≤ (tblkE an ad bn bd s).ev u v t := by
  rw [tblkE, ev_mul, ev_sqfF]
  exact mul_nonneg (gT_nonneg an ad bn bd s.g hg hb) (sqfE_nonneg (okF_sound h) _ _ _)

lemma tsum_nonneg (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk)
    (hS : S.all (fun s => okF s.z.length s.B) = true) {u v t : ℝ} (hg : GramCut an ad u v t)
    (hb : (bd : ℝ) * u ≤ bn) :
    0 ≤ ((S.map (tblkE an ad bn bd)).map fun e => e.ev u v t).sum := by
  refine List.sum_nonneg fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨e, ⟨s, hs, rfl⟩, rfl⟩ := hx
  exact tblkE_nonneg an ad bn bd (List.all_eq_true.mp hS s hs) hg hb

/-! ## Kronecker values of the quadratic form of a block -/

lemma cast_kev (w D : ℕ) (e : Ex) :
    ((e.kev w D : ℤ) : ℝ) = e.ev ((2 : ℝ) ^ w) ((2 : ℝ) ^ (w * D)) ((2 : ℝ) ^ (w * D * D)) := by
  induction e with
  | c n => simp [Ex.kev, Ex.ev]
  | mon a b d =>
    simp only [Ex.kev, Ex.ev]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  | add p q ihp ihq => simp only [Ex.kev, Ex.ev, Int.cast_add, ihp, ihq]
  | mul p q ihp ihq => simp only [Ex.kev, Ex.ev, Int.cast_mul, ihp, ihq]

/-- The Kronecker weight `2^(w · code)` of the `a`-th basis monomial. -/
def kw (w D : ℕ) (zs : List (ℕ × ℕ × ℕ)) (a : ℕ) : ℤ :=
  ((2 ^ (w * ((zt zs a).1 + D * (zt zs a).2.1 + D * D * (zt zs a).2.2)) : ℕ) : ℤ)

lemma zval_two (zs : List (ℕ × ℕ × ℕ)) (w D a : ℕ) :
    zval zs ((2 : ℝ) ^ w) ((2 : ℝ) ^ (w * D)) ((2 : ℝ) ^ (w * D * D)) a
      = ((kw w D zs a : ℤ) : ℝ) := by
  simp only [zval, kw]
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

/-- The value of the quadratic form `∑_q d_q (l_q · P)² + Pᵀ Δ P` of a block at the weights `P`. -/
def sqfVal (b : Blk) (n : ℕ) (P : ℕ → ℤ) : ℤ :=
  ∑ q ∈ Finset.range n, b.dq q * (∑ a ∈ Finset.range n, b.lq q a * P a) ^ 2
    + ∑ a ∈ Finset.range n, ∑ c ∈ Finset.range n, P a * b.del a c * P c

lemma kev_sqfF (b : Blk) (zs : List (ℕ × ℕ × ℕ)) (w D : ℕ) :
    (sqfF b zs).kev w D = sqfVal b zs.length (kw w D zs) := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_kev, ev_sqfF, ev_sqfE]
  simp only [sqfVal, zval_two]
  push_cast
  rfl

/-! ## Size bounds of packed blocks -/

lemma natAbs_field_le (B x : ℕ) (hB : 0 < B) :
    ((((x % (1 <<< B) : ℕ) : ℤ) - ((1 <<< (B - 1) : ℕ) : ℤ))).natAbs ≤ 2 ^ (B - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  have h1 : (1 <<< (k + 1) : ℕ) = 2 * 2 ^ k := by
    rw [Nat.one_shiftLeft, pow_succ]; ring
  have h2 : (1 <<< (k + 1 - 1) : ℕ) = 2 ^ k := by
    rw [Nat.add_sub_cancel, Nat.one_shiftLeft]
  have h3 : x % (1 <<< (k + 1)) < 2 * 2 ^ k := by
    rw [← h1]; exact Nat.mod_lt _ (by rw [h1]; positivity)
  rw [h2, Nat.add_sub_cancel]
  omega

lemma unpackI_natAbs_le (B : ℕ) (hB : 0 < B) : ∀ (n x : ℕ), ∀ v ∈ unpackI B n x,
    v.natAbs ≤ 2 ^ (B - 1)
  | 0, _ => by simp [unpackI]
  | n + 1, x => by
    intro v hv
    simp only [unpackI, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact natAbs_field_le B x hB
    · exact unpackI_natAbs_le B hB n (x >>> B) v hv

lemma unpackM_natAbs_le (B cols : ℕ) (hB : 0 < B) : ∀ (rows x : ℕ), ∀ row ∈ unpackM B cols rows x,
    ∀ v ∈ row, v.natAbs ≤ 2 ^ (B - 1)
  | 0, _ => by simp [unpackM]
  | rows + 1, x => by
    intro row hrow v hv
    simp only [unpackM, List.mem_cons] at hrow
    rcases hrow with rfl | hrow
    · exact unpackI_natAbs_le B hB cols _ v hv
    · exact unpackM_natAbs_le B cols hB rows _ row hrow v hv

lemma l1_smulNZ_le (a : ℤ) (e : Ex) : (smulNZ a e).l1 ≤ a.natAbs * e.l1 := by
  unfold smulNZ
  split_ifs with h
  · simp [Ex.l1]
  · simp [Ex.smul, Ex.l1]

lemma l1_linF_le (M : ℕ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    (∀ x ∈ xs, x.natAbs ≤ M) → (linF τs xs).l1 ≤ τs.length * M
  | [], xs, _ => by simp [linF, Ex.l1]
  | τ :: τs, xs, h => by
    have hh : (xs.headD 0).natAbs ≤ M := by
      cases xs with
      | nil => simp
      | cons x xs => exact h x (by simp)
    have ht : ∀ x ∈ xs.tail, x.natAbs ≤ M := fun x hx => h x (List.mem_of_mem_tail hx)
    have h0 := l1_linF_le M τs xs.tail ht
    have h1 := l1_smulNZ_le (xs.headD 0) (mon τ.1 τ.2.1 τ.2.2)
    simp only [linF, Ex.l1, List.length_cons] at h1 h0 ⊢
    nlinarith

lemma l1_rowF_le (ta : ℕ × ℕ × ℕ) (M : ℕ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    (∀ x ∈ xs, x.natAbs ≤ M) → (rowF ta τs xs).l1 ≤ τs.length * M
  | [], xs, _ => by simp [rowF, Ex.l1]
  | τ :: τs, xs, h => by
    have hh : (xs.headD 0).natAbs ≤ M := by
      cases xs with
      | nil => simp
      | cons x xs => exact h x (by simp)
    have ht : ∀ x ∈ xs.tail, x.natAbs ≤ M := fun x hx => h x (List.mem_of_mem_tail hx)
    have h0 := l1_rowF_le ta M τs xs.tail ht
    have h1 := l1_smulNZ_le (xs.headD 0)
      (mon (ta.1 + τ.1) (ta.2.1 + τ.2.1) (ta.2.2 + τ.2.2))
    simp only [rowF, Ex.l1, List.length_cons] at h1 h0 ⊢
    nlinarith

lemma l1_quadF_le (zs : List (ℕ × ℕ × ℕ)) (M : ℕ) : ∀ (tas : List (ℕ × ℕ × ℕ))
    (rows : List (List ℤ)), (∀ row ∈ rows, ∀ x ∈ row, x.natAbs ≤ M) →
    (quadF zs tas rows).l1 ≤ tas.length * (zs.length * M)
  | [], rows, _ => by simp [quadF, Ex.l1]
  | ta :: tas, rows, h => by
    have hh : ∀ x ∈ rows.headD [], x.natAbs ≤ M := by
      cases rows with
      | nil => simp
      | cons row rows => exact h row (by simp)
    have ht : ∀ row ∈ rows.tail, ∀ x ∈ row, x.natAbs ≤ M :=
      fun row hr => h row (List.mem_of_mem_tail hr)
    have h0 := l1_quadF_le zs M tas rows.tail ht
    have h1 := l1_rowF_le ta M zs (rows.headD []) hh
    simp only [quadF, Ex.l1, List.length_cons] at h1 h0 ⊢
    nlinarith

lemma l1_sqF_le (zs : List (ℕ × ℕ × ℕ)) (Md Ml : ℕ) : ∀ (fs : List (ℕ × ℕ × ℕ))
    (ds : List ℤ) (ls : List (List ℤ)), (∀ x ∈ ds, x.natAbs ≤ Md) →
    (∀ row ∈ ls, ∀ x ∈ row, x.natAbs ≤ Ml) →
    (sqF zs fs ds ls).l1 ≤ fs.length * (Md * (zs.length * Ml) ^ 2)
  | [], ds, ls, _, _ => by simp [sqF, Ex.l1]
  | f :: fs, ds, ls, hd, hl => by
    have hh : (ds.headD 0).natAbs ≤ Md := by
      cases ds with
      | nil => simp
      | cons x xs => exact hd x (by simp)
    have hd' : ∀ x ∈ ds.tail, x.natAbs ≤ Md := fun x hx => hd x (List.mem_of_mem_tail hx)
    have hh2 : ∀ x ∈ ls.headD [], x.natAbs ≤ Ml := by
      cases ls with
      | nil => simp
      | cons row rows => exact hl row (by simp)
    have hl' : ∀ row ∈ ls.tail, ∀ x ∈ row, x.natAbs ≤ Ml :=
      fun row hr => hl row (List.mem_of_mem_tail hr)
    have h0 := l1_sqF_le zs Md Ml fs ds.tail ls.tail hd' hl'
    have h1 := l1_smulNZ_le (ds.headD 0) (Ex.sq (linF zs (ls.headD [])))
    have h2 := l1_linF_le Ml zs (ls.headD []) hh2
    have h3 : (Ex.sq (linF zs (ls.headD []))).l1 ≤ (zs.length * Ml) ^ 2 := by
      simp only [Ex.sq, Ex.l1, pow_two]
      exact Nat.mul_le_mul h2 h2
    have h4 : (ds.headD 0).natAbs * (Ex.sq (linF zs (ls.headD []))).l1
        ≤ Md * (zs.length * Ml) ^ 2 := Nat.mul_le_mul hh h3
    simp only [sqF, Ex.l1, List.length_cons] at h0 h1 ⊢
    nlinarith

lemma l1_sqfF_le (b : Blk) (zs : List (ℕ × ℕ × ℕ)) (Md Ml MD : ℕ)
    (hd : ∀ x ∈ b.d, x.natAbs ≤ Md) (hl : ∀ row ∈ b.l, ∀ x ∈ row, x.natAbs ≤ Ml)
    (hD : ∀ row ∈ b.Δ, ∀ x ∈ row, x.natAbs ≤ MD) :
    (sqfF b zs).l1 ≤ zs.length * (Md * (zs.length * Ml) ^ 2) + zs.length * (zs.length * MD) := by
  have h1 := l1_sqF_le zs Md Ml zs b.d b.l hd hl
  have h2 := l1_quadF_le zs MD zs b.Δ hD
  simp only [sqfF, Ex.l1]
  omega

/-! ### Degrees -/

/-- The coordinate `k` (`0, 1, 2`) of an exponent triple. -/
def proj (k : ℕ) (τ : ℕ × ℕ × ℕ) : ℕ := if k = 0 then τ.1 else if k = 1 then τ.2.1 else τ.2.2

/-- The degree of an expression in the variable with code `k`. -/
def degK (k : ℕ) : Ex → ℕ
  | .c _ => 0
  | .mon a b d => proj k (a, b, d)
  | .add p q => max (degK k p) (degK k q)
  | .mul p q => degK k p + degK k q

lemma degK_zero (e : Ex) : degK 0 e = e.dx := by
  induction e with
  | c n => simp [degK, Ex.dx]
  | mon a b d => simp [degK, Ex.dx, proj]
  | add p q ihp ihq => simp [degK, Ex.dx, ihp, ihq]
  | mul p q ihp ihq => simp [degK, Ex.dx, ihp, ihq]

lemma degK_one (e : Ex) : degK 1 e = e.dy := by
  induction e with
  | c n => simp [degK, Ex.dy]
  | mon a b d => simp [degK, Ex.dy, proj]
  | add p q ihp ihq => simp [degK, Ex.dy, ihp, ihq]
  | mul p q ihp ihq => simp [degK, Ex.dy, ihp, ihq]

lemma degK_two (e : Ex) : degK 2 e = e.dz := by
  induction e with
  | c n => simp [degK, Ex.dz]
  | mon a b d => simp [degK, Ex.dz, proj]
  | add p q ihp ihq => simp [degK, Ex.dz, ihp, ihq]
  | mul p q ihp ihq => simp [degK, Ex.dz, ihp, ihq]

lemma proj_add (k : ℕ) (a b : ℕ × ℕ × ℕ) :
    proj k (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) = proj k a + proj k b := by
  unfold proj
  split_ifs <;> rfl

lemma proj_eta (k : ℕ) (a : ℕ × ℕ × ℕ) : proj k (a.1, a.2.1, a.2.2) = proj k a := rfl

/-- The largest coordinate `k` among the exponent triples `zs`. -/
def mxs (k : ℕ) (zs : List (ℕ × ℕ × ℕ)) : ℕ := (zs.map (proj k)).foldr max 0

lemma mxs_cons (k : ℕ) (τ : ℕ × ℕ × ℕ) (τs : List (ℕ × ℕ × ℕ)) :
    mxs k (τ :: τs) = max (proj k τ) (mxs k τs) := rfl

lemma degK_smulNZ_le (k : ℕ) (a : ℤ) (e : Ex) : degK k (smulNZ a e) ≤ degK k e := by
  unfold smulNZ
  split_ifs with h
  · simp [degK]
  · simp [Ex.smul, degK]

lemma degK_linF_le (k : ℕ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    degK k (linF τs xs) ≤ mxs k τs
  | [], xs => by simp [linF, degK, mxs]
  | τ :: τs, xs => by
    have h0 := degK_linF_le k τs xs.tail
    have h1 := degK_smulNZ_le k (xs.headD 0) (mon τ.1 τ.2.1 τ.2.2)
    simp only [linF, degK, mxs_cons, proj_eta] at h0 h1 ⊢
    omega

lemma degK_rowF_le (k : ℕ) (ta : ℕ × ℕ × ℕ) : ∀ (τs : List (ℕ × ℕ × ℕ)) (xs : List ℤ),
    degK k (rowF ta τs xs) ≤ proj k ta + mxs k τs
  | [], xs => by simp [rowF, degK, mxs]
  | τ :: τs, xs => by
    have h0 := degK_rowF_le k ta τs xs.tail
    have h1 := degK_smulNZ_le k (xs.headD 0)
      (mon (ta.1 + τ.1) (ta.2.1 + τ.2.1) (ta.2.2 + τ.2.2))
    simp only [rowF, degK, mxs_cons, proj_add] at h0 h1 ⊢
    omega

lemma degK_quadF_le (k : ℕ) (zs : List (ℕ × ℕ × ℕ)) : ∀ (tas : List (ℕ × ℕ × ℕ))
    (rows : List (List ℤ)), degK k (quadF zs tas rows) ≤ mxs k tas + mxs k zs
  | [], rows => by simp [quadF, degK, mxs]
  | ta :: tas, rows => by
    have h0 := degK_quadF_le k zs tas rows.tail
    have h1 := degK_rowF_le k ta zs (rows.headD [])
    simp only [quadF, degK, mxs_cons] at h0 h1 ⊢
    omega

lemma degK_sqF_le (k : ℕ) (zs : List (ℕ × ℕ × ℕ)) : ∀ (fs : List (ℕ × ℕ × ℕ)) (ds : List ℤ)
    (ls : List (List ℤ)), degK k (sqF zs fs ds ls) ≤ 2 * mxs k zs
  | [], ds, ls => by simp [sqF, degK]
  | f :: fs, ds, ls => by
    have h0 := degK_sqF_le k zs fs ds.tail ls.tail
    have h1 := degK_smulNZ_le k (ds.headD 0) (Ex.sq (linF zs (ls.headD [])))
    have h2 := degK_linF_le k zs (ls.headD [])
    simp only [sqF, degK, Ex.sq] at h0 h1 ⊢
    omega

lemma degK_sqfF_le (k : ℕ) (b : Blk) (zs : List (ℕ × ℕ × ℕ)) :
    degK k (sqfF b zs) ≤ 2 * mxs k zs := by
  have h1 := degK_sqF_le k zs zs b.d b.l
  have h2 := degK_quadF_le k zs zs b.Δ
  simp only [sqfF, degK]
  omega

/-! ## Analytic bounds of typed blocks -/

/-- Well-formedness of the packed data of a block (positive widths, size matches the basis). -/
def TBlk.wf (s : TBlk) : Bool :=
  decide (0 < s.Bd) && decide (0 < s.Bl) && decide (0 < s.BD) && decide (s.z.length = s.r)

/-- An analytic bound on the `ℓ¹`-norm of the quadratic form of a packed block. -/
def TBlk.l1B (s : TBlk) : ℕ :=
  s.z.length * (2 ^ (s.Bd - 1) * (s.z.length * 2 ^ (s.Bl - 1)) ^ 2)
    + s.z.length * (s.z.length * 2 ^ (s.BD - 1))

lemma TBlk.l1_le (s : TBlk) (h : s.wf = true) : (sqfF s.B s.z).l1 ≤ s.l1B := by
  simp only [TBlk.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hl⟩, hD⟩, -⟩ := h
  exact l1_sqfF_le s.B s.z _ _ _ (unpackI_natAbs_le s.Bd hd _ _)
    (unpackM_natAbs_le s.Bl s.r hl _ _) (unpackM_natAbs_le s.BD s.r hD _ _)

lemma l1_tblkE_le (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (s : TBlk) (h : s.wf = true) :
    (tblkE an ad bn bd s).l1 ≤ (gT an ad bn bd s.g).l1 * s.l1B := by
  rw [tblkE, Ex.l1]
  exact Nat.mul_le_mul_left _ (s.l1_le h)

lemma degK_tblkE_le (k : ℕ) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (s : TBlk) :
    degK k (tblkE an ad bn bd s) ≤ degK k (gT an ad bn bd s.g) + 2 * mxs k s.z := by
  rw [tblkE, degK]
  have := degK_sqfF_le k s.B s.z
  omega

/-! ## Sums of expressions -/

lemma sumE_cons (x : Ex) (l : List Ex) : sumE (x :: l) = add x (sumE l) := rfl

lemma kev_sumE_map {α : Type*} (w D : ℕ) (f : α → Ex) : ∀ l : List α,
    (sumE (l.map f)).kev w D = (l.map fun x => (f x).kev w D).sum
  | [] => by simp [sumE, Ex.kev]
  | x :: l => by
    rw [List.map_cons, sumE_cons, Ex.kev, kev_sumE_map w D f l]
    simp

lemma l1_sumE_map {α : Type*} (f : α → Ex) (b : α → ℕ) : ∀ l : List α,
    (∀ x ∈ l, (f x).l1 ≤ b x) → (sumE (l.map f)).l1 ≤ (l.map b).sum
  | [], _ => by simp [sumE, Ex.l1]
  | x :: l, h => by
    rw [List.map_cons, sumE_cons, Ex.l1]
    have h1 := h x (by simp)
    have h2 := l1_sumE_map f b l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma degK_sumE_map {α : Type*} (k : ℕ) (f : α → Ex) (b : α → ℕ) : ∀ l : List α,
    (∀ x ∈ l, degK k (f x) ≤ b x) → degK k (sumE (l.map f)) ≤ (l.map b).foldr max 0
  | [], _ => by simp [sumE, degK]
  | x :: l, h => by
    rw [List.map_cons, sumE_cons, degK]
    have h1 := h x (by simp)
    have h2 := degK_sumE_map k f b l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.foldr_cons]
    omega

lemma kev_sub (w D : ℕ) (a b : Ex) : (sub a b).kev w D = a.kev w D - b.kev w D := by
  simp [Ex.sub, Ex.neg, Ex.kev, sub_eq_add_neg]

lemma l1_sub (a b : Ex) : (sub a b).l1 = a.l1 + b.l1 := by
  simp [Ex.sub, Ex.neg, Ex.l1]

lemma degK_sub (k : ℕ) (a b : Ex) : degK k (sub a b) = max (degK k a) (degK k b) := by
  simp [Ex.sub, Ex.neg, degK]

/-! ## The hybrid check -/

/-- The identity tree `Fx - ∑ g · Q` (never evaluated by the kernel: only its proof-level
properties are used). -/
def idT (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk) : Ex :=
  sub Fx (sumE (S.map (tblkE an ad bn bd)))

/-- The analytic bound on the `ℓ¹`-norm of the identity. -/
def idL (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk) : ℕ :=
  Fx.l1 + (S.map fun s => (gT an ad bn bd s.g).l1 * s.l1B).sum

/-- The analytic bound on the degree of the identity in the variable `k`. -/
def idDeg (k : ℕ) (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk) : ℕ :=
  max (degK k Fx) ((S.map fun s => degK k (gT an ad bn bd s.g) + 2 * mxs k s.z).foldr max 0)

/-- The Kronecker digit width. -/
def hybW (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk) : ℕ :=
  Nat.log2 (idL Fx an ad bn bd S) + 1

/-- The Kronecker degree bound. -/
def hybD (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk) : ℕ :=
  max (idDeg 0 Fx an ad bn bd S) (max (idDeg 1 Fx an ad bn bd S) (idDeg 2 Fx an ad bn bd S)) + 1

/-- The Kronecker value of the identity, the quadratic forms of the `S`-blocks being evaluated
by `fq`. -/
def hybVal (fq : ℕ → ℕ → TBlk → ℤ) (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ)
    (S : List TBlk) : ℤ :=
  Fx.kev (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S)
    - (S.map fun s => (gT an ad bn bd s.g).kev (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S)
        * fq (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S) s).sum

/-- The hybrid Kronecker check. -/
def hybChk (fq : ℕ → ℕ → TBlk → ℤ) (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ)
    (S : List TBlk) : Bool :=
  S.all TBlk.wf && decide (hybVal fq Fx an ad bn bd S = 0)

theorem hybChk_sound (fq : ℕ → ℕ → TBlk → ℤ)
    (hfq : ∀ w D s, s.wf = true → fq w D s = (sqfF s.B s.z).kev w D)
    (Fx : Ex) (an : ℤ) (ad : ℕ) (bn : ℤ) (bd : ℕ) (S : List TBlk)
    (h : hybChk fq Fx an ad bn bd S = true) (u v t : ℝ) :
    (idT Fx an ad bn bd S).ev u v t = 0 := by
  simp only [hybChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hwf, hval⟩ := h
  have hwf' : ∀ s ∈ S, s.wf = true := fun s hs => List.all_eq_true.mp hwf s hs
  -- degree bounds
  have hdeg : ∀ k, degK k (idT Fx an ad bn bd S) ≤ idDeg k Fx an ad bn bd S := by
    intro k
    have h1 : degK k (sumE (S.map (tblkE an ad bn bd)))
        ≤ (S.map fun s => degK k (gT an ad bn bd s.g) + 2 * mxs k s.z).foldr max 0 :=
      degK_sumE_map k _ _ S fun s _ => degK_tblkE_le k an ad bn bd s
    rw [idT, degK_sub, idDeg]
    exact max_le_max le_rfl h1
  -- `ℓ¹` bound
  have hl1 : (idT Fx an ad bn bd S).l1 ≤ idL Fx an ad bn bd S := by
    have h1 : (sumE (S.map (tblkE an ad bn bd))).l1
        ≤ (S.map fun s => (gT an ad bn bd s.g).l1 * s.l1B).sum :=
      l1_sumE_map _ _ S fun s hs => l1_tblkE_le an ad bn bd s (hwf' s hs)
    rw [idT, l1_sub, idL]
    omega
  -- the Kronecker value
  have hk : (idT Fx an ad bn bd S).kev (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S) = 0 := by
    have hmap : (S.map fun s => (tblkE an ad bn bd s).kev (hybW Fx an ad bn bd S)
          (hybD Fx an ad bn bd S))
        = S.map fun s => (gT an ad bn bd s.g).kev (hybW Fx an ad bn bd S)
            (hybD Fx an ad bn bd S) * fq (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S) s := by
      refine List.map_congr_left fun s hs => ?_
      rw [tblkE, Ex.kev, hfq _ _ s (hwf' s hs)]
    rw [idT, kev_sub, kev_sumE_map, hmap]
    exact hval
  refine Ex.ev_eq_zero_of_kev _ (hybW Fx an ad bn bd S) (hybD Fx an ad bn bd S) ?_ ?_ ?_ ?_ hk u v t
  · rw [← degK_zero]
    have := hdeg 0
    simp only [hybD]
    omega
  · rw [← degK_one]
    have := hdeg 1
    simp only [hybD]
    omega
  · rw [← degK_two]
    have := hdeg 2
    simp only [hybD]
    omega
  · exact lt_of_le_of_lt hl1 Nat.lt_log2_self

end Cert
end ThomsonN5

namespace ThomsonN5

open Kron Kron.Ex
namespace Cert

/-! # Flat (Nat-only inner loops) evaluation of the quadratic form of a packed block -/

/-- The offset of `B`-bit offset-binary fields. -/
def offB (B : ℕ) : ℤ := ((1 <<< (B - 1) : ℕ) : ℤ)

/-- `∑_a f_a * ps_a`, where `f_a` are the successive `B`-bit fields of `x`. -/
def dotN (B : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => (x % (1 <<< B)) * p + dotN B ps (x >>> B)

/-- One `dotN` for each of `rows` rows of `cols` fields of `B` bits. -/
def rowsN (B cols : ℕ) (ps : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | rows + 1, x => dotN B ps (x % (1 <<< (B * cols))) :: rowsN B cols ps rows (x >>> (B * cols))

lemma rowsN_length (B cols : ℕ) (ps : List ℕ) : ∀ rows x, (rowsN B cols ps rows x).length = rows
  | 0, _ => rfl
  | rows + 1, x => by simp [rowsN, rowsN_length B cols ps rows]

lemma dotN_spec (B : ℕ) : ∀ (ps : List ℕ) (x : ℕ),
    (dotN B ps x : ℤ) - offB B * (ps.sum : ℕ)
      = ∑ a ∈ Finset.range ps.length, (unpackI B ps.length x).getD a 0 * (ps.getD a 0 : ℤ) := by
  intro ps
  induction ps with
  | nil => intro x; simp [dotN]
  | cons p ps ih =>
    intro x
    have h := ih (x >>> B)
    rw [List.length_cons, Finset.sum_range_succ', unpackI]
    simp only [dotN, List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    generalize ps.sum = S at h ⊢
    simp only [offB] at h ⊢
    push_cast at h ⊢
    linarith

lemma rowsN_spec (B cols : ℕ) (ps : List ℕ) (hps : ps.length = cols) :
    ∀ (rows x q : ℕ), q < rows →
      (((rowsN B cols ps rows x).getD q 0 : ℕ) : ℤ) - offB B * (ps.sum : ℕ)
        = ∑ a ∈ Finset.range cols,
            ((unpackM B cols rows x).getD q []).getD a 0 * (ps.getD a 0 : ℤ) := by
  intro rows
  induction rows with
  | zero => intro x q hq; omega
  | succ rows ih =>
    intro x q hq
    cases q with
    | zero =>
      have := dotN_spec B ps (x % (1 <<< (B * cols)))
      rw [hps] at this
      simpa [rowsN, unpackM] using this
    | succ q =>
      simp only [rowsN, unpackM, List.getD_cons_succ]
      exact ih _ q (by omega)

/-- The `q`-th term: `(dfield_q - offd) * (L_q - offl * Pt)²`. -/
def comb1 (Bd Bl : ℕ) (Pt : ℤ) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | L :: Ls, xd =>
    (((xd % (1 <<< Bd) : ℕ) : ℤ) - offB Bd)
        * (((L : ℤ) - offB Bl * Pt) * ((L : ℤ) - offB Bl * Pt))
      + comb1 Bd Bl Pt Ls (xd >>> Bd)

lemma comb1_spec (Bd Bl : ℕ) (Pt : ℤ) : ∀ (Ls : List ℕ) (xd : ℕ),
    comb1 Bd Bl Pt Ls xd
      = ∑ q ∈ Finset.range Ls.length, (unpackI Bd Ls.length xd).getD q 0
          * ((((Ls.getD q 0 : ℕ) : ℤ) - offB Bl * Pt) * (((Ls.getD q 0 : ℕ) : ℤ) - offB Bl * Pt)) := by
  intro Ls
  induction Ls with
  | nil => intro xd; simp [comb1]
  | cons L Ls ih =>
    intro xd
    rw [List.length_cons, Finset.sum_range_succ', comb1, ih, unpackI]
    simp only [List.getD_cons_succ, List.getD_cons_zero, offB]
    ring

/-- `∑_a P_a * (D_a - offD * Pt)`. -/
def comb2 (BD : ℕ) (Pt : ℤ) : List ℕ → List ℕ → ℤ
  | p :: ps, Dv :: Ds => (p : ℤ) * ((Dv : ℤ) - offB BD * Pt) + comb2 BD Pt ps Ds
  | _, _ => 0

lemma comb2_spec (BD : ℕ) (Pt : ℤ) : ∀ (ps Ds : List ℕ), ps.length = Ds.length →
    comb2 BD Pt ps Ds
      = ∑ a ∈ Finset.range ps.length, (ps.getD a 0 : ℤ) * (((Ds.getD a 0 : ℕ) : ℤ) - offB BD * Pt) := by
  intro ps
  induction ps with
  | nil => intro Ds h; simp [comb2]
  | cons p ps ih =>
    intro Ds h
    cases Ds with
    | nil => simp at h
    | cons Dv Ds =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.length_cons, Finset.sum_range_succ', comb2, ih Ds h]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- The Kronecker weights `2^(w (x + D y + D² z))` of the monomials. -/
def weights (w D : ℕ) (z : List (ℕ × ℕ × ℕ)) : List ℕ :=
  z.map fun τ => 2 ^ (w * (τ.1 + D * τ.2.1 + D * D * τ.2.2))

/-- The Kronecker value of the quadratic form of a packed block, by flat Nat folds. -/
def fqFlat (w D : ℕ) (s : TBlk) : ℤ :=
  comb1 s.Bd s.Bl ((weights w D s.z).sum : ℕ) (rowsN s.Bl s.r (weights w D s.z) s.r s.xl) s.xd
    + comb2 s.BD ((weights w D s.z).sum : ℕ) (weights w D s.z)
      (rowsN s.BD s.r (weights w D s.z) s.r s.xD)

lemma weights_length (w D : ℕ) (z : List (ℕ × ℕ × ℕ)) : (weights w D z).length = z.length := by
  simp [weights]

lemma getD_weights (w D : ℕ) (zs : List (ℕ × ℕ × ℕ)) (a : ℕ) (ha : a < zs.length) :
    (((weights w D zs).getD a 0 : ℕ) : ℤ) = kw w D zs a := by
  simp only [weights, kw, zt]
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ (by simpa using ha)]
  simp

/-- The flat evaluator computes the Kronecker value of the quadratic form of a packed block. -/
lemma fqFlat_spec (w D : ℕ) (s : TBlk) (h : s.wf = true) :
    fqFlat w D s = (sqfF s.B s.z).kev w D := by
  simp only [TBlk.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  have hz : s.z.length = s.r := h.2
  rw [kev_sqfF, sqfVal]
  have hpl : (weights w D s.z).length = s.r := by rw [weights_length, hz]
  have hLl := rowsN_length s.Bl s.r (weights w D s.z) s.r s.xl
  have hDl := rowsN_length s.BD s.r (weights w D s.z) s.r s.xD
  have hP : ∀ a < s.r, (((weights w D s.z).getD a 0 : ℕ) : ℤ) = kw w D s.z a :=
    fun a ha => getD_weights w D s.z a (by omega)
  unfold fqFlat
  rw [comb1_spec, comb2_spec _ _ _ _ (by rw [hpl, hDl]), hLl, hpl, hz]
  congr 1
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hrow := rowsN_spec s.Bl s.r (weights w D s.z) hpl s.r s.xl q (Finset.mem_range.mp hq)
    have hsum : (∑ a ∈ Finset.range s.r, s.B.lq q a * kw w D s.z a)
        = (((rowsN s.Bl s.r (weights w D s.z) s.r s.xl).getD q 0 : ℕ) : ℤ)
          - offB s.Bl * (((weights w D s.z).sum : ℕ) : ℤ) := by
      rw [hrow]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hP a (Finset.mem_range.mp ha)]
      rfl
    rw [hsum]
    simp only [TBlk.B, mkBlk, Blk.dq]
    ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    have hrow := rowsN_spec s.BD s.r (weights w D s.z) hpl s.r s.xD a ha'
    have hsum : (∑ c ∈ Finset.range s.r, s.B.del a c * kw w D s.z c)
        = (((rowsN s.BD s.r (weights w D s.z) s.r s.xD).getD a 0 : ℕ) : ℤ)
          - offB s.BD * (((weights w D s.z).sum : ℕ) : ℤ) := by
      rw [hrow]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hP c (Finset.mem_range.mp hc)]
      rfl
    rw [hP a ha', ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

/-- Reference evaluator of the Kronecker value of the quadratic form of a packed block: the
expression tree (slow). -/
def fqTree (w D : ℕ) (s : TBlk) : ℤ := (sqfF s.B s.z).kev w D

/-- The evaluator used by the certificates: the flat `Nat`-only version. -/
def fqCur (w D : ℕ) (s : TBlk) : ℤ := fqFlat w D s

lemma fqCur_spec : ∀ w D s, s.wf = true → fqCur w D s = (sqfF s.B s.z).kev w D :=
  fun w D s h => fqFlat_spec w D s h

end Cert
end ThomsonN5

namespace ThomsonN5

open Kron Kron.Ex
namespace Cert

open ThreePoint
open scoped RealInnerProductSpace

/-! ## One-variable polynomials, marginals, kernel sums -/

/-- `∑_j h_j x^j` in the first variable. -/
def h1E (h : List ℤ) : Ex :=
  sumRange h.length fun j => smulNZ (h.getD j 0) (mon j 0 0)

lemma ev_h1E (h : List ℤ) (x y z : ℝ) :
    (h1E h).ev x y z = ∑ j ∈ Finset.range h.length, (h.getD j 0 : ℝ) * x ^ j := by
  simp only [h1E, ev_sumRange, ev_smulNZ, ev_mon, pow_zero, mul_one]

/-- `∑_j h_j x^j` at the variable with code `i`. -/
def hvE (h : List ℤ) (i : ℕ) : Ex := sbst i 3 3 (h1E h)

lemma ev_hvE (h : List ℤ) (i : ℕ) (u v t : ℝ) :
    (hvE h i).ev u v t
      = ∑ j ∈ Finset.range h.length, (h.getD j 0 : ℝ) * varVal u v t i ^ j := by
  rw [hvE, ev_sbst, ev_h1E]

/-- The marginal `S(1,x,x) + S(x,1,x) + S(x,x,1)` at the variable with code `i`. -/
def gmE (S : Ex) (i : ℕ) : Ex := add (add (sbst 3 i i S) (sbst i 3 i S)) (sbst i i 3 S)

lemma ev_gmE (S : Ex) (i : ℕ) (u v t : ℝ) :
    (gmE S i).ev u v t
      = S.ev 1 (varVal u v t i) (varVal u v t i) + S.ev (varVal u v t i) 1 (varVal u v t i)
        + S.ev (varVal u v t i) (varVal u v t i) 1 := by
  simp only [gmE, ev_add, ev_sbst]
  rfl

lemma vv0 (u v t : ℝ) : varVal u v t 0 = u := rfl
lemma vv1 (u v t : ℝ) : varVal u v t 1 = v := rfl
lemma vv2 (u v t : ℝ) : varVal u v t 2 = t := rfl
lemma vv3 (u v t : ℝ) : varVal u v t 3 = 1 := rfl

/-- `Λ · ∑_{k<K} Fp_k`, for the blocks `bl` (of sizes `m k`). -/
def SE (K : ℕ) (m : ℕ → ℕ) (bl : ℕ → Blk) : Ex := sumRange K fun k => fkE (m k) (bl k) k

lemma Sk_fmat (K : ℕ) (m : ℕ → ℕ) (Lam : ℕ) (bl : ℕ → Blk) (a b c : ℝ) :
    Sk K m (fun k => fmat (m k) Lam (bl k)) a b c = (SE K m bl).ev a b c / Lam := by
  unfold Sk SE
  rw [ev_sumRange, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => matDot_fmat_Y3 (m k) Lam (bl k) k a b c

/-- The real polynomial `x ↦ (∑_j h_j x^j) / Λ`. -/
noncomputable def polyR (Lam : ℕ) (h : List ℤ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range h.length, (h.getD j 0 : ℝ) * x ^ j) / Lam

/-! ## The three type slacks, scaled to integer polynomials -/

/-- `3 Λ · lamA` as an expression. -/
def lamAE (HA ψBa : List ℤ) (cal : ℤ) (SP SR : Ex) : Ex :=
  sub (add (add (sub (hvE HA 0) (smul 2 (gmE SP 0))) (smul 3 (hvE ψBa 1))) (smul 3 (hvE ψBa 2)))
    (add (c (3 * cal))
      (smul 6 (add (add (sbst 0 1 2 SP) (sbst 0 2 1 SP)) (sbst 1 2 0 SR))))

/-- `2 Λ · lamB` as an expression. -/
def lamBE (HB ψBa ψCb : List ℤ) (cbe : ℤ) (SP SR : Ex) : Ex :=
  sub (add (add
      (sub (sub (sub (hvE HB 0) (gmE SP 0)) (gmE SR 0)) (hvE ψBa 0))
      (sub (sub (sub (hvE HB 1) (gmE SP 1)) (gmE SR 1)) (hvE ψBa 1)))
      (smul 2 (hvE ψCb 2)))
    (add (c (2 * cbe))
      (smul 4 (add (add (sbst 0 1 2 SP) (sbst 0 2 1 SR)) (sbst 1 2 0 SR))))

/-- The ring-vertex term `(HC - 2 gm SR - 2 ψCb)(x_i)`. -/
def tgE (HC ψCb : List ℤ) (SR : Ex) (i : ℕ) : Ex :=
  sub (sub (hvE HC i) (smul 2 (gmE SR i))) (smul 2 (hvE ψCb i))

/-- `Λ · lamG` as an expression. -/
def lamGE (HC ψCb : List ℤ) (e cal cbe : ℤ) (SP SR : Ex) : Ex :=
  sub (add (add (tgE HC ψCb SR 0) (tgE HC ψCb SR 1)) (tgE HC ψCb SR 2))
    (add (add (add (add (c e) (smul 2 (sbst 3 3 3 SP))) (smul 3 (sbst 3 3 3 SR)))
        (c (-3 * cal - 6 * cbe)))
      (smul 2 (add (add (sbst 0 1 2 SR) (sbst 0 2 1 SR)) (sbst 1 2 0 SR))))

section RealSide

variable (K : ℕ) (m : ℕ → ℕ) (Lam : ℕ) (blP blR : ℕ → Blk)

lemma ev_lamAE (hL : 0 < Lam) (HA ψBa : List ℤ) (cal : ℤ) (u v t : ℝ) :
    (lamAE HA ψBa cal (SE K m blP) (SE K m blR)).ev u v t
      = 3 * Lam * lamA (Sk K m (fun k => fmat (m k) Lam (blP k)))
          (Sk K m (fun k => fmat (m k) Lam (blR k))) (polyR Lam HA) (polyR Lam ψBa)
          ((cal : ℝ) / Lam) u v t := by
  have hL' : (Lam : ℝ) ≠ 0 := by positivity
  simp only [lamAE, lamA, gm, polyR, Sk_fmat, ev_sub, ev_add, ev_smul, ev_c, ev_gmE, ev_sbst,
    ev_hvE, vv0, vv1, vv2]
  push_cast
  field_simp
  ring

lemma ev_lamBE (hL : 0 < Lam) (HB ψBa ψCb : List ℤ) (cbe : ℤ) (u v t : ℝ) :
    (lamBE HB ψBa ψCb cbe (SE K m blP) (SE K m blR)).ev u v t
      = 2 * Lam * lamB (Sk K m (fun k => fmat (m k) Lam (blP k)))
          (Sk K m (fun k => fmat (m k) Lam (blR k))) (polyR Lam HB) (polyR Lam ψBa)
          (polyR Lam ψCb) ((cbe : ℝ) / Lam) u v t := by
  have hL' : (Lam : ℝ) ≠ 0 := by positivity
  simp only [lamBE, lamB, gm, polyR, Sk_fmat, ev_sub, ev_add, ev_smul, ev_c, ev_gmE, ev_sbst,
    ev_hvE, vv0, vv1, vv2]
  push_cast
  field_simp
  ring

lemma ev_lamGE (hL : 0 < Lam) (HC ψCb : List ℤ) (e cal cbe : ℤ) (u v t : ℝ) :
    (lamGE HC ψCb e cal cbe (SE K m blP) (SE K m blR)).ev u v t
      = 1 * Lam * lamG (Sk K m (fun k => fmat (m k) Lam (blR k))) (polyR Lam HC)
          (polyR Lam ψCb)
          ((e : ℝ) / Lam + 2 * Sk K m (fun k => fmat (m k) Lam (blP k)) 1 1 1
            + 3 * Sk K m (fun k => fmat (m k) Lam (blR k)) 1 1 1 - 3 * ((cal : ℝ) / Lam)
            - 6 * ((cbe : ℝ) / Lam)) u v t := by
  have hL' : (Lam : ℝ) ≠ 0 := by positivity
  simp only [lamGE, tgE, lamG, gm, polyR, Sk_fmat, ev_sub, ev_add, ev_smul, ev_c, ev_gmE,
    ev_sbst, ev_hvE, vv0, vv1, vv2, vv3]
  push_cast
  field_simp
  ring

end RealSide

/-! ## The certificate -/

/-- A typed three-point certificate for `n = 5` (poles `0, 1`, ring points `2..4`), all over the
common denominator `Λ = Lam`: the cut is `a = an / ad ≤ ` every pair value, and the pole-pole value
lies in `[a, b]`, `b = bn / bd`.  `HA, HB, HC, ψBa, ψCb` are the integer coefficient lists of the
polynomials (times `Λ`); `e, cal, cbe` are integers (times `Λ`); `FP, FR` are the `F`-blocks of
sizes `dd + 1 - k`, `k = 0, …, dd`; `SA, SB, SG` are the typed SOS blocks, with the positive
integer scalings `mA, mB, mG` of the three identities. -/
structure TCert where
  dd : ℕ
  Lam : ℕ
  an : ℤ
  ad : ℕ
  bn : ℤ
  bd : ℕ
  e : ℤ
  cal : ℤ
  cbe : ℤ
  HA : List ℤ
  HB : List ℤ
  HC : List ℤ
  ψBa : List ℤ
  ψCb : List ℤ
  FP : List Blk
  FR : List Blk
  mA : ℕ
  mB : ℕ
  mG : ℕ
  SA : List TBlk
  SB : List TBlk
  SG : List TBlk

namespace TCert

variable (cf : TCert)

/-- The number of `F`-blocks. -/
def K : ℕ := cf.dd + 1

/-- The size of the `k`-th `F`-block. -/
def m (k : ℕ) : ℕ := cf.dd + 1 - k

/-- The `k`-th `F`-block of the pole colour. -/
def blkP (k : ℕ) : Blk := cf.FP.getD k Blk.empty

/-- The `k`-th `F`-block of the ring colour. -/
def blkR (k : ℕ) : Blk := cf.FR.getD k Blk.empty

/-- `Λ ·` (pole kernel) as an expression. -/
def SPE : Ex := SE cf.K cf.m cf.blkP

/-- `Λ ·` (ring kernel) as an expression. -/
def SRE : Ex := SE cf.K cf.m cf.blkR

/-- The left-hand side of the identity for the pole-pole-ring slack. -/
def FA : Ex := smul cf.mA (lamAE cf.HA cf.ψBa cf.cal cf.SPE cf.SRE)

/-- The left-hand side of the identity for the pole-ring-ring slack. -/
def FB : Ex := smul cf.mB (lamBE cf.HB cf.ψBa cf.ψCb cf.cbe cf.SPE cf.SRE)

/-- The left-hand side of the identity for the ring-ring-ring slack. -/
def FG : Ex := smul cf.mG (lamGE cf.HC cf.ψCb cf.e cf.cal cf.cbe cf.SPE cf.SRE)

/-- The identity for the pole-pole-ring slack. -/
def idA : Ex := idT cf.FA cf.an cf.ad cf.bn cf.bd cf.SA

/-- The identity for the pole-ring-ring slack (no band: `bn = bd = 1`). -/
def idB : Ex := idT cf.FB cf.an cf.ad 1 1 cf.SB

/-- The identity for the ring-ring-ring slack (no band: `bn = bd = 1`). -/
def idG : Ex := idT cf.FG cf.an cf.ad 1 1 cf.SG

/-- The Kronecker check of the identity `idA`. -/
def chkA : Bool := hybChk fqCur cf.FA cf.an cf.ad cf.bn cf.bd cf.SA

/-- The Kronecker check of the identity `idB`. -/
def chkB : Bool := hybChk fqCur cf.FB cf.an cf.ad 1 1 cf.SB

/-- The Kronecker check of the identity `idG`. -/
def chkG : Bool := hybChk fqCur cf.FG cf.an cf.ad 1 1 cf.SG

lemma idA_ev (h : cf.chkA = true) (u v t : ℝ) : cf.idA.ev u v t = 0 :=
  hybChk_sound fqCur fqCur_spec _ _ _ _ _ _ h u v t

lemma idB_ev (h : cf.chkB = true) (u v t : ℝ) : cf.idB.ev u v t = 0 :=
  hybChk_sound fqCur fqCur_spec _ _ _ _ _ _ h u v t

lemma idG_ev (h : cf.chkG = true) (u v t : ℝ) : cf.idG.ev u v t = 0 :=
  hybChk_sound fqCur fqCur_spec _ _ _ _ _ _ h u v t

/-- The cheap checks: positivity of the denominators and scalings, and the positive semidefinite
certificates of all blocks. -/
def checkMeta : Bool :=
  decide (0 < cf.Lam) && (decide (0 < cf.ad) && (decide (0 < cf.bd) &&
  (decide (0 < cf.mA) && (decide (0 < cf.mB) && (decide (0 < cf.mG) &&
  ((List.range cf.K).all (fun k => (cf.blkP k).ok (cf.m k)) &&
  ((List.range cf.K).all (fun k => (cf.blkR k).ok (cf.m k)) &&
  (cf.SA.all (fun s => okF s.z.length s.B) &&
  (cf.SB.all (fun s => okF s.z.length s.B) &&
  cf.SG.all (fun s => okF s.z.length s.B))))))))))

lemma checkMeta_parts (h : cf.checkMeta = true) :
    0 < cf.Lam ∧ 0 < cf.ad ∧ 0 < cf.bd ∧ 0 < cf.mA ∧ 0 < cf.mB ∧ 0 < cf.mG ∧
    (∀ k < cf.K, (cf.blkP k).ok (cf.m k) = true) ∧
    (∀ k < cf.K, (cf.blkR k).ok (cf.m k) = true) ∧
    (cf.SA.all (fun s => okF s.z.length s.B) = true) ∧
    (cf.SB.all (fun s => okF s.z.length s.B) = true) ∧
    (cf.SG.all (fun s => okF s.z.length s.B) = true) := by
  simp only [checkMeta, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun k hk => ?_, fun k hk => ?_, h9, h10, h11⟩
  · exact (List.all_eq_true.mp h7) k (List.mem_range.mpr hk)
  · exact (List.all_eq_true.mp h8) k (List.mem_range.mpr hk)

/-! ### The real data of a certificate -/

/-- The pole-colour `F`-matrices. -/
noncomputable def FPm (k : ℕ) : Matrix (Fin (cf.m k)) (Fin (cf.m k)) ℝ :=
  fmat (cf.m k) cf.Lam (cf.blkP k)

/-- The ring-colour `F`-matrices. -/
noncomputable def FRm (k : ℕ) : Matrix (Fin (cf.m k)) (Fin (cf.m k)) ℝ :=
  fmat (cf.m k) cf.Lam (cf.blkR k)

/-- The polynomial `H_A`. -/
noncomputable def HAf : ℝ → ℝ := polyR cf.Lam cf.HA

/-- The polynomial `H_B`. -/
noncomputable def HBf : ℝ → ℝ := polyR cf.Lam cf.HB

/-- The polynomial `H_C`. -/
noncomputable def HCf : ℝ → ℝ := polyR cf.Lam cf.HC

/-- The polynomial `ψ_Ba`. -/
noncomputable def ψBaf : ℝ → ℝ := polyR cf.Lam cf.ψBa

/-- The polynomial `ψ_Cb`. -/
noncomputable def ψCbf : ℝ → ℝ := polyR cf.Lam cf.ψCb

/-- The constant `e`. -/
noncomputable def ef : ℝ := (cf.e : ℝ) / cf.Lam

/-- The constant `cal`. -/
noncomputable def calf : ℝ := (cf.cal : ℝ) / cf.Lam

/-- The constant `cbe`. -/
noncomputable def cbef : ℝ := (cf.cbe : ℝ) / cf.Lam

/-- The lower cut `alo = amin = an / ad`. -/
noncomputable def alo : ℝ := (cf.an : ℝ) / cf.ad

/-- The upper cut `ahi = bn / bd` on the pole-pole value. -/
noncomputable def ahi : ℝ := (cf.bn : ℝ) / cf.bd

lemma hFP (hm : cf.checkMeta = true) : ∀ k, k < cf.K → (cf.FPm k).PosSemidef :=
  fun k hk => fmat_psd cf.Lam ((cf.checkMeta_parts hm).2.2.2.2.2.2.1 k hk)

lemma hFR (hm : cf.checkMeta = true) : ∀ k, k < cf.K → (cf.FRm k).PosSemidef :=
  fun k hk => fmat_psd cf.Lam ((cf.checkMeta_parts hm).2.2.2.2.2.2.2.1 k hk)

lemma gramCut_of_le' (an : ℤ) (ad : ℕ) (hA : 0 < ad) {u v t : ℝ} (hg : GramOK u v t)
    (hu : (an : ℝ) / ad ≤ u) (hv : (an : ℝ) / ad ≤ v) (ht : (an : ℝ) / ad ≤ t) :
    GramCut an ad u v t := by
  have hp : (0 : ℝ) < ad := by exact_mod_cast hA
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hp] at hu; linarith
  · rw [div_le_iff₀ hp] at hv; linarith
  · rw [div_le_iff₀ hp] at ht; linarith

lemma nonneg_of_scaled {L A S : ℝ} (hL : 0 < L) (hS : 0 ≤ S) (h : L * A - S = 0) : 0 ≤ A := by
  by_contra hneg
  have := mul_neg_of_pos_of_neg hL (not_le.1 hneg)
  linarith

lemma le_one_of_gramOK {u v t : ℝ} (hg : GramOK u v t) : u ≤ 1 :=
  (abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hg.1)).2

lemma alpha_nonneg (hm : cf.checkMeta = true) (hA : cf.chkA = true) {u v t : ℝ}
    (hg : GramOK u v t) (hu : cf.alo ≤ u) (hu' : u ≤ cf.ahi) (hv : cf.alo ≤ v)
    (ht : cf.alo ≤ t) :
    0 ≤ lamA (Sk cf.K cf.m cf.FPm) (Sk cf.K cf.m cf.FRm) cf.HAf cf.ψBaf cf.calf u v t := by
  obtain ⟨hL, hAd, hBd, hmA, -, -, -, -, hSA, -, -⟩ := cf.checkMeta_parts hm
  have hgc := gramCut_of_le' cf.an cf.ad hAd hg hu hv ht
  have hbd : (0 : ℝ) < cf.bd := by exact_mod_cast hBd
  have hb : (cf.bd : ℝ) * u ≤ cf.bn := by
    have := (le_div_iff₀ hbd).1 hu'
    linarith
  have h0 := cf.idA_ev hA u v t
  simp only [idA, idT, FA, ev_sub, ev_smul, ev_sumE, SPE, SRE,
    ev_lamAE cf.K cf.m cf.Lam cf.blkP cf.blkR hL] at h0
  push_cast at h0
  have hS := tsum_nonneg cf.an cf.ad cf.bn cf.bd cf.SA hSA hgc hb
  have hLr : (0 : ℝ) < cf.Lam := by exact_mod_cast hL
  have hmr : (0 : ℝ) < cf.mA := by exact_mod_cast hmA
  change 0 ≤ lamA (Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkP k)))
    (Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k))) (polyR cf.Lam cf.HA)
    (polyR cf.Lam cf.ψBa) ((cf.cal : ℝ) / cf.Lam) u v t
  refine nonneg_of_scaled (L := cf.mA * 3 * cf.Lam) (mul_pos (mul_pos hmr (by norm_num)) hLr)
    hS ?_
  linear_combination h0

lemma beta_nonneg (hm : cf.checkMeta = true) (hB : cf.chkB = true) {u v t : ℝ}
    (hg : GramOK u v t) (hu : cf.alo ≤ u) (hv : cf.alo ≤ v) (ht : cf.alo ≤ t) :
    0 ≤ lamB (Sk cf.K cf.m cf.FPm) (Sk cf.K cf.m cf.FRm) cf.HBf cf.ψBaf cf.ψCbf cf.cbef
      u v t := by
  obtain ⟨hL, hAd, -, -, hmB, -, -, -, -, hSB, -⟩ := cf.checkMeta_parts hm
  have hgc := gramCut_of_le' cf.an cf.ad hAd hg hu hv ht
  have hb : ((1 : ℕ) : ℝ) * u ≤ ((1 : ℤ) : ℝ) := by
    have := le_one_of_gramOK hg
    simpa using this
  have h0 := cf.idB_ev hB u v t
  simp only [idB, idT, FB, ev_sub, ev_smul, ev_sumE, SPE, SRE,
    ev_lamBE cf.K cf.m cf.Lam cf.blkP cf.blkR hL] at h0
  push_cast at h0
  have hS := tsum_nonneg cf.an cf.ad 1 1 cf.SB hSB hgc hb
  have hLr : (0 : ℝ) < cf.Lam := by exact_mod_cast hL
  have hmr : (0 : ℝ) < cf.mB := by exact_mod_cast hmB
  change 0 ≤ lamB (Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkP k)))
    (Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k))) (polyR cf.Lam cf.HB)
    (polyR cf.Lam cf.ψBa) (polyR cf.Lam cf.ψCb) ((cf.cbe : ℝ) / cf.Lam) u v t
  refine nonneg_of_scaled (L := cf.mB * 2 * cf.Lam) (mul_pos (mul_pos hmr (by norm_num)) hLr)
    hS ?_
  linear_combination h0

lemma gamma_nonneg (hm : cf.checkMeta = true) (hG : cf.chkG = true) {u v t : ℝ}
    (hg : GramOK u v t) (hu : cf.alo ≤ u) (hv : cf.alo ≤ v) (ht : cf.alo ≤ t) :
    0 ≤ lamG (Sk cf.K cf.m cf.FRm) cf.HCf cf.ψCbf
      (cf.ef + 2 * Sk cf.K cf.m cf.FPm 1 1 1 + 3 * Sk cf.K cf.m cf.FRm 1 1 1 - 3 * cf.calf
        - 6 * cf.cbef) u v t := by
  obtain ⟨hL, hAd, -, -, -, hmG, -, -, -, -, hSG⟩ := cf.checkMeta_parts hm
  have hgc := gramCut_of_le' cf.an cf.ad hAd hg hu hv ht
  have hb : ((1 : ℕ) : ℝ) * u ≤ ((1 : ℤ) : ℝ) := by
    have := le_one_of_gramOK hg
    simpa using this
  have h0 := cf.idG_ev hG u v t
  simp only [idG, idT, FG, ev_sub, ev_smul, ev_sumE, SPE, SRE,
    ev_lamGE cf.K cf.m cf.Lam cf.blkP cf.blkR hL] at h0
  push_cast at h0
  have hS := tsum_nonneg cf.an cf.ad 1 1 cf.SG hSG hgc hb
  have hLr : (0 : ℝ) < cf.Lam := by exact_mod_cast hL
  have hmr : (0 : ℝ) < cf.mG := by exact_mod_cast hmG
  change 0 ≤ lamG (Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k)))
    (polyR cf.Lam cf.HC) (polyR cf.Lam cf.ψCb)
    ((cf.e : ℝ) / cf.Lam + 2 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkP k)) 1 1 1
      + 3 * Sk cf.K cf.m (fun k => fmat (cf.m k) cf.Lam (cf.blkR k)) 1 1 1
      - 3 * ((cf.cal : ℝ) / cf.Lam) - 6 * ((cf.cbe : ℝ) / cf.Lam)) u v t
  refine nonneg_of_scaled (L := cf.mG * 1 * cf.Lam) (mul_pos (mul_pos hmr (by norm_num)) hLr)
    hS ?_
  linear_combination h0

/-- **Soundness of a typed certificate with lower cut.** -/
theorem sound_lo (hm : cf.checkMeta = true) (hA : cf.chkA = true) (hB : cf.chkB = true)
    (hG : cf.chkG = true) (x : Fin 5 → R3) (hx : ∀ i, ‖x i‖ = 1)
    (hmin : ∀ i j, i ≠ j → cf.alo ≤ ⟪x i, x j⟫)
    (hcut : cf.alo ≤ ⟪x 0, x 1⟫ ∧ ⟪x 0, x 1⟫ ≤ cf.ahi) :
    cf.ef ≤ ∑ i, ∑ j ∈ Finset.Ioi i, H5 cf.HAf cf.HBf cf.HCf i j ⟪x i, x j⟫ :=
  typed5_bound_lo cf.K cf.m cf.FPm cf.FRm (cf.hFP hm) (cf.hFR hm) cf.HAf cf.HBf cf.HCf
    cf.ψBaf cf.ψCbf cf.ef cf.calf cf.cbef cf.alo cf.ahi cf.alo x hx hmin hcut
    (fun _ _ _ hg h1 h2 h3 h4 => cf.alpha_nonneg hm hA hg h1 h2 h3 h4)
    (fun _ _ _ hg h1 h2 h3 => cf.beta_nonneg hm hB hg h1 h2 h3)
    (fun _ _ _ hg h1 h2 h3 => cf.gamma_nonneg hm hG hg h1 h2 h3)

end TCert

end Cert
end ThomsonN5

end Asm_CertT
