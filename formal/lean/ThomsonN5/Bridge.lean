import ThomsonN5.GlueSpecs
import ThomsonN5.EPEnc
import ThomsonN5.CertT
import ThomsonN5.SlabHead

/-! Bridge: a checked typed certificate (`Cert.TCert`) with its one-dimensional minorant facts gives
`Glue.SlabSpec` / `Glue.CapSpec`. Ported from the N = 7 package (blocks `Asm_Bridge`, `Asm_Bridge1D`,
`Asm_Bridge2`, `Asm_Bridge3`, lines 15583-15886). The ring--ring minorant has one contact node
(`-1/2`), so its contact certificate is a one-node one (`Contact1` / `Contact1R`). -/

open Real

namespace ThomsonN5
namespace Glue

open scoped InnerProductSpace
open Base

/-- Strict upper enclosure of `E(P)` (40 digits). -/
lemma tri_lt_of {c : ℝ} (h : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 < c) :
    coulombEnergy triBipyramid < c :=
  lt_of_le_of_lt coulombEnergy_tri_enc40.2 h

/-- The bound of `TCert.sound_lo`, in the shape of the `cls3` sums, for minimal-pair
configurations in the slab `alo ≤ ⟪y 0, y 1⟫ ≤ ahi`. -/
theorem tcert_bound (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true) :
    ∀ y ∈ SphereConfig 5, cf.alo ≤ ⟪y 0, y 1⟫_ℝ → ⟪y 0, y 1⟫_ℝ ≤ cf.ahi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      cf.ef ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 cf.HAf cf.HBf cf.HCf i j ⟪y i, y j⟫_ℝ := by
  intro y hy hlo hhi hmin
  rw [← sum_H5_eq_sum_cls3 cf.HAf cf.HBf cf.HCf (fun i j => ⟪y i, y j⟫_ℝ)]
  exact Cert.TCert.sound_lo cf hm hA hB hG y hy.1 (fun i j hij => hlo.trans (hmin i j hij))
    ⟨hlo, hhi⟩

/-- The bound of `TCert.sound_lo` for a cap certificate (`alo = -1`). -/
theorem tcert_bound_cap (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (halo : cf.alo = -1) :
    ∀ y ∈ SphereConfig 5, ⟪y 0, y 1⟫_ℝ ≤ cf.ahi →
      (∀ i j, i ≠ j → ⟪y 0, y 1⟫_ℝ ≤ ⟪y i, y j⟫_ℝ) →
      cf.ef ≤ ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, cls3 cf.HAf cf.HBf cf.HCf i j ⟪y i, y j⟫_ℝ := by
  intro y hy hhi hmin
  refine tcert_bound cf hm hA hB hG y hy ?_ hhi hmin
  rw [halo]
  exact neg_one_le_inner_of_unit (hy.1 0) (hy.1 1)

/-- **Slab specification from a certificate.** If the four checks of `cf` pass, `ef` exceeds `E(P)`
and the three minorants lie below `phi` on the slab, then `SlabSpec cf.alo cf.ahi` holds. -/
theorem slabSpec_of_tcert (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (hE : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 < cf.ef)
    (hHA : ∀ t, cf.alo ≤ t → t ≤ cf.ahi → cf.HAf t ≤ phi t)
    (hHB : ∀ t, cf.alo ≤ t → t < 1 → cf.HBf t ≤ phi t)
    (hHC : ∀ t, cf.alo ≤ t → t < 1 → cf.HCf t ≤ phi t) :
    SlabSpec cf.alo cf.ahi :=
  ⟨cf.ef, cf.HAf, cf.HBf, cf.HCf, tri_lt_of hE, tcert_bound cf hm hA hB hG, hHA, hHB, hHC⟩

/-- **Cap specification from a certificate** (`alo = -1`, `ahi = a0`). -/
theorem capSpec_of_tcert (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (halo : cf.alo = -1) {δ τ : ℝ} (hτ : τ ≤ 1 / 16250)
    (hE : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 ≤ cf.ef + δ)
    (hHA : ∀ t, -1 ≤ t → t ≤ cf.ahi → cf.HAf t ≤ phi t ∧ (phi t - cf.HAf t ≤ δ → |t + 1| ≤ τ))
    (hHB : ∀ t, -1 ≤ t → t < 1 → cf.HBf t ≤ phi t ∧ (phi t - cf.HBf t ≤ δ → |t| ≤ τ))
    (hHC : ∀ t, -1 ≤ t → t < 1 →
      cf.HCf t ≤ phi t ∧ (phi t - cf.HCf t ≤ δ → |t - (-1 / 2)| ≤ τ)) :
    CapSpec cf.ahi :=
  ⟨cf.ef, δ, τ, cf.HAf, cf.HBf, cf.HCf, hτ, coulombEnergy_tri_le_of hE,
    tcert_bound_cap cf hm hA hB hG halo, hHA, hHB, hHC⟩

/-- `SlabOneD.peval` is the sum `∑ j, Q_j t^j`. -/
lemma peval_eq_sum (Q : List ℤ) (t : ℝ) :
    SlabOneD.peval Q t = ∑ j ∈ Finset.range Q.length, (Q.getD j 0 : ℝ) * t ^ j := by
  induction Q with
  | nil => simp [SlabOneD.peval]
  | cons a as ih =>
    rw [SlabOneD.peval, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- `polyR` is `peval / Lam`. -/
lemma polyR_eq_peval (Lam : ℕ) (Q : List ℤ) (t : ℝ) :
    Cert.polyR Lam Q t = SlabOneD.peval Q t / Lam := by
  rw [Cert.polyR, peval_eq_sum]

/-- **Slab specification from a certificate and its one-dimensional facts.** -/
theorem slabSpec_of_data {lo hi : ℝ} (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (hlo : cf.alo = lo) (hhi : cf.ahi = hi)
    (hE : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 < cf.ef)
    (hHA : ∀ t, lo ≤ t → t ≤ hi →
      SlabOneD.peval cf.HA t / cf.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹)
    (hHB : ∀ t, lo ≤ t → t < 1 →
      SlabOneD.peval cf.HB t / cf.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹)
    (hHC : ∀ t, lo ≤ t → t < 1 →
      SlabOneD.peval cf.HC t / cf.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹) :
    SlabSpec lo hi := by
  subst hlo hhi
  refine slabSpec_of_tcert cf hm hA hB hG hE ?_ ?_ ?_
  · intro t h1 h2
    have := hHA t h1 h2
    rw [Cert.TCert.HAf, polyR_eq_peval]
    exact this
  · intro t h1 h2
    have := hHB t h1 h2
    rw [Cert.TCert.HBf, polyR_eq_peval]
    exact this
  · intro t h1 h2
    have := hHC t h1 h2
    rw [Cert.TCert.HCf, polyR_eq_peval]
    exact this

/-- `SlabOneD.peval` and `CutOneD.peval` are the same Horner evaluation. -/
lemma slab_peval_eq_cut (Q : List ℤ) (t : ℝ) : SlabOneD.peval Q t = CutOneD.peval Q t := by
  induction Q with
  | nil => rfl
  | cons a as ih => simp only [SlabOneD.peval, CutOneD.peval, ih]

/-- `polyR` is `CutOneD.peval / Lam`. -/
lemma polyR_eq_cut (Lam : ℕ) (Q : List ℤ) (t : ℝ) :
    Cert.polyR Lam Q t = CutOneD.peval Q t / Lam := by
  rw [polyR_eq_peval, slab_peval_eq_cut]

/-- **Cap specification from a certificate and three contact factorisations.**  The numbers
`δ, η, τ` only have to satisfy the (rational) side conditions of `Coerce`. -/
theorem capSpec_of_contacts (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (halo : cf.alo = -1)
    (cA : Coerce.ContactA) (cB : Coerce.Contact1) (cC : Coerce.Contact1)
    (hcA : cA.check = true) (hcB : cB.check = true) (hcC : cC.check = true)
    (hQA : cA.Q = cf.HA) (hDA : cA.Dq = cf.Lam)
    (hQB : cB.Q = cf.HB) (hDB : cB.Dq = cf.Lam)
    (hQC : cC.Q = cf.HC) (hDC : cC.Dq = cf.Lam)
    {δ η τ : ℝ} (hτ : τ ≤ 1 / 16250)
    (hE : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 ≤ cf.ef + δ)
    (hη : 0 ≤ η)
    (hya : 0 ≤ (cA.ya1 : ℝ) / cA.ya2)
    (ha0 : ((cA.ya1 : ℝ) / cA.ya2) ^ 2 ≤ (1 - cf.ahi) / 2) (ha1 : cf.ahi < 1)
    (hδA : 8 * cA.Dq * δ ≤ ((cA.g0n : ℝ) / cA.g0d) * τ)
    (hδB : 2 * cB.Dq * δ ≤ ((cB.g0n : ℝ) / cB.g0d) * (cB.q * η) ^ 2)
    (hτB : |1 - 2 * ((cB.p : ℝ) / cB.q) ^ 2| + 2 * η * (2 * ((cB.p : ℝ) / cB.q) + η) ≤ τ)
    (hδC : 2 * cC.Dq * δ ≤ ((cC.g0n : ℝ) / cC.g0d) * (cC.q * η) ^ 2)
    (hτC : |1 - 2 * ((cC.p : ℝ) / cC.q) ^ 2 - (-1 / 2)| + 2 * η * (2 * ((cC.p : ℝ) / cC.q) + η) ≤ τ) :
    CapSpec cf.ahi := by
  refine capSpec_of_tcert cf hm hA hB hG halo hτ hE ?_ ?_ ?_
  · intro t h1 h2
    have := Coerce.ContactA.hA cA hcA hya ha0 ha1 hδA t h1 h2
    rw [hQA, hDA] at this
    rwa [Cert.TCert.HAf, polyR_eq_cut]
  · intro t h1 h2
    have := Coerce.Contact1.hB cB hcB hη hδB hτB t h1 h2
    rw [hQB, hDB] at this
    rwa [Cert.TCert.HBf, polyR_eq_cut]
  · intro t h1 h2
    have := Coerce.Contact1.hC cC hcC hη hδC hτC t h1 h2
    rw [hQC, hDC] at this
    rwa [Cert.TCert.HCf, polyR_eq_cut]

/-- **Cap specification from a certificate and relaxed contact factorisations.** -/
theorem capSpec_of_contactsR (cf : Cert.TCert) (hm : cf.checkMeta = true)
    (hA : cf.chkA = true) (hB : cf.chkB = true) (hG : cf.chkG = true)
    (halo : cf.alo = -1)
    (cA : Coerce.ContactA) (cB : Coerce.Contact1R) (cC : Coerce.Contact1R)
    (hcA : cA.check = true) (hcB : cB.check = true) (hcC : cC.check = true)
    (hQA : cA.Q = cf.HA) (hDA : cA.Dq = cf.Lam)
    (hQB : cB.Q = cf.HB) (hDB : cB.Dq = cf.Lam)
    (hQC : cC.Q = cf.HC) (hDC : cC.Dq = cf.Lam)
    {δ η τ : ℝ} (hτ : τ ≤ 1 / 16250)
    (hE : (64746914946881624399325125141349666026519 : ℝ) / 10 ^ 40 ≤ cf.ef + δ)
    (hη : 0 ≤ η)
    (hya : 0 ≤ (cA.ya1 : ℝ) / cA.ya2)
    (ha0 : ((cA.ya1 : ℝ) / cA.ya2) ^ 2 ≤ (1 - cf.ahi) / 2) (ha1 : cf.ahi < 1)
    (hδA : 8 * cA.Dq * δ ≤ ((cA.g0n : ℝ) / cA.g0d) * τ)
    (hδB : 2 * cB.s * cB.Dq * δ ≤ ((cB.g0n : ℝ) / cB.g0d) * (cB.q * η) ^ 2)
    (hτB : |1 - 2 * ((cB.p : ℝ) / cB.q) ^ 2| + 2 * η * (2 * ((cB.p : ℝ) / cB.q) + η) ≤ τ)
    (hδC : 2 * cC.s * cC.Dq * δ ≤ ((cC.g0n : ℝ) / cC.g0d) * (cC.q * η) ^ 2)
    (hτC : |1 - 2 * ((cC.p : ℝ) / cC.q) ^ 2 - (-1 / 2)| + 2 * η * (2 * ((cC.p : ℝ) / cC.q) + η) ≤ τ) :
    CapSpec cf.ahi := by
  refine capSpec_of_tcert cf hm hA hB hG halo hτ hE ?_ ?_ ?_
  · intro t h1 h2
    have := Coerce.ContactA.hA cA hcA hya ha0 ha1 hδA t h1 h2
    rw [hQA, hDA] at this
    rwa [Cert.TCert.HAf, polyR_eq_cut]
  · intro t h1 h2
    have := Coerce.Contact1R.hB cB hcB hη hδB hτB t h1 h2
    rw [hQB, hDB] at this
    rwa [Cert.TCert.HBf, polyR_eq_cut]
  · intro t h1 h2
    have := Coerce.Contact1R.hC cC hcC hη hδC hτC t h1 h2
    rw [hQC, hDC] at this
    rwa [Cert.TCert.HCf, polyR_eq_cut]

end Glue
end ThomsonN5
