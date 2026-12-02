import ThomsonN5.Case1Data
import ThomsonN5.ThreePointCut
import ThomsonN5.EPBounds

/-! # Case 1 for N = 5: all inner products `≥ -9/10`

Every configuration of 5 points on the unit sphere all of whose pairwise inner products are
`≥ -9/10` has Coulomb energy at least `E(P) + 1/400`, `P` the triangular bipyramid
(the N = 5 analogue of block CASE1 of the N = 7 package, Solution.lean lines 10272-10544).

The proof is the exact three-point certificate `Case1Data.cf` (degree-3 monomials, checked by
`Cert.Cert3.check`) together with the one-dimensional certificate `Case1Data.cutCert` of `H ≤ φ` on
`[-9/10, 1)`.  Both checks are closed by `decide +kernel`; the certificate is small enough that the
Kronecker check of the identity is evaluated in one kernel call. -/

namespace ThomsonN5
namespace Case1

open scoped InnerProductSpace
open ThomsonN5.Cert ThomsonN5.Cert.Cert3

/-- The packed cut certificate passes the exact check (positive semidefinite blocks and the
Kronecker check of the polynomial identity). -/
theorem cf_ok : Case1Data.cf.check = true := by decide +kernel

/-- The one-dimensional certificate passes the exact check. -/
theorem cutCert_ok : Case1Data.cutCert.check 19 20 = true := by decide +kernel

/-- **`H ≤ φ` on the cut.**  The degree-6 minorant `H(t) = Q(t) / Lam` satisfies `H(t) ≤ φ(t)` for
`-9/10 ≤ t < 1`. -/
theorem cutH_le_phi {t : ℝ} (h1 : (-9 / 10 : ℝ) ≤ t) (h2 : t < 1) :
    CutOneD.peval Case1Data.cutCert.Q t / Case1Data.cutCert.Lam ≤ (Real.sqrt (2 - 2 * t))⁻¹ :=
  CutOneD.Cert.sound 19 20 Case1Data.cutCert cutCert_ok (by push_cast; linarith) h2

/-- The polynomial of the packed three-point certificate is the polynomial of the
one-dimensional minorant certificate. -/
theorem h_eq : Case1Data.cf.h = Case1Data.cutCert.Q := rfl

/-- The denominators agree. -/
theorem lam_eq : Case1Data.cf.Lam = Case1Data.cutCert.Lam := rfl

/-- `Hf` is the polynomial `Q / Lam` of the one-dimensional certificate. -/
theorem Hf_eq (t : ℝ) :
    Case1Data.cf.Hf t
      = CutOneD.peval Case1Data.cutCert.Q t / (Case1Data.cutCert.Lam : ℝ) := by
  unfold Cert3.Hf
  rw [CutOneD.peval_eq_sum, h_eq, lam_eq]

/-- The certified bound `eps / Lam ≥ 6.477192`. -/
theorem eps_ge : (6477192 : ℝ) / 1000000 ≤ (Case1Data.cf.eps : ℝ) / (Case1Data.cf.Lam : ℝ) := by
  have hL : (0 : ℝ) < (Case1Data.cf.Lam : ℝ) := by
    have : 0 < Case1Data.cf.Lam := by decide +kernel
    exact_mod_cast this
  have hI : (6477192 : ℤ) * (Case1Data.cf.Lam : ℤ) ≤ 1000000 * Case1Data.cf.eps := by
    decide +kernel
  have hR : (6477192 : ℝ) * (Case1Data.cf.Lam : ℝ) ≤ 1000000 * (Case1Data.cf.eps : ℝ) := by
    exact_mod_cast hI
  rw [div_le_div_iff₀ (by norm_num) hL]
  linarith

/-- **Case 1 margin (exact certificate).**  Every configuration on the unit sphere all of whose
pairwise inner products are `≥ -9/10` has energy at least `E(P) + 1/400`. -/
theorem case1_margin : ∀ y ∈ SphereConfig 5, (∀ i j, i ≠ j → (-9 / 10 : ℝ) ≤ ⟪y i, y j⟫_ℝ) →
    coulombEnergy triBipyramid + 1 / 400 ≤ coulombEnergy y := by
  have hP := (EPBounds.coulombEnergy_tri_bounds).2
  have han : ((Case1Data.cf.an : ℤ) : ℝ) / (Case1Data.cf.ad : ℝ) = -9 / 10 := by
    show (((-9 : ℤ) : ℝ)) / (((10 : ℕ) : ℝ)) = -9 / 10
    norm_num
  have hC : (0 : ℝ) < ((Nat.choose 5 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by norm_num)
  refine TwoRegime.margin_of_threePoint_cut (H := Case1Data.cf.Hf) (a := -9 / 10) (η := 1 / 400)
    Case1Data.cf.K Case1Data.cf.m Case1Data.cf.Fm
    (fun k hk => fmat_psd Case1Data.cf.Lam ((check_parts cf_ok).2.2.2.1 k hk)) ?_ ?_
  · intro u v t hg hu hv ht
    have h := Cert3.hpt_cut Case1Data.cf cf_ok hg (by rw [han]; exact hu)
      (by rw [han]; exact hv) (by rw [han]; exact ht)
    have hdiv : (coulombEnergy triBipyramid + 1 / 400) / ((Nat.choose 5 2 : ℕ) : ℝ)
        ≤ ((Case1Data.cf.eps : ℝ) / (Case1Data.cf.Lam : ℝ)) / ((Nat.choose 5 2 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hC.le
      linarith [eps_ge, hP]
    have hn : Case1Data.cf.n = 5 := rfl
    rw [hn] at h
    linarith
  · intro t h1 h2
    rw [Hf_eq]
    exact cutH_le_phi h1 h2

end Case1
end ThomsonN5
