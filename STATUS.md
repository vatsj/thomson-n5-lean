# Thomson N = 5 Lean certificate — working status

Goal: Lean 4 proofs of `ThomsonN5.thomson_five` and `thomson_five_unique` (statements in
`formal/lean/ComparatorChallenges/ThomsonN5.lean`), by porting the N = 7 package
(`~/repos/thomson-n7-lean`, frozen: read it, never edit it). Same toolchain and Mathlib pin; never `lake update`.
**2026-12-02: both theorems are proved.** `bash formal/lean/scripts/check.sh` passes (clean build, axioms = propext / Classical.choice / Quot.sound, statement comparison OK) and `scripts/negative-control.sh` passes. Comparator and the second kernel (nanoda, with a tampered-export control) also pass; logs in `verification/`.

## Layout
- `formal/lean/ThomsonN5/*.lean` — modules (N = 7 is one 17,895-line file needing 14 GB; here it is split so each
  module checks under a few GB). Build: `cd formal/lean && lake build ThomsonN5.<Module>`.
- `tools/split.py` — copies a line range of the N = 7 `Solution.lean` into a module with the namespace renamed.
- Numerics and solvers: `~/repos/thomson-research/threepoint/` (`RESULTS.md`, `typed.py`, `typed_hp.py`,
  Modal app `modal_app.py` + `spawn.py`).

## Architecture being ported (N = 7 PAPER.md §3, §5–§8)
Split on the smallest inner product m. Case 1 (m ≥ −9/10): untyped three-point certificate. Slabs and cap
(m < −9/10): typed pole/ring certificate (`TCert`, degree 10: F-blocks of sizes 6..1 for pole and ring colours,
SOS blocks for the three slack identities, polynomial minorants H_A, H_B, H_C ≤ phi). Cap: bound within δ of E(P),
coercivity pins every inner product within τ of its node, then local minimality of P.
N = 5 differences: ring size n = 3 (so 3 PPR, 6 PRR, 1 RRR triples; n−2 = 1, C(3,3) = 1); ring–ring pairs have the
single node −1/2 (N = 7 has two, c1 and c2), so no K5 two-colouring / `T4` rigidity is needed.
Index convention (as N = 7): ring = 0..2, poles = 3, 4 in `triBipyramid`; the typed bound relabels poles to 0, 1.

## Numerical feasibility (float/sampled, phi used directly — see threepoint/RESULTS.md)
- Case 1, cut −0.9: bound E*+8.0e-3. Slabs [−.95,−.90] +7.0e-3, [−.97,−.95] +5.0e-3, [−.99,−.97] +2.2e-3 (d = 10).
- Cap [−1,−.99], d = 10, SDPA-GMP: sharp, verified E* − 6e-14.
- Hessian at P, modulo rotations: smallest eigenvalue 0.250 (N = 7: 0.0092), so the N = 7 local-minimality
  constants (E − E(P) ≥ 1e-3·Σ‖y−P‖² within 1e-4; τ ≤ 1/165000) should hold with a large margin.
- NOT yet tested: the bounds with polynomial minorants in place of phi, and exact rational rounding.

## Modules
| Module | Source (N = 7 lines) | State |
|---|---|---|
| Statement | 1–310 rewritten for N = 5 | builds; `triBipyramid_energy = 1/2 + 3√2 + √3` proved |
| Base | 311–513, Gram values rewritten | builds |
| ThreePoint, Kron, Cert, M2, P3ext, Gauge | 514–3335, 3989–4099, 4703–4881 verbatim | build |
| QCore1, QCore2 | 6733–8262, 8402–8667 | NOT generic: machine-generated Hessian certificate for the pentagon (compiles standalone). Needs an N = 5 analogue and its generator |
| Typed | 10588–10958 verbatim | builds |
| CutOneD | 9123–9584 verbatim | builds |
| Coerce | 12905–13759; two-node `hC` lemmas replaced by one-node (ν = −1/2) | builds |
| CertF, SlabHead | 13760–14042, 15100–15582 verbatim | build |
| GramChart | 5198–5651 (`GV`), constants redone for the triple P0,P1,P3 | builds; chart radius is **13/2·w** (N = 7: 11/2·w) |
| LocalWindow | selected `TwoRegime` decls (LocalMinAt, LocalGram, InWindow, LocalGramA, …) | builds |
| GlueRooted | 12000–12299 (`Asm_Glue1`); Case-1 margin is a hypothesis `hC1` | builds |
| GlueTube | 12300–12476 (`Asm_Glue2`); `tubeRigid` proved directly (single ring node) | builds |
| Typed3 (agent) | 10959–11299 for n = 3: /3, /2, /1; cγ = e + 2sP + 3sR − 3cα − 6cβ | builds |
| GlueTyped | 12493–12663 (`Asm_Glue3`) | builds |
| GlueSpecs | 12664–12818 (`Asm_Glue4`): `CapSpec` (τ ≤ **1/16250**), `SlabSpec`, `five_of_specs` | builds |
| CertT | 14043–15099 for n = 3 (generated with Typed3 by `certs/port_certT.py`; do not hand-edit) | builds |
| LocalMinData, LocalMin, LocalMinAt | P1, LOC1, Q2, LOC2 ported; new Hessian certificate from `tools/gen_localmin.py` (1/20·Σ‖h‖² ≤ Qhess + 2·Pen) | **builds, no sorry**; `TwoRegime.localMinAt_tiny : LocalMinAt (1/30000)` on the 3 standard axioms. Wider versions exist (`tri_local_min_sup_wide`, radius 1/2500 ⇒ τ could be relaxed to 1/16250 if the cap needs it) |
| EPBounds, ThreePointCut, Case1Data, Case1 | 6517–6599, 5929–6063, 9586–10544; new certificate from `certs/case1/gen.py` + `emit.py` (SOS degree d = 3, Λ = 2^112, 18.6 KB) | **builds, no sorry**; `Case1.case1_margin` with η = **1/400**, 3 standard axioms. `Case1.lean` is hand-written: its literals must be edited if the generator parameters change |
| EPEnc | 12819–12904 analogue: E(P) ∈ [64746914946881624399325125141349666026518, …519]/10^40 | builds |
| Bridge | 15583–15886 (checked `TCert` + 1-D facts ⇒ `SlabSpec`/`CapSpec`; ring contact is one-node `Contact1R`) | builds |
| Slab_s99_97, Slab_s97_95, Slab_s95_90 | new data from `certs/gen_slab.py` (Λ = 2^100; e = E*+5e-4, +1e-3, +1e-3), incl. 1-D minorant certificates | **build**, 7 `decide +kernel` each, ~40 s each |
| SlabsFinal | `Final.slab_*`, `Final.five_of_capSpec : CapSpec (−99/100) → both theorems` | **builds**; 3 standard axioms |
| Cap_tc, Cap_ct, CapSpec | new data from `certs/gen_cap.py` (SDPA-GMP 256-bit; Λ = 2^200; e = E* − 1.0e-12; δ = 1.01e-12, η = 1.776e-5, τ = 1/16250) | **build**; `Final.capspec_cap` |
| Solution, root `ThomsonN5.lean` | `thomson_five`, `thomson_five_unique` | **build**; 3 standard axioms |

Not ported on purpose: M3 (contact rigidity), M6/T4 (pentagon colouring), RegB, the `cnt`/count-rigidity
route, `cap_of_typed` (exactly sharp cap) — none is in the dependency cone once the tube route is used.

**Spine (builds):** `Glue.five_of_specs hη hC1 hLM a K hK hcap hslab` gives both theorems from
(1) `hC1`: Case-1 margin η > 0 — DONE (`Case1.case1_margin`, η = 1/400); (2) `hLM : TwoRegime.LocalMinAt (1/2500)` — DONE (`TwoRegime.localMinAt_wide`; the tube is τ ≤ 1/16250 = (2/13)·(1/2500)); (3) `CapSpec (a 0)`;
(4) `SlabSpec (a k) (a (k+1))` for k < K — DONE for the three cells, with −9/10 ≤ a K. Planned cuts: a = −99/100, −97/100, −95/100, −9/10.

## Rounding method that worked for Case 1 (reuse for slabs; see certs/case1/)
Exact coefficient-matching SDP (no sampling); phase 1 maximise e, phase 2 fix e below the optimum and maximise λ
with all blocks ⪰ λI; store each block as integer LDLᵀ (exactly PSD whatever the rounding); put the exact integer
residual of the identity into the diagonally dominant remainder Δ of one block after subtracting μI (μ = λ/2).
Needs strict feasibility, so it does NOT apply to the sharp cap as is (λ scales with the back-off from the optimum).

## Certificate generator (to be written; N = 7's was not published)
Must emit, per cell, a `TCert`: Λ, band, integers e, cα, cβ, integer polynomials H_A/H_B/H_C/ψ_Ba/ψ_Cb, F-blocks
as (pivots, columns, diagonally dominant remainder), SOS blocks with multipliers for idA/idB/idG, plus the 1-D
minorant certificates (Bernstein pieces; `Contact1R`/`ContactA` at the nodes y = √((1−t)/2)).
N = 7 parameters for reference: slabs Λ = 2^100, cap Λ = 2^136 with e = E(P) − 2.3e-16, δ = 5.1e-16.

## Modal spend (pre-approved: $20 from 2026-12-02)
Rough rate: 2 CPU + 8 GB ≈ $0.15/h; 4 CPU + 32 GB ≈ $0.45/h (estimates, not billed figures).
- 2026-12-01/02 cap d = 10 rounds 8–11 (≈6 h at 4/32): ≈ $3 — before the pre-approval.
- 2026-12-01/02 cap d = 12 rounds 0–5 (≈15 h at 4/32): ≈ $7 — before the pre-approval.
- 2026-12-02 cap d = 12 rounds 6–11 (cap 12 rounds, 2/8, ≈14 h): ≈ $2 against the $20.

## Verification scripts (adapted from N = 7, `formal/lean/scripts/`)
`check.sh` (token scan, build, axioms, statement fidelity across the split modules via `DUMP_PREFIX`),
`negative-control.sh`, `second-kernel.sh`, `tools.sh`, `ComparatorChallenges/run_comparator.sh` + json.
They expect `ThomsonN5/Solution.lean` (final theorems) and a root `ThomsonN5.lean`; not yet run end to end.

## Open work
- README / claim / theorem-map docs, checksums, a write-up; first git commit.
- Fragile spots: `Case1.lean` and `Solution.lean` are hand-written against generated data; the cap's B/C contact
  curvature is not enforced by the SDP (emit stops at the side-condition check if it shifts).
