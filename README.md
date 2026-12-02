# Thomson problem, N = 5: Lean 4 proof

The triangular bipyramid is the unique minimiser (up to isometries of ℝ³ and relabelling) of the Coulomb energy
`∑_{i<j} 1/‖x_i − x_j‖` among 5 distinct points on the unit sphere.

- Statements: `formal/lean/ComparatorChallenges/ThomsonN5.lean` (`thomson_five`, `thomson_five_unique`, as `sorry`).
- Proofs: `formal/lean/ThomsonN5/Solution.lean`, built from the modules in `formal/lean/ThomsonN5/`.
- The proof ports the architecture of the N = 7 package (pentagonal bipyramid): Case 1 (all inner products ≥ −9/10),
  three slabs and a near-sharp cap certified by typed three-point SDP certificates, and exact local minimality.
  All certificates are exact integer data checked in the Lean kernel (`decide +kernel`).
- `STATUS.md` is the module-by-module record; `certs/` and `tools/` hold the certificate generators.

## Checking

```sh
cd formal/lean
bash scripts/check.sh                          # build, axioms, statement comparison
bash scripts/negative-control.sh               # tampered statement must be detected
bash ComparatorChallenges/run_comparator.sh    # leanprover/comparator
bash scripts/second-kernel.sh                  # lean4export + nanoda (needs cargo)
```

Lean `v4.34.1`, Mathlib `d13f23b7…` (pinned; do not run `lake update`). Each module checks in roughly 6–9 GB resident.

## Verification record (2026-12-02)

`verification/`: `check.sh` passed from a clean build (axioms `propext`, `Classical.choice`, `Quot.sound`;
statement comparison OK); negative control OK; Comparator: "Your solution is okay!" (run on macOS with Comparator's
non-sandboxing landrun shim). Second kernel: nanoda checked 46,106 declarations with no errors and rejected an
export with one certificate integer changed by +1.
