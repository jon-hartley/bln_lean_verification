# Barvinok–Lee–Novik balanced-endpoint conjecture — Lean 4 verification

Formal verification, in Lean 4 with Mathlib, of the results of

> J. S. Hartley, *Resolving the Barvinok–Lee–Novik Balanced-Endpoint Conjecture:
> Strict Threshold Monotonicity for the Symmetric Moment Curve* (`paper/`)

For `k ≥ 2`, `φ_k` is the local neighborliness threshold of the symmetric moment curve
`U_k(t) = (cos t, sin t, cos 3t, sin 3t, …, cos (2k−1)t, sin (2k−1)t)`: the largest arc length
such that any at most `k` distinct parameters in an open arc of that length span a face of
`conv U_k(S¹) ⊂ ℝ^{2k}`. `L(p, q)` is the critical arc for endpoint multiplicities `2p` and `2q`.

## What is proved

| Statement | Lean theorem |
|---|---|
| `φ_k = L(⌊k/2⌋, ⌈k/2⌉)` for `k ≥ 2` (Theorem 1) | `BLN.Geometry.neighborlinessThreshold_eq_balanced_endpoint` |
| `φ_k < L(p, q)` for every unbalanced split `p + q = k` (Theorem 1) | `BLN.Geometry.neighborlinessThreshold_lt_unbalanced_endpoint` |
| `φ_k` is the minimum of the critical endpoint arcs | `BLN.Geometry.neighborlinessThreshold_eq_endpointCriticalMinimum` |
| `L(p, q+1) < L(p, q)` for `1 ≤ p ≤ q` (inequality (1)) | `BLN.Analytic.canonicalArc_increment_right_lt`, analytic core `BLN.Analytic.endpoint_increment_target` |
| `φ_{k+1} < φ_k` for `k ≥ 2` (inequality (2)) | `BLN.Geometry.neighborlinessThreshold_strictly_decreases` |
| the analytic balanced comparison in every dimension | `BLN.Analytic.balanced_endpoint_target` |

`neighborlinessThreshold k` is defined from scratch in `BLN/RakedFaces.lean` as the supremum of
the arc lengths `L ∈ [0, 2π]` for which every set of at most `k` parameters in an open arc of
length `L` spans an exposed face of the real convex hull of the curve (`BLN/CurveGeometry.lean`).
The global reduction from this threshold to the endpoint arcs is proved in Lean, not assumed.
The balancing argument follows the paper's analytic proof, with no finite certificate table and
no numerical root computation.

None of these theorems has extra hypotheses. Every audited declaration depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`. The source contains no `sorry`,
`admit`, user-declared `axiom` or `native_decide`.

## Building

Requirements: [elan](https://github.com/leanprover/elan), git, Python 3, and a few GB of disk.

```bash
git clone https://github.com/jon-hartley/bln_lean_verification && cd bln_lean_verification
lake exe cache get        # downloads prebuilt Mathlib for the pinned commit
lake build                # builds the 104 project modules
lake env lean AuditUniform.lean   # prints the theorem types and axiom reports
```

The toolchain (`lean-toolchain`) is `leanprover/lean4:v4.19.0`. Mathlib is pinned to
`c44e0c8ee63ca166450922a373c7409c5d26b00b` in `lakefile.toml` and `lake-manifest.json`.

For the full audit run:

```bash
python3 verify_uniform.py --cold
```

It scans the local import closure for admissions, checks the pinned dependency revisions,
rebuilds the project, checks the explicit theorem types in `AuditUniform.lean`, requires the
nine named axiom reports to use only the standard axioms, and checks that no source changed
during the run. It writes its logs to `verification_run/` and ends with
`BUILD_AND_NAMED_AXIOM_AUDIT_PASSED` on success. The same run is available as the manually
triggered GitHub Actions workflow in `.github/workflows/verify.yml`.

## Layout

```
BLN.lean                 root module
BLN/                     103 modules: geometric reduction, integral obstruction, analytic estimates
BLN/UniformRefinement/   the uniform balanced comparison and elementary base cases
AuditUniform.lean        theorem-type checks and #print axioms for the main declarations
verify_uniform.py        clean-build audit driver
verification/            logs of the passing audit run
paper/                   the paper (.tex and .pdf)
```

## Verification record

On 2026-11-30 the project was built from a clean local build directory with Lean `v4.19.0` and
Mathlib `c44e0c8ee6`, with 0 errors. `verify_uniform.py --cold` reported
`BUILD_AND_NAMED_AXIOM_AUDIT_PASSED` for 104 modules. Its status, build log, axiom report and
source hashes are in `verification/` (local paths replaced by `<repo>`).
