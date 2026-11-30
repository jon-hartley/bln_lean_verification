import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# The concrete analytic BLN targets

This file defines the actual projective moment integrals from the manuscript.
`BLN.MainTheorems` assembles the all-dimension balanced comparison.
`BLN.CriticalBracket` proves the endpoint-increment comparison directly.
Both propositions below are definitions, not axioms.

The analytic targets in this file do not assume a geometric reduction.
Actual analytic critical-root existence and uniqueness are proved in
`BLN.AnalyticRoots` and `BLN.CriticalArcs`; `BLN.AnalyticConclusions`
supplies the canonical analytic arc conclusions. The abstract comparison
interfaces remain modular in `BLN.GeometricReduction`. Later modules
construct the geometric endpoint family, and `BLN.GlobalNeighborliness`
proves its minimum equals the actual local-neighborliness threshold.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set

def Q (r x : ℝ) : ℝ := x ^ 2 - 2 * r * x + 1

theorem Q_pos {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 0 < Q r x := by
  have hc : 0 < (1 - r) * (1 + r) :=
    mul_pos (sub_pos.mpr hrhi) (by linarith)
  dsimp [Q]
  nlinarith [sq_nonneg (x - r)]

/-- The signed power weight. The exponent of x is a natural number, so
negative x carries the physical parity rather than an absolute value. -/
def powerWeight (a : ℕ) (K r x : ℝ) : ℝ := x ^ a * (Q r x) ^ (-K)

theorem powerWeight_pos {a : ℕ} {K r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hx : 0 < x) :
    0 < powerWeight a K r x := by
  exact mul_pos (pow_pos hx a) (Real.rpow_pos_of_pos (Q_pos hrlo hrhi) (-K))

theorem powerWeight_nonneg {a : ℕ} {K r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hx : 0 ≤ x) :
    0 ≤ powerWeight a K r x := by
  exact mul_nonneg (pow_nonneg hx a)
    (Real.rpow_pos_of_pos (Q_pos hrlo hrhi) (-K)).le

theorem powerWeight_zero {a : ℕ} (ha : 0 < a) (K r : ℝ) :
    powerWeight a K r 0 = 0 := by
  simp [powerWeight, zero_pow (Nat.ne_of_gt ha)]

def moment (k j : ℕ) (r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), powerWeight j ((k : ℝ) + 1 / 2) r x

def mean (k h : ℕ) (r : ℝ) : ℝ :=
  moment k (k - h) r / moment k (k - 1 - h) r

def innerMass (k h : ℕ) (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..mean k h r,
    (mean k h r - x) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x

def outerMass (k h : ℕ) (r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ),
    (mean k h r + x) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) (-r) x

def obstruction (k h : ℕ) (r : ℝ) : ℝ := innerMass k h r / outerMass k h r

/-- Physical unbalanced indices from the manuscript. -/
def PhysicalUnbalanced (k h : ℕ) : Prop :=
  2 ≤ k ∧ 2 ≤ h ∧ h ≤ k - 2 ∧ h % 2 = k % 2

/-- The all-dimension comparison at the physical balanced root.
For odd k the reference is h=1, while for even k it is h=0. -/
def BalancedEndpointTarget : Prop :=
  ∀ k h : ℕ, PhysicalUnbalanced k h → ∀ r : ℝ,
    -1 < r → r < 1 → obstruction k (k % 2) r = 1 → obstruction k h r < 1

/-- Increasing the larger endpoint multiplicity is already unsafe at the
old critical parameter. This concrete analytic proposition is proved by
`BLN.Analytic.endpoint_increment_target` in `BLN.CriticalBracket`.
Existence and ordering of critical roots are established in separate modules.
The geometric endpoint identification and full neighborliness reduction
are proved later, culminating in `BLN.GlobalNeighborliness`. -/
def EndpointIncrementTarget : Prop :=
  ∀ p q : ℕ, 1 ≤ p → p ≤ q → ∀ r : ℝ,
    -1 < r → r < 1 → obstruction (p + q) (q - p) r = 1 →
    1 < obstruction (p + q + 1) (q - p + 1) r

end

end BLN.Analytic
