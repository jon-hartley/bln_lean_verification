import BLN

#check BLN.Analytic.proposed_refinement_inputs
#print axioms BLN.Analytic.proposed_refinement_inputs
#check BLN.Analytic.balanced_endpoint_target_uniform_draft
#print axioms BLN.Analytic.balanced_endpoint_target_uniform_draft
#check BLN.Analytic.balanced_endpoint_target
#print axioms BLN.Analytic.balanced_endpoint_target
#check BLN.Analytic.endpoint_increment_target
#print axioms BLN.Analytic.endpoint_increment_target
#check BLN.Geometry.neighborlinessThreshold_eq_endpointCriticalMinimum
#print axioms BLN.Geometry.neighborlinessThreshold_eq_endpointCriticalMinimum
#check BLN.Geometry.neighborlinessThreshold_eq_balanced_endpoint
#print axioms BLN.Geometry.neighborlinessThreshold_eq_balanced_endpoint
#check BLN.Geometry.neighborlinessThreshold_lt_unbalanced_endpoint
#print axioms BLN.Geometry.neighborlinessThreshold_lt_unbalanced_endpoint
#check BLN.Geometry.neighborlinessThreshold_strictly_decreases
#print axioms BLN.Geometry.neighborlinessThreshold_strictly_decreases

#check BLN.Geometry.hasExposedNeighborlyArcs_neighborlinessThreshold
#print axioms BLN.Geometry.hasExposedNeighborlyArcs_neighborlinessThreshold

-- Explicitly check the final mathematical statement shapes, rather than only
-- checking that the declaration names exist in the environment.
example : ∀ k h : ℕ, BLN.Analytic.PhysicalUnbalanced k h → ∀ r : ℝ,
    -1 < r → r < 1 → BLN.Analytic.obstruction k (k % 2) r = 1 →
    BLN.Analytic.obstruction k h r < 1 :=
  BLN.Analytic.balanced_endpoint_target

example : ∀ p q : ℕ, 1 ≤ p → p ≤ q → ∀ r : ℝ,
    -1 < r → r < 1 → BLN.Analytic.obstruction (p + q) (q - p) r = 1 →
    1 < BLN.Analytic.obstruction (p + q + 1) (q - p + 1) r :=
  BLN.Analytic.endpoint_increment_target

open BLN.Geometry BLN.Trigonometric in
example {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k = endpointCriticalMinimum k :=
  neighborlinessThreshold_eq_endpointCriticalMinimum hk

open BLN.Geometry BLN.Trigonometric in
example {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k = geometricEndpointArc (k / 2) ((k + 1) / 2) :=
  neighborlinessThreshold_eq_balanced_endpoint hk

open BLN.Geometry BLN.Trigonometric in
example {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k)
    (hunbalanced : min p q < k / 2) :
    neighborlinessThreshold k < geometricEndpointArc p q :=
  neighborlinessThreshold_lt_unbalanced_endpoint hp hq hsum hunbalanced

open BLN.Geometry in
example {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold (k + 1) < neighborlinessThreshold k :=
  neighborlinessThreshold_strictly_decreases hk
