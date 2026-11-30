import BLN.NeighborlinessInduction

/-!
# The full geometric neighborliness conclusions

The threshold here is the supremum defined from actual exposed faces of
the actual symmetric moment orbitope. Arbitrary weighted interpolation,
moving interior nodes, and concrete coalescence limits prove the global
endpoint-minimum reduction. No geometric reduction hypothesis remains.

The analytic comparison is supplied by the uniform proof and elementary
base calculations. Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
-/

namespace BLN.Geometry

noncomputable section

open Trigonometric

/-- The ordinary exposed-face neighborliness threshold equals the
minimum over actual endpoint-critical polynomials, with no reduction
assumption. Both sides retain their independent geometric definitions. -/
theorem neighborlinessThreshold_eq_endpointCriticalMinimum {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k = endpointCriticalMinimum k :=
  neighborlinessThreshold_eq_endpointMinimum_of_weighted_positive hk
    (weightedInterpolationPositiveBelow_endpointMinimum hk)

/-- The previously explicit global reduction proposition is now proved. -/
theorem neighborlinessMinimumReduction : NeighborlinessMinimumReduction :=
  fun _ hk => neighborlinessThreshold_eq_endpointCriticalMinimum hk

/-- The open-arc property holds at the endpoint minimum itself. Thus the
formal supremum is the largest admissible open-arc length, as in BLN. -/
theorem hasExposedNeighborlyArcs_endpointCriticalMinimum {k : ℕ} (hk : 2 ≤ k) :
    HasExposedNeighborlyArcs k (endpointCriticalMinimum k) :=
  hasExposedNeighborlyArcs_at_endpointMinimum_of_weighted_positive hk
    (weightedInterpolationPositiveBelow_endpointMinimum hk)

theorem hasExposedNeighborlyArcs_neighborlinessThreshold {k : ℕ} (hk : 2 ≤ k) :
    HasExposedNeighborlyArcs k (neighborlinessThreshold k) := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum hk]
  exact hasExposedNeighborlyArcs_endpointCriticalMinimum hk

theorem neighborlinessThreshold_eq_canonicalThreshold {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k = Analytic.canonicalThreshold k := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum hk,
    endpointCriticalMinimum_eq_canonicalThreshold hk]

/-- Balanced endpoints attain the genuine neighborliness threshold in
every dimension parameter `k ≥ 2`. -/
theorem neighborlinessThreshold_eq_balanced_endpoint {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k = geometricEndpointArc (k / 2) ((k + 1) / 2) := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum hk,
    geometric_balanced_endpoint_minimum hk]

theorem neighborlinessThreshold_le_endpoint {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k) :
    neighborlinessThreshold k ≤ geometricEndpointArc p q := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum (by omega)]
  exact geometric_balanced_endpoint_le hp hq hsum

theorem neighborlinessThreshold_lt_unbalanced_endpoint {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k)
    (hunbalanced : min p q < k / 2) :
    neighborlinessThreshold k < geometricEndpointArc p q := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum (by omega)]
  exact geometric_unbalanced_endpoint_lt hp hq hsum hunbalanced

/-- Strict threshold monotonicity for the actual exposed-face
neighborliness problem, without a geometric-reduction premise. -/
theorem neighborlinessThreshold_strictly_decreases {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold (k + 1) < neighborlinessThreshold k := by
  rw [neighborlinessThreshold_eq_endpointCriticalMinimum (by omega),
    neighborlinessThreshold_eq_endpointCriticalMinimum hk]
  exact geometric_endpoint_minimum_decreases hk

end

end BLN.Geometry
