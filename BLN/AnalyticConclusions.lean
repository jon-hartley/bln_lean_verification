import BLN.CanonicalArcs
import BLN.MainTheorems

/-!
# Closed conclusions for the canonical analytic arc family

These theorems use the actual projective integrals, the proved existence
and uniqueness of their critical roots, and the all-dimension balanced
comparison. Their only hypotheses are the stated natural index bounds.

The later module `GeometricEndpointConclusions` proves the identification
with the minimum over actual endpoint-critical polynomials.
`GlobalNeighborliness` proves that this minimum equals the actual
local-neighborliness threshold. The closed analytic conclusions here do
not assume that global geometric reduction.
-/

namespace BLN.Analytic

noncomputable section

/-- The balanced actual critical arc is an attained minimum among all
positive endpoint splits in every dimension at least two. -/
theorem canonical_balanced_minimum {k : ℕ} (hk : 2 ≤ k) :
    GeometricReduction.EndpointMinimumAt canonicalArc (canonicalThreshold k) k :=
  canonical_balanced_minimum_of_target balanced_endpoint_target hk

/-- Every positive endpoint split has critical arc at least the balanced
one, without any supplied root or analytic estimate. -/
theorem canonical_balanced_le {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k) :
    canonicalThreshold k ≤ canonicalArc p q :=
  canonical_balanced_le_of_target balanced_endpoint_target hp hq hsum

/-- Each ordered unbalanced split has strictly larger actual critical
arc than the balanced split. -/
theorem canonical_unbalanced_lt {k p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hunbalanced : p < k / 2) : canonicalThreshold k < canonicalArc p q :=
  canonical_unbalanced_lt_of_target balanced_endpoint_target hp hpq hsum hunbalanced

/-- The strict comparison in a symmetric form, with no endpoint ordering
hypothesis. -/
theorem canonical_unbalanced_lt_unordered {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k)
    (hunbalanced : min p q < k / 2) : canonicalThreshold k < canonicalArc p q :=
  canonical_unbalanced_lt_unordered_of_target balanced_endpoint_target
    hp hq hsum hunbalanced

/-- The canonical analytic threshold decreases at every successive
dimension, starting at dimension parameter two. -/
theorem canonical_threshold_decreases {k : ℕ} (hk : 2 ≤ k) :
    canonicalThreshold (k + 1) < canonicalThreshold k :=
  canonical_threshold_decreases_of_target balanced_endpoint_target hk

/-- Strict decrease also holds between arbitrary ordered dimensions at
least two. -/
theorem canonical_threshold_strictAntiOn :
    StrictAntiOn canonicalThreshold (Set.Ici (2 : ℕ)) :=
  canonical_threshold_strictAntiOn_of_target balanced_endpoint_target

end

end BLN.Analytic
