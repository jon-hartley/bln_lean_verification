import BLN.EndpointReflection
import BLN.AnalyticConclusions

/-!
# Conclusions for the actual endpoint polynomials

The endpoint critical lengths in this file are defined by the concrete
normalized raked polynomial, its global nonnegativity, and its additional
opposite-arc zero. The trigonometric bridge identifies this genuinely
geometric family with the previously verified analytic roots.

Its minimum is not defined to be the ordinary neighborliness threshold.
The proposition identifying those quantities is recorded at the end of
this file and proved later, from actual moving and coalescing roots, in
`GlobalNeighborliness`.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set

theorem endpointCritical_iff_analyticCriticalArc {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (L : ℝ) :
    EndpointCritical p q L ↔ Analytic.CriticalArc p q L :=
  endpointCritical_iff_obstruction hp hpq

/-- Every positive endpoint split has exactly one genuine polynomial
critical length below pi. Reflection handles either endpoint order. -/
theorem endpointCritical_exists_unique {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) : ∃! L : ℝ, EndpointCritical p q L := by
  by_cases hpq : p ≤ q
  · obtain ⟨L, hL, huniq⟩ := Analytic.analytic_critical_arc_exists_unique hp hpq
    refine ⟨L, (endpointCritical_iff_analyticCriticalArc hp hpq L).mpr hL, ?_⟩
    intro M hM
    exact huniq M ((endpointCritical_iff_analyticCriticalArc hp hpq M).mp hM)
  · have hqp : q ≤ p := by omega
    obtain ⟨L, hL, huniq⟩ := Analytic.analytic_critical_arc_exists_unique hq hqp
    refine ⟨L, (endpointCritical_swap_iff hp hq L).mpr
      ((endpointCritical_iff_analyticCriticalArc hq hqp L).mpr hL), ?_⟩
    intro M hM
    exact huniq M ((endpointCritical_iff_analyticCriticalArc hq hqp M).mp
      ((endpointCritical_swap_iff hp hq M).mp hM))

/-- This length is chosen from actual polynomial criticality, not from an
analytic root equation. Zero indices only receive a total-function default. -/
def geometricEndpointArc (p q : ℕ) : ℝ :=
  if h : 1 ≤ p ∧ 1 ≤ q then
    Classical.choose (endpointCritical_exists_unique h.1 h.2).exists
  else 0

theorem geometricEndpointArc_critical {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    EndpointCritical p q (geometricEndpointArc p q) := by
  unfold geometricEndpointArc
  rw [dif_pos ⟨hp, hq⟩]
  exact Classical.choose_spec (endpointCritical_exists_unique hp hq).exists

theorem geometricEndpointArc_eq_of_critical {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : EndpointCritical p q L) :
    geometricEndpointArc p q = L := by
  obtain ⟨M, _, huniq⟩ := endpointCritical_exists_unique hp hq
  exact (huniq _ (geometricEndpointArc_critical hp hq)).trans (huniq _ hL).symm

/-- The actual endpoint polynomial family is identified with the canonical
analytic arc family, including both endpoint orders. -/
theorem geometricEndpointArc_eq_canonicalArc (p q : ℕ) :
    geometricEndpointArc p q = Analytic.canonicalArc p q := by
  by_cases hp : 1 ≤ p
  · by_cases hq : 1 ≤ q
    · apply geometricEndpointArc_eq_of_critical hp hq
      by_cases hpq : p ≤ q
      · exact (endpointCritical_iff_analyticCriticalArc hp hpq _).mpr
          (Analytic.canonicalArc_critical hp hpq)
      · have hqp : q ≤ p := by omega
        apply (endpointCritical_swap_iff hp hq _).mpr
        rw [Analytic.canonicalArc_symm p q]
        exact (endpointCritical_iff_analyticCriticalArc hq hqp _).mpr
          (Analytic.canonicalArc_critical hq hqp)
    · have hm : ¬1 ≤ min p q := by omega
      simp [geometricEndpointArc, hq, Analytic.canonicalArc, hm]
  · have hm : ¬1 ≤ min p q := by omega
    simp [geometricEndpointArc, hp, Analytic.canonicalArc, hm]

theorem geometricEndpointArc_symm (p q : ℕ) :
    geometricEndpointArc p q = geometricEndpointArc q p := by
  rw [geometricEndpointArc_eq_canonicalArc, geometricEndpointArc_eq_canonicalArc,
    Analytic.canonicalArc_symm]

/-- The minimum is defined directly over actual critical endpoint
polynomials in dimension `2k`. It makes no reference to balanced indices. -/
def endpointCriticalMinimum (k : ℕ) : ℝ :=
  sInf {L : ℝ | ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = k ∧ EndpointCritical p q L}

theorem endpointCriticalMinimum_eq_canonicalThreshold {k : ℕ} (hk : 2 ≤ k) :
    endpointCriticalMinimum k = Analytic.canonicalThreshold k := by
  let S : Set ℝ := {L | ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = k ∧ EndpointCritical p q L}
  have hidx := GeometricReduction.balanced_indices hk
  have hmem : Analytic.canonicalThreshold k ∈ S := by
    refine ⟨k / 2, (k + 1) / 2, hidx.1, by omega, hidx.2.2.1, ?_⟩
    exact (endpointCritical_iff_analyticCriticalArc hidx.1 hidx.2.1 _).mpr
      (Analytic.canonicalThreshold_critical hk)
  have hlow : ∀ L ∈ S, Analytic.canonicalThreshold k ≤ L := by
    rintro L ⟨p, q, hp, hq, hsum, hcrit⟩
    have heq : Analytic.canonicalArc p q = L := by
      rw [← geometricEndpointArc_eq_canonicalArc]
      exact geometricEndpointArc_eq_of_critical hp hq hcrit
    rw [← heq]
    exact Analytic.canonical_balanced_le hp hq hsum
  have hbdd : BddBelow S := ⟨Analytic.canonicalThreshold k, hlow⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- Balanced endpoints attain the minimum among the actual geometrically
defined endpoint-critical polynomials, in every dimension parameter >=2. -/
theorem geometric_balanced_endpoint_minimum {k : ℕ} (hk : 2 ≤ k) :
    endpointCriticalMinimum k = geometricEndpointArc (k / 2) ((k + 1) / 2) := by
  rw [endpointCriticalMinimum_eq_canonicalThreshold hk, geometricEndpointArc_eq_canonicalArc]
  rfl

theorem geometric_balanced_endpoint_le {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k) :
    endpointCriticalMinimum k ≤ geometricEndpointArc p q := by
  rw [endpointCriticalMinimum_eq_canonicalThreshold (by omega), geometricEndpointArc_eq_canonicalArc]
  exact Analytic.canonical_balanced_le hp hq hsum

theorem geometric_unbalanced_endpoint_lt {k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k)
    (hunbalanced : min p q < k / 2) :
    endpointCriticalMinimum k < geometricEndpointArc p q := by
  rw [endpointCriticalMinimum_eq_canonicalThreshold (by omega), geometricEndpointArc_eq_canonicalArc]
  exact Analytic.canonical_unbalanced_lt_unordered hp hq hsum hunbalanced

/-- The minimum over actual endpoint-critical polynomials strictly
decreases with dimension. Its neighborliness consequence is proved in
`GlobalNeighborliness`. -/
theorem geometric_endpoint_minimum_decreases {k : ℕ} (hk : 2 ≤ k) :
    endpointCriticalMinimum (k + 1) < endpointCriticalMinimum k := by
  rw [endpointCriticalMinimum_eq_canonicalThreshold (by omega),
    endpointCriticalMinimum_eq_canonicalThreshold hk]
  exact Analytic.canonical_threshold_decreases hk

/-- The global geometric identification, stated as an ordinary proposition
and proved by `Geometry.neighborlinessMinimumReduction` in
`GlobalNeighborliness`. -/
def NeighborlinessMinimumReduction : Prop :=
  ∀ k : ℕ, 2 ≤ k → Geometry.neighborlinessThreshold k = endpointCriticalMinimum k

/-- A modular consequence of the endpoint-minimum reduction. The premise
is discharged by `Geometry.neighborlinessMinimumReduction`, and the final
unconditional statement appears in `GlobalNeighborliness`. -/
theorem neighborliness_threshold_decreases_of_reduction
    (hBLN : NeighborlinessMinimumReduction) {k : ℕ} (hk : 2 ≤ k) :
    Geometry.neighborlinessThreshold (k + 1) < Geometry.neighborlinessThreshold k := by
  rw [hBLN (k + 1) (by omega), hBLN k hk]
  exact geometric_endpoint_minimum_decreases hk

end

end BLN.Trigonometric
