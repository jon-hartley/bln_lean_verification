import BLN.EndpointUniqueness
import BLN.EndpointFaces
import BLN.GeometricEndpointConclusions

/-!
# Public bridge from Hermite interpolation to actual supporting faces

The statements here concern any normalized raked Hermite interpolant with
the prescribed endpoint orders, not only a function named after an analytic
obstruction. Existence, uniqueness, the integral normalization, and the
supporting-face criterion have all been proved in imported modules.
The global BLN neighborliness-minimum theorem remains separate.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set Filter
open scoped Topology

/-- A normalized raked Hermite interpolant, specified by its harmonic
representation and standard analytic zero-order conditions. -/
def IsEndpointInterpolant (p q : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : Fin (p + q) → ℝ,
    f = Geometry.rakedPolynomial 1 a b ∧
    (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order ∧
    (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order

theorem canonicalEndpointPolynomial_isInterpolant {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) (hLpi : L < π) :
    IsEndpointInterpolant p q L (endpointPolynomial p q L (endpointPhase p q L)) := by
  have hs := endpointPhase_spec p q hL hLpi
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp hq hL hLpi hs.1 hs.2
  refine ⟨a, b, funext hab, ?_, ?_⟩
  · have he := (endpointPolynomial_analyticAt hp hq L (endpointPhase p q L) 0).order_congr
      (Eventually.of_forall hab)
    rw [he, endpointPolynomial_order_zero hp hq hL hLpi hs.1]
  · have he := (endpointPolynomial_analyticAt hp hq L (endpointPhase p q L) L).order_congr
      (Eventually.of_forall hab)
    rw [he, endpointPolynomial_order_length hp hq hL hLpi hs.1 hs.2]

/-- The actual normalized endpoint Hermite interpolant exists uniquely. -/
theorem endpointInterpolant_exists_unique {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) (hLpi : L < π) :
    ∃! f : ℝ → ℝ, IsEndpointInterpolant p q L f := by
  refine ⟨endpointPolynomial p q L (endpointPhase p q L),
    canonicalEndpointPolynomial_isInterpolant hp hq hL hLpi, ?_⟩
  rintro f ⟨a, b, rfl, ha0, haL⟩
  exact rakedPolynomial_eq_canonicalEndpointPolynomial hp hq a b hL hLpi ha0 haL

/-- The support test for an arbitrary prescribed endpoint interpolant is
exactly the concrete obstruction inequality. All substitutions and
interpolation uniqueness are proved, not supplied as bridge hypotheses. -/
theorem hermite_support_iff_obstruction {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (a b : Fin (p + q) → ℝ)
    {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (ha0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order)
    (haL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order) :
    Geometry.orbitope (p + q) ⊆ Geometry.supportingHalfspace 1 a b ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) ≤ 1 := by
  rw [← Geometry.nonnegative_iff_orbitope_subset]
  rw [rakedPolynomial_eq_canonicalEndpointPolynomial hp (hp.trans hpq) a b hL hLpi ha0 haL]
  have hs := endpointPhase_spec p q hL hLpi
  exact endpointPolynomial_nonneg_iff_obstruction hp hpq hL hLpi hs.1 hs.2

/-- A supporting hyperplane for the prescribed Hermite interpolant touches
the actual curve in the opposite arc exactly at the obstruction root. -/
theorem hermite_critical_face_iff_obstruction {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (a b : Fin (p + q) → ℝ)
    {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (ha0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order)
    (haL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order) :
    (Geometry.orbitope (p + q) ⊆ Geometry.supportingHalfspace 1 a b ∧
      ∃ t ∈ Ioo π (π + L),
        Geometry.symmetricMomentCurve (p + q) t ∈ Geometry.orbitopeFace 1 a b) ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) = 1 := by
  rw [← Geometry.nonnegative_iff_orbitope_subset]
  simp only [Geometry.curve_mem_orbitopeFace_iff]
  rw [rakedPolynomial_eq_canonicalEndpointPolynomial hp (hp.trans hpq) a b hL hLpi ha0 haL]
  constructor
  · intro h
    exact ((endpointCritical_iff_obstruction hp hpq).mp ⟨hL, hLpi, h⟩).2.2
  · intro hF
    exact ((endpointCritical_iff_obstruction hp hpq).mpr ⟨hL, hLpi, hF⟩).2.2

end

end BLN.Trigonometric
