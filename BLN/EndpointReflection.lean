import BLN.EndpointPolynomial

/-!
# Geometric endpoint interchange by actual trigonometric reflection

The reflection `t ↦ L-t` swaps the endpoint multiplicities. Its action on
the signed phase integral, the trigonometric primitive, and the normalized
raked polynomial is proved directly. Consequently the actual polynomial
criticality condition is symmetric in the endpoint multiplicities.
No endpoint-symmetry contract or analytic minimum theorem is assumed.
-/

namespace BLN.Trigonometric

noncomputable section

open Real MeasureTheory Set

theorem trigWeight_reflection (p q : ℕ) (L t : ℝ) :
    trigWeight q p L (L - t) = trigWeight p q L t := by
  simp only [trigWeight, sub_sub_cancel]
  ring

theorem phase_integrand_reflection (p q : ℕ) (L s t : ℝ) :
    trigWeight q p L (L - t) * sin ((L - s) - (L - t)) =
      -(trigWeight p q L t * sin (s - t)) := by
  rw [trigWeight_reflection]
  have he : (L - s) - (L - t) = -(s - t) := by ring
  rw [he, sin_neg]
  ring

/-- Endpoint reflection reverses the sign of the actual phase integral. -/
theorem phaseIntegral_reflection (p q : ℕ) (L s : ℝ) :
    phaseIntegral q p L (L - s) = -phaseIntegral p q L s := by
  calc
    phaseIntegral q p L (L - s) =
        ∫ t in (0 : ℝ)..L,
          trigWeight q p L (L - t) * sin ((L - s) - (L - t)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u => trigWeight q p L u * sin ((L - s) - u)) L (a := 0) (b := L)
      simpa [phaseIntegral] using h.symm
    _ = -phaseIntegral p q L s := by
      simp_rw [phase_integrand_reflection]
      rw [intervalIntegral.integral_neg]
      rfl

/-- The unique actual phase is reflected to the phase of the swapped split. -/
theorem endpointPhase_reflection (p q : ℕ) {L : ℝ}
    (hL : 0 < L) (hLpi : L < π) :
    endpointPhase q p L = L - endpointPhase p q L := by
  have hpq := endpointPhase_spec p q hL hLpi
  have hqp := endpointPhase_spec q p hL hLpi
  apply phaseIntegral_zero_unique hL hLpi hqp.1
    (show L - endpointPhase p q L ∈ Ioo 0 L from
      ⟨by linarith [hpq.1.2], by linarith [hpq.1.1]⟩) hqp.2
  rw [phaseIntegral_reflection, hpq.2, neg_zero]

/-- Reflection reverses the derivative while swapping its endpoint powers. -/
theorem trigDerivative_reflection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) :
    trigDerivative q p L (L - s) (L - t) = -trigDerivative p q L s t := by
  rw [trigDerivative_eq_weight hp, trigDerivative_eq_weight hq]
  exact phase_integrand_reflection p q L s t

/-- The primitive reflection identity, including its exact additive constant. -/
theorem trigPrimitive_reflection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) :
    trigPrimitive q p L (L - s) (L - t) =
      trigPrimitive p q L s t - trigPrimitive p q L s L := by
  calc
    trigPrimitive q p L (L - s) (L - t) =
        ∫ u in t..L, trigDerivative q p L (L - s) (L - u) := by
      rw [intervalIntegral.integral_comp_sub_left]
      simp [trigPrimitive]
    _ = -(∫ u in t..L, trigDerivative p q L s u) := by
      simp_rw [trigDerivative_reflection hp hq]
      rw [intervalIntegral.integral_neg]
    _ = _ := by
      rw [← trigPrimitive_sub]
      ring

theorem trigPrimitive_reflection_of_phase {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hphase : phaseIntegral p q L s = 0) (t : ℝ) :
    trigPrimitive q p L (L - s) (L - t) = trigPrimitive p q L s t := by
  rw [trigPrimitive_reflection hp hq, trigPrimitive_length hq, hphase, sub_zero]

/-- The normalization is itself invariant under endpoint reflection. -/
theorem trigOuter_reflection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hphase : phaseIntegral p q L s = 0) :
    trigOuter q p L (L - s) = trigOuter p q L s := by
  have hphase' : phaseIntegral q p L (L - s) = 0 := by
    rw [phaseIntegral_reflection, hphase, neg_zero]
  have hhalf := trigPrimitive_add_pi hp hq L s (L - π)
  rw [show L - π + π = L by ring, trigPrimitive_length hq, hphase] at hhalf
  calc
    trigOuter q p L (L - s) = trigPrimitive q p L (L - s) π :=
      (trigPrimitive_pi hp hphase').symm
    _ = trigPrimitive p q L s (L - π) := by
      simpa only [sub_sub_cancel] using
        trigPrimitive_reflection_of_phase hp hq hphase (L - π)
    _ = trigPrimitive p q L s π := by linarith
    _ = trigOuter p q L s := trigPrimitive_pi hq hphase

theorem endpointPolynomial_reflection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hphase : phaseIntegral p q L s = 0) (t : ℝ) :
    endpointPolynomial q p L (L - s) (L - t) = endpointPolynomial p q L s t := by
  unfold endpointPolynomial
  rw [trigPrimitive_reflection_of_phase hp hq hphase,
    trigOuter_reflection hp hq hphase]

theorem endpointPolynomial_periodic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) : Function.Periodic (endpointPolynomial p q L s) (2 * π) := by
  intro t
  unfold endpointPolynomial
  rw [trigPrimitive_periodic hp hq L s t]

theorem canonical_endpointPolynomial_reflection {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) (hLpi : L < π) (t : ℝ) :
    endpointPolynomial q p L (endpointPhase q p L) (L - t) =
      endpointPolynomial p q L (endpointPhase p q L) t := by
  rw [endpointPhase_reflection p q hL hLpi]
  exact endpointPolynomial_reflection hp hq (endpointPhase_spec p q hL hLpi).2 t

/-- The actual nonnegativity-and-opposite-zero definition is symmetric. -/
theorem endpointCritical_swap {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L : ℝ} (hcrit : EndpointCritical p q L) : EndpointCritical q p L := by
  obtain ⟨hL, hLpi, hn, t, ht, hz⟩ := hcrit
  refine ⟨hL, hLpi, ?_, L - t + 2 * π, ?_, ?_⟩
  · intro u
    have h := canonical_endpointPolynomial_reflection hp hq hL hLpi (L - u)
    rw [sub_sub_cancel] at h
    rw [h]
    exact hn (L - u)
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [endpointPolynomial_periodic hq hp L (endpointPhase q p L) (L - t),
      canonical_endpointPolynomial_reflection hp hq hL hLpi t]
    exact hz

theorem endpointCritical_swap_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (L : ℝ) :
    EndpointCritical p q L ↔ EndpointCritical q p L :=
  ⟨endpointCritical_swap hp hq, endpointCritical_swap hq hp⟩

end
end BLN.Trigonometric
