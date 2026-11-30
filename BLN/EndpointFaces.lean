import BLN.EndpointPolynomial

/-!
# Exact faces cut out by the endpoint polynomial

The zero-set calculation is transported to actual curve points, respecting
the period of the parametrization. In the strict case the supporting face
is the segment joining the two endpoint curve points. At criticality it
is the convex hull of those endpoints and the additional opposite point.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set

theorem endpointPolynomial_zero_curve_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L s : ℝ}
    (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0)
    (hsafe : trigInner p q L s ≤ trigOuter p q L s) (t : ℝ) :
    endpointPolynomial p q L s t = 0 ↔
      Geometry.symmetricMomentCurve (p + q) t = Geometry.symmetricMomentCurve (p + q) 0 ∨
      Geometry.symmetricMomentCurve (p + q) t = Geometry.symmetricMomentCurve (p + q) L ∨
      (trigInner p q L s = trigOuter p q L s ∧
        Geometry.symmetricMomentCurve (p + q) t =
          Geometry.symmetricMomentCurve (p + q) (s + π)) := by
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp hq hL hLpi hs hphase
  have heval (u v : ℝ)
      (huv : Geometry.symmetricMomentCurve (p + q) u =
        Geometry.symmetricMomentCurve (p + q) v) :
      endpointPolynomial p q L s u = endpointPolynomial p q L s v := by
    rw [hab, hab, ← Geometry.rakedAffine_curve, ← Geometry.rakedAffine_curve, huv]
  constructor
  · intro hz
    have hper : Function.Periodic
        (fun u => (Geometry.symmetricMomentCurve (p + q) u, trigPrimitive p q L s u))
        (2 * π) := by
      intro u
      dsimp only
      rw [Geometry.periodic_symmetricMomentCurve (p + q) u,
        trigPrimitive_periodic hp hq L s u]
    obtain ⟨v, hv, hpair⟩ := hper.exists_mem_Ico₀ (by positivity : 0 < 2 * π) t
    have hcurve := congrArg Prod.fst hpair
    have hprim := congrArg Prod.snd hpair
    dsimp only at hcurve hprim
    have hvzero : trigPrimitive p q L s v = 0 := by
      rw [← hprim]
      exact (endpointPolynomial_eq_zero_iff hL hLpi hs).mp hz
    rcases (trigPrimitive_zero_period_iff hp hq hL hLpi hs hphase hsafe
      ⟨hv.1, hv.2.le⟩).mp hvzero with hv0 | hvL | hv2 | ⟨he, hvS⟩
    · exact Or.inl (hcurve.trans (congrArg _ hv0))
    · exact Or.inr (Or.inl (hcurve.trans (congrArg _ hvL)))
    · exact False.elim (ne_of_lt hv.2 hv2)
    · exact Or.inr (Or.inr ⟨he, hcurve.trans (congrArg _ hvS)⟩)
  · rintro (ht | ht | ⟨he, ht⟩)
    · rw [heval t 0 ht, endpointPolynomial_zero]
    · rw [heval t L ht, endpointPolynomial_length hq hphase]
    · rw [heval t (s + π) ht, endpointPolynomial_eq_zero_iff hL hLpi hs]
      exact (trigPrimitive_opposite_zero_iff hp hq hphase).mpr he

/-- Strict analytic safety gives an actual exposed segment of the full
orbitope, without an assumed geometric reduction theorem. -/
theorem endpoint_segment_isExposed_of_obstruction_lt {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ}
    (hL : 0 < L) (hLpi : L < π)
    (hF : Analytic.obstruction (p + q) (q - p) (-cos L) < 1) :
    IsExposed ℝ (Geometry.orbitope (p + q))
      (Geometry.samplePolytope (p + q) {0, L}) := by
  classical
  have hs := endpointPhase_spec p q hL hLpi
  have hlt := (trigInner_lt_trigOuter_iff hp hpq hL hLpi hs.1 hs.2).mpr hF
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp (hp.trans hpq)
    hL hLpi hs.1 hs.2
  apply Geometry.samplePolytope_isExposed_of_polynomial {0, L} 1 a b
  · intro t
    rw [← hab]
    exact (endpointPolynomial_nonneg_iff_obstruction hp hpq hL hLpi hs.1 hs.2).mpr hF.le t
  · intro t
    rw [← hab, endpointPolynomial_zero_curve_iff hp (hp.trans hpq) hL hLpi hs.1 hs.2 hlt.le]
    simp only [ne_of_lt hlt, false_and, or_false]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- At the obstruction root, the three zero curve points generate an
actual exposed face of the full orbitope. -/
theorem endpoint_three_point_isExposed_of_obstruction_eq {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ}
    (hL : 0 < L) (hLpi : L < π)
    (hF : Analytic.obstruction (p + q) (q - p) (-cos L) = 1) :
    IsExposed ℝ (Geometry.orbitope (p + q))
      (Geometry.samplePolytope (p + q) {0, L, endpointPhase p q L + π}) := by
  classical
  have hs := endpointPhase_spec p q hL hLpi
  have heq := (trigInner_eq_trigOuter_iff hp hpq hL hLpi hs.1 hs.2).mpr hF
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp (hp.trans hpq)
    hL hLpi hs.1 hs.2
  apply Geometry.samplePolytope_isExposed_of_polynomial {0, L, endpointPhase p q L + π} 1 a b
  · intro t
    rw [← hab]
    exact (endpointPolynomial_nonneg_iff_obstruction hp hpq hL hLpi hs.1 hs.2).mpr hF.le t
  · intro t
    rw [← hab, endpointPolynomial_zero_curve_iff hp (hp.trans hpq) hL hLpi hs.1 hs.2 heq.le]
    simp only [heq, true_and]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]

end

end BLN.Trigonometric
