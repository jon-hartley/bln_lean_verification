import BLN.TrigonometricHarmonics
import BLN.TrigonometricInterpolation
import BLN.TrigonometricIntegrals
import BLN.RakedFaces

/-!
# The actual normalized endpoint polynomial

This file joins the constructed trigonometric primitive to the actual
coordinates of the symmetric moment curve. Its normalization has constant
coefficient one, proved from the half-turn identity. The support criterion
below concerns the concrete affine halfspace of the concrete convex hull.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set

/-- The unique phase of the concrete signed integral on an admissible arc.
The value outside `(0, pi)` is only a total-function convention. -/
def endpointPhase (p q : ℕ) (L : ℝ) : ℝ :=
  if h : 0 < L ∧ L < π then Classical.choose (phase_exists_unique p q h.1 h.2).exists
  else 0

theorem endpointPhase_spec (p q : ℕ) {L : ℝ} (hL : 0 < L) (hLpi : L < π) :
    endpointPhase p q L ∈ Ioo 0 L ∧ phaseIntegral p q L (endpointPhase p q L) = 0 := by
  unfold endpointPhase
  rw [dif_pos ⟨hL, hLpi⟩]
  exact Classical.choose_spec (phase_exists_unique p q hL hLpi).exists

/-- The normalized polynomial is defined by the actual trigonometric integral. -/
def endpointPolynomial (p q : ℕ) (L s t : ℝ) : ℝ :=
  2 * trigPrimitive p q L s t / trigOuter p q L s

theorem endpointPolynomial_raked_representation {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L s : ℝ}
    (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    ∃ a b : Fin (p + q) → ℝ,
      ∀ t, endpointPolynomial p q L s t = Geometry.rakedPolynomial 1 a b t := by
  obtain ⟨c, a, b, hab⟩ := trigPrimitive_raked_representation hp hq L s
  have ho : 0 < trigOuter p q L s := trigOuter_pos hL hLpi hs
  have hz : Geometry.rakedPolynomial c a b 0 = 0 := by
    rw [← hab, trigPrimitive_zero]
  have hc : 2 * c = trigOuter p q L s := by
    have hh := Geometry.rakedPolynomial_add_pi c a b 0
    rw [zero_add, hz, sub_zero, ← hab, trigPrimitive_pi hq hphase] at hh
    exact hh.symm
  let scale : ℝ := 2 / trigOuter p q L s
  have hscale : scale * c = 1 := by
    dsimp [scale]
    rw [div_mul_eq_mul_div, hc, div_self ho.ne']
  refine ⟨scale • a, scale • b, ?_⟩
  intro t
  rw [← hscale, Geometry.rakedPolynomial_smul]
  rw [endpointPolynomial, hab]
  dsimp [scale]
  ring

theorem endpointPolynomial_zero (p q : ℕ) (L s : ℝ) :
    endpointPolynomial p q L s 0 = 0 := by
  simp [endpointPolynomial, trigPrimitive_zero]

theorem endpointPolynomial_length {p q : ℕ} (hq : 1 ≤ q) {L s : ℝ}
    (hphase : phaseIntegral p q L s = 0) : endpointPolynomial p q L s L = 0 := by
  simp [endpointPolynomial, trigPrimitive_length hq, hphase]

theorem endpointPolynomial_nonneg_iff {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    (∀ t, 0 ≤ endpointPolynomial p q L s t) ↔
      trigInner p q L s ≤ trigOuter p q L s := by
  have ho : 0 < trigOuter p q L s := trigOuter_pos hL hLpi hs
  have he : (∀ t, 0 ≤ endpointPolynomial p q L s t) ↔
      (∀ t, 0 ≤ trigPrimitive p q L s t) := by
    constructor
    · intro h t
      have hh := (le_div_iff₀ ho).mp (h t)
      simp only [zero_mul] at hh
      linarith
    · intro h t
      exact div_nonneg (mul_nonneg (by norm_num) (h t)) ho.le
  rw [he]
  exact trigPrimitive_nonneg_iff hp hq hL hLpi hs hphase

/-- A concrete affine supporting halfspace, with both endpoints on its
boundary, follows from the actual trigonometric sign condition. -/
theorem endpointPolynomial_supports_orbitope {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L s : ℝ}
    (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0)
    (hsafe : trigInner p q L s ≤ trigOuter p q L s) :
    ∃ a b : Fin (p + q) → ℝ,
      (∀ t, endpointPolynomial p q L s t = Geometry.rakedPolynomial 1 a b t) ∧
      Geometry.orbitope (p + q) ⊆ Geometry.supportingHalfspace 1 a b ∧
      IsExposed ℝ (Geometry.orbitope (p + q)) (Geometry.orbitopeFace 1 a b) ∧
      Geometry.symmetricMomentCurve (p + q) 0 ∈ Geometry.orbitopeFace 1 a b ∧
      Geometry.symmetricMomentCurve (p + q) L ∈ Geometry.orbitopeFace 1 a b := by
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp hq hL hLpi hs hphase
  have hn : ∀ t, 0 ≤ Geometry.rakedPolynomial 1 a b t := by
    intro t
    rw [← hab]
    exact (endpointPolynomial_nonneg_iff hp hq hL hLpi hs hphase).mpr hsafe t
  refine ⟨a, b, hab, (Geometry.nonnegative_iff_orbitope_subset 1 a b).mp hn,
    Geometry.orbitopeFace_isExposed 1 a b hn, ?_, ?_⟩
  · rw [Geometry.curve_mem_orbitopeFace_iff, ← hab, endpointPolynomial_zero]
  · rw [Geometry.curve_mem_orbitopeFace_iff, ← hab, endpointPolynomial_length hq hphase]

/-- The sign criterion is now a theorem about the actual normalized
trigonometric polynomial, with the concrete analytic obstruction. -/
theorem endpointPolynomial_nonneg_iff_obstruction {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L s : ℝ}
    (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    (∀ t, 0 ≤ endpointPolynomial p q L s t) ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) ≤ 1 := by
  rw [endpointPolynomial_nonneg_iff hp (hp.trans hpq) hL hLpi hs hphase]
  exact trigInner_le_trigOuter_iff hp hpq hL hLpi hs hphase

theorem endpointPolynomial_eq_zero_iff {p q : ℕ} {L s t : ℝ}
    (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    endpointPolynomial p q L s t = 0 ↔ trigPrimitive p q L s t = 0 := by
  have ho := (trigOuter_pos (p := p) (q := q) hL hLpi hs).ne'
  simp [endpointPolynomial, div_eq_zero_iff, ho]

/-- Criticality uses global nonnegativity and an actual additional zero in
the opposite arc. It is not defined by an analytic equation. -/
def EndpointCritical (p q : ℕ) (L : ℝ) : Prop :=
  0 < L ∧ L < π ∧
    (∀ t, 0 ≤ endpointPolynomial p q L (endpointPhase p q L) t) ∧
    ∃ t ∈ Ioo π (π + L), endpointPolynomial p q L (endpointPhase p q L) t = 0

/-- The genuine polynomial criticality condition is equivalent to the
analytic obstruction equation. The phase and all integral identities
are discharged inside this theorem. -/
theorem endpointCritical_iff_obstruction {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ} :
    EndpointCritical p q L ↔
      0 < L ∧ L < π ∧ Analytic.obstruction (p + q) (q - p) (-cos L) = 1 := by
  unfold EndpointCritical
  constructor
  · rintro ⟨hL, hLpi, hn, t, ht, hz⟩
    have hs := endpointPhase_spec p q hL hLpi
    have ho := trigOuter_pos (p := p) (q := q) hL hLpi hs.1
    have hgn : ∀ u, 0 ≤ trigPrimitive p q L (endpointPhase p q L) u := by
      intro u
      have hh := (le_div_iff₀ ho).mp (hn u)
      simp only [zero_mul] at hh
      linarith
    have hgz := (endpointPolynomial_eq_zero_iff hL hLpi hs.1).mp hz
    have heq := (trigPrimitive_critical_iff hp (hp.trans hpq) hL hLpi hs.1 hs.2).mp
      ⟨hgn, t, ht, hgz⟩
    exact ⟨hL, hLpi, (trigInner_eq_trigOuter_iff hp hpq hL hLpi hs.1 hs.2).mp heq⟩
  · rintro ⟨hL, hLpi, hF⟩
    have hs := endpointPhase_spec p q hL hLpi
    have heq := (trigInner_eq_trigOuter_iff hp hpq hL hLpi hs.1 hs.2).mpr hF
    obtain ⟨hgn, t, ht, hz⟩ :=
      (trigPrimitive_critical_iff hp (hp.trans hpq) hL hLpi hs.1 hs.2).mpr heq
    refine ⟨hL, hLpi, ?_, t, ht, ?_⟩
    · exact (endpointPolynomial_nonneg_iff_obstruction hp hpq hL hLpi hs.1 hs.2).mpr hF.le
    · exact (endpointPolynomial_eq_zero_iff hL hLpi hs.1).mpr hz

/-- At a critical arc there is an actual proper exposed face containing
both endpoint curve points and a curve point in the opposite arc. -/
theorem endpointCritical_exposed_face {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ} (hcrit : EndpointCritical p q L) :
    ∃ (a b : Fin (p + q) → ℝ) (t : ℝ), t ∈ Ioo π (π + L) ∧
      IsExposed ℝ (Geometry.orbitope (p + q)) (Geometry.orbitopeFace 1 a b) ∧
      Geometry.orbitopeFace 1 a b ≠ Geometry.orbitope (p + q) ∧
      Geometry.symmetricMomentCurve (p + q) 0 ∈ Geometry.orbitopeFace 1 a b ∧
      Geometry.symmetricMomentCurve (p + q) L ∈ Geometry.orbitopeFace 1 a b ∧
      Geometry.symmetricMomentCurve (p + q) t ∈ Geometry.orbitopeFace 1 a b := by
  obtain ⟨hL, hLpi, hn, t, ht, hz⟩ := hcrit
  have hs := endpointPhase_spec p q hL hLpi
  have hsafe := (endpointPolynomial_nonneg_iff hp (hp.trans hpq) hL hLpi hs.1 hs.2).mp hn
  obtain ⟨a, b, hab, _, hex, h0, hlen⟩ :=
    endpointPolynomial_supports_orbitope hp (hp.trans hpq) hL hLpi hs.1 hs.2 hsafe
  refine ⟨a, b, t, ht, hex, Geometry.normalized_orbitopeFace_ne_orbitope a b, h0, hlen, ?_⟩
  rw [Geometry.curve_mem_orbitopeFace_iff, ← hab]
  exact hz

end

end BLN.Trigonometric
