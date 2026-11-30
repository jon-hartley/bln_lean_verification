import BLN.OneNodeInterpolation
import BLN.GeometricEndpointConclusions
import BLN.EndpointFaces

/-!
# The two-node base below the actual endpoint minimum

Strict monotonicity of the proved analytic obstruction makes every
endpoint split safe below its genuine critical length. The integral
construction, endpoint reflection, coefficient translation, and proved
Hermite uniqueness transfer this to any two-node normalized interpolant.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set

theorem trigInner_reflection {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hphase : phaseIntegral p q L s = 0) :
    trigInner q p L (L - s) = trigInner p q L s := by
  have he := trigPrimitive_reflection_of_phase hp hq hphase s
  rw [trigPrimitive_phase hp, trigPrimitive_phase hq] at he
  exact he

theorem obstruction_lt_one_of_arc_lt_canonical {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ} (hL : 0 < L)
    (hless : L < Analytic.canonicalArc p q) :
    Analytic.obstruction (p + q) (q - p) (-cos L) < 1 := by
  have hcrit := Analytic.canonicalArc_critical hp hpq
  have hLpi := hless.trans hcrit.2.1
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hL.le hcrit.2.1.le hless
  have hh := Analytic.obstruction_strictMono (k := p + q) (h := q - p)
    (by omega) (by omega) (Analytic.arc_parameter_mem hL hLpi)
    (Analytic.arc_parameter_mem hcrit.1 hcrit.2.1)
    (by linarith : -cos L < -cos (Analytic.canonicalArc p q))
  rwa [hcrit.2.2] at hh

/-- Safety below the actual critical arc holds for either endpoint order. -/
theorem trigInner_lt_trigOuter_of_arc_lt_canonical {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L)
    (hless : L < Analytic.canonicalArc p q) :
    trigInner p q L (endpointPhase p q L) < trigOuter p q L (endpointPhase p q L) := by
  have hLpi := hless.trans (Analytic.canonicalArc_lt_pi hp hq)
  by_cases hpq : p ≤ q
  · have hs := endpointPhase_spec p q hL hLpi
    exact (trigInner_lt_trigOuter_iff hp hpq hL hLpi hs.1 hs.2).mpr
      (obstruction_lt_one_of_arc_lt_canonical hp hpq hL hless)
  · have hqp : q ≤ p := by omega
    have hless' : L < Analytic.canonicalArc q p := by
      rwa [Analytic.canonicalArc_symm q p]
    have hs' := endpointPhase_spec q p hL hLpi
    have hh := (trigInner_lt_trigOuter_iff hq hqp hL hLpi hs'.1 hs'.2).mpr
      (obstruction_lt_one_of_arc_lt_canonical hq hqp hL hless')
    have hs := endpointPhase_spec p q hL hLpi
    rw [endpointPhase_reflection p q hL hLpi,
      trigInner_reflection hp hq hs.2, trigOuter_reflection hp hq hs.2] at hh
    exact hh

theorem canonicalEndpoint_nonnegative_and_zeros_of_below_minimum {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L)
    (hless : L < endpointCriticalMinimum (p + q)) :
    (∀ t, 0 ≤ endpointPolynomial p q L (endpointPhase p q L) t) ∧
      (∀ t, endpointPolynomial p q L (endpointPhase p q L) t = 0 ↔
        Geometry.symmetricMomentCurve (p + q) t = Geometry.symmetricMomentCurve (p + q) 0 ∨
        Geometry.symmetricMomentCurve (p + q) t = Geometry.symmetricMomentCurve (p + q) L) := by
  have hmin := geometric_balanced_endpoint_le hp hq (k := p + q) rfl
  rw [geometricEndpointArc_eq_canonicalArc] at hmin
  have hlt := hless.trans_le hmin
  have hLpi := hlt.trans (Analytic.canonicalArc_lt_pi hp hq)
  have hs := endpointPhase_spec p q hL hLpi
  have hmass := trigInner_lt_trigOuter_of_arc_lt_canonical hp hq hL hlt
  refine ⟨(endpointPolynomial_nonneg_iff hp hq hL hLpi hs.1 hs.2).mpr hmass.le, ?_⟩
  intro t
  rw [endpointPolynomial_zero_curve_iff hp hq hL hLpi hs.1 hs.2 hmass.le]
  simp only [ne_of_lt hmass, false_and, or_false]

end

end BLN.Trigonometric

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric
open scoped BigOperators Topology

private theorem translated_raked_order {k : ℕ} (constant : ℝ) (a b A B : Fin k → ℝ)
    (z t : ℝ) (he : ∀ u, rakedPolynomial constant A B u = rakedPolynomial constant a b (u - z)) :
    (rakedPolynomial_analyticAt constant A B t).order =
      (rakedPolynomial_analyticAt constant a b (t - z)).order := by
  have hf := rakedPolynomial_analyticAt constant a b (t - z)
  have hφ : AnalyticAt ℝ (fun u : ℝ => u - z) t := analyticAt_id.sub analyticAt_const
  have hd : deriv (fun u : ℝ => u - z) t ≠ 0 := by
    have hd' : deriv (fun u : ℝ => u - z) t = 1 := by
      simpa only [id_eq] using ((hasDerivAt_id t).sub_const z).deriv
    rw [hd']
    exact one_ne_zero
  have hc := PolynomialMultiplicity.order_comp_of_deriv_ne_zero
    (φ := fun u : ℝ => u - z) hf hφ hd
  have heq := (hf.comp (f := fun u : ℝ => u - z) hφ).order_congr
    (Eventually.of_forall fun u => (he u).symm)
  exact heq.trans hc

/-- A globally nonnegative two-node interpolant exists at arbitrary
translated endpoints below the actual endpoint-critical minimum. -/
theorem exists_twoNode_interpolant {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u v : ℝ) (huv : u < v)
    (hless : v - u < endpointCriticalMinimum (p + q)) :
    ∃ a b : Fin (p + q) → ℝ,
      (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      ((2 * p : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b u).order ∧
      ((2 * q : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b v).order ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve (p + q) t = symmetricMomentCurve (p + q) u ∨
        symmetricMomentCurve (p + q) t = symmetricMomentCurve (p + q) v) := by
  let L := v - u
  have hL : 0 < L := sub_pos.mpr huv
  have hmin := geometric_balanced_endpoint_le hp hq (k := p + q) rfl
  rw [geometricEndpointArc_eq_canonicalArc] at hmin
  have hLpi : L < π := (hless.trans_le hmin).trans (Analytic.canonicalArc_lt_pi hp hq)
  have hs := endpointPhase_spec p q hL hLpi
  obtain ⟨a, b, hab⟩ := endpointPolynomial_raked_representation hp hq hL hLpi hs.1 hs.2
  have hsafe := canonicalEndpoint_nonnegative_and_zeros_of_below_minimum hp hq hL hless
  have he0 := (endpointPolynomial_analyticAt hp hq L (endpointPhase p q L) 0).order_congr
    (Eventually.of_forall hab)
  have heL := (endpointPolynomial_analyticAt hp hq L (endpointPhase p q L) L).order_congr
    (Eventually.of_forall hab)
  have ho0 : (rakedPolynomial_analyticAt 1 a b 0).order = ((2 * p : ℕ) : ℕ∞) :=
    he0.trans (endpointPolynomial_order_zero hp hq hL hLpi hs.1)
  have hoL : (rakedPolynomial_analyticAt 1 a b L).order = ((2 * q : ℕ) : ℕ∞) :=
    heL.trans (endpointPolynomial_order_length hp hq hL hLpi hs.1 hs.2)
  let A : Fin (p + q) → ℝ := fun j => a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * u) -
    b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * u)
  let B : Fin (p + q) → ℝ := fun j => a j * sin (((2 * j.val + 1 : ℕ) : ℝ) * u) +
    b j * cos (((2 * j.val + 1 : ℕ) : ℝ) * u)
  have he (t : ℝ) : rakedPolynomial 1 A B t = rakedPolynomial 1 a b (t - u) :=
    rakedPolynomial_sub_parameter 1 a b u t
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [he, ← hab]
    exact hsafe.1 (t - u)
  · have hh := translated_raked_order 1 a b A B u u he
    have hh' : (rakedPolynomial_analyticAt 1 A B u).order =
        (rakedPolynomial_analyticAt 1 a b 0).order := by simpa only [sub_self] using hh
    exact (hh'.trans ho0).ge
  · exact ((translated_raked_order 1 a b A B u v he).trans hoL).ge
  · intro t
    rw [he, ← hab, hsafe.2]
    rw [curve_sub_eq_zero_iff (by omega) u t]
    rw [← curve_sub_eq_zero_iff (by omega) L (t - u),
      ← curve_sub_eq_zero_iff (by omega) v t]
    have heq : (t - u) - L = t - v := by dsimp [L]; ring
    rw [heq]

/-- Every normalized two-node interpolant below the endpoint minimum
has the positivity and exact zero curve set of the constructed one. -/
theorem twoNode_interpolant_nonnegative_and_zero_iff {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (u v : ℝ) (a b : Fin (p + q) → ℝ)
    (huv : u < v) (hless : v - u < endpointCriticalMinimum (p + q))
    (hu : ((2 * p : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b u).order)
    (hv : ((2 * q : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b v).order) :
    (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve (p + q) t = symmetricMomentCurve (p + q) u ∨
        symmetricMomentCurve (p + q) t = symmetricMomentCurve (p + q) v) := by
  obtain ⟨a', b', hn', hu', hv', hz'⟩ := exists_twoNode_interpolant hp hq u v huv hless
  have hmin := geometric_balanced_endpoint_le hp hq (k := p + q) rfl
  rw [geometricEndpointArc_eq_canonicalArc] at hmin
  have hLpi : v - u < π := (hless.trans_le hmin).trans (Analytic.canonicalArc_lt_pi hp hq)
  let x : Bool → ℝ := fun i => cond i v u
  let m : Bool → ℕ := fun i => cond i (2 * q) (2 * p)
  have hx : Function.Injective x := by
    intro i j he
    cases i <;> cases j
    · rfl
    · exfalso
      have hh : u = v := he
      exact huv.ne hh
    · exfalso
      have hh : v = u := he
      exact huv.ne hh.symm
    · rfl
  have hchart : ∀ i, x i - (u + v) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    intro i
    cases i <;> dsimp [x] <;> constructor <;> linarith
  have htotal : ∑ i, m i = 2 * (p + q) := by
    simp [m, Fintype.sum_bool]
    omega
  have ha : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order := by
    intro i
    cases i
    · exact hu
    · exact hv
  have hb : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a' b' (x i)).order := by
    intro i
    cases i
    · exact hu'
    · exact hv'
  have he := rakedPolynomial_eq_of_orders (by omega : 1 ≤ p + q)
    a b a' b' 1 x m ((u + v) / 2) hx hchart htotal ha hb
  rw [he]
  exact ⟨hn', hz'⟩

/-- Even-order version with an explicit ambient dimension, convenient
for the two-node case of finite-configuration induction. -/
theorem twoNode_interpolant_of_even_orders {k m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hem : Even m) (hen : Even n)
    (hsum : m + n = 2 * k) (u v : ℝ) (a b : Fin k → ℝ)
    (huv : u < v) (hless : v - u < endpointCriticalMinimum k)
    (hu : (m : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b u).order)
    (hv : (n : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b v).order) :
    (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t = symmetricMomentCurve k u ∨
        symmetricMomentCurve k t = symmetricMomentCurve k v) := by
  obtain ⟨p, rfl⟩ := hem
  obtain ⟨q, rfl⟩ := hen
  have hdim : p + q = k := by omega
  subst k
  apply twoNode_interpolant_nonnegative_and_zero_iff (by omega) (by omega) u v a b huv hless
  · simpa only [two_mul] using hu
  · simpa only [two_mul] using hv

end

end BLN.Geometry
