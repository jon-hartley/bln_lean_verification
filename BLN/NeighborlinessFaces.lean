import BLN.RakedFaces
import BLN.EndpointMultiplicity
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Supporting polynomials recovered from exposed faces

Every nonempty finite sampled polytope that is an exposed face of the
actual symmetric moment orbitope has a normalized, globally nonnegative
raked supporting polynomial. Its zero curve points are exactly the
sampled curve points, and each sampled parameter has analytic order at
least two. These are geometric converse statements, with no analytic
critical-root or global neighborliness-reduction hypothesis.
-/

namespace BLN.Geometry

noncomputable section

open Set Filter Trigonometric
open scoped Topology BigOperators

theorem curve_range_infinite {k : ℕ} (hk : 0 < k) :
    (Set.range (symmetricMomentCurve k)).Infinite := by
  have hi : Set.InjOn (symmetricMomentCurve k) (Ioo 0 Real.pi) := by
    simpa using symmetricMomentCurve_injOn_arc hk 0 Real.pi (by
      linarith [Real.pi_pos])
  exact ((Set.Ioo_infinite Real.pi_pos).image hi).mono (Set.image_subset_range _ _)

/-- No additional curve point can lie in the hull of finitely many curve
points: every curve point is already extreme in the full orbitope. -/
theorem curve_mem_samplePolytope_iff {k : ℕ} (hk : 0 < k)
    (T : Finset ℝ) (t : ℝ) :
    symmetricMomentCurve k t ∈ samplePolytope k T ↔
      symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ) := by
  constructor
  · intro ht
    have he := inter_extremePoints_subset_extremePoints_of_subset
      (𝕜 := ℝ) (samplePolytope_subset_orbitope k T) ⟨ht, curve_mem_extremePoints hk t⟩
    exact extremePoints_convexHull_subset he
  · intro ht
    exact subset_convexHull ℝ (symmetricMomentCurve k '' (T : Set ℝ)) ht

theorem samplePolytope_ne_orbitope {k : ℕ} (hk : 0 < k) (T : Finset ℝ) :
    samplePolytope k T ≠ orbitope k := by
  intro h
  have hr : Set.range (symmetricMomentCurve k) ⊆
      symmetricMomentCurve k '' (T : Set ℝ) := by
    rintro _ ⟨t, rfl⟩
    apply (curve_mem_samplePolytope_iff hk T t).mp
    rw [h]
    exact curve_mem_orbitope k t
  exact curve_range_infinite hk (((T.finite_toSet).image _).subset hr)

/-- An exposed finite sample face has a supporting polynomial whose
constant coefficient is one. Central symmetry forces the maximum of
the exposing functional to be strictly positive, making normalization
legitimate. The exact zero set is stated in terms of actual curve points
to respect periodicity of the real parametrization. -/
theorem exists_normalized_polynomial_of_samplePolytope_isExposed
    {k : ℕ} (hk : 0 < k) (T : Finset ℝ) (hT : T.Nonempty)
    (hex : IsExposed ℝ (orbitope k) (samplePolytope k T)) :
    ∃ a b : Fin k → ℝ,
      (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hw : symmetricMomentCurve k t₀ ∈ samplePolytope k T :=
    curve_mem_samplePolytope ht₀
  obtain ⟨l, hl⟩ := hex ⟨_, hw⟩
  let m : ℝ := l (symmetricMomentCurve k t₀)
  have hmax : ∀ x ∈ orbitope k, l x ≤ m := by
    have h := hw
    rw [hl] at h
    exact h.2
  have hnot : ¬orbitope k ⊆ samplePolytope k T := by
    intro h
    exact samplePolytope_ne_orbitope hk T
      (Set.Subset.antisymm (samplePolytope_subset_orbitope k T) h)
  obtain ⟨z, hzB, hzT⟩ := Set.not_subset.mp hnot
  have hzlt : l z < m := by
    apply lt_of_le_of_ne (hmax z hzB)
    intro he
    apply hzT
    rw [hl]
    exact ⟨hzB, fun y hy => (hmax y hy).trans_eq he.symm⟩
  have hneg := hmax (-z) (neg_mem_orbitope hzB)
  simp only [map_neg] at hneg
  have hm : 0 < m := by linarith
  obtain ⟨a, b, hab⟩ := exists_rakedLinear ((-(m⁻¹)) • l.toLinearMap)
  have heval (x : CurveSpace k) :
      rakedAffine 1 a b x = 1 - l x / m := by
    change 1 + rakedLinear a b x = _
    rw [← hab]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    ring
  have hpoly (t : ℝ) : rakedPolynomial 1 a b t =
      1 - l (symmetricMomentCurve k t) / m :=
    heval (symmetricMomentCurve k t)
  refine ⟨a, b, ?_, ?_⟩
  · intro t
    rw [hpoly]
    exact sub_nonneg.mpr ((div_le_one hm).mpr (hmax _ (curve_mem_orbitope k t)))
  · intro t
    rw [hpoly, ← curve_mem_samplePolytope_iff hk T t, hl]
    constructor
    · intro hz
      have hmval : l (symmetricMomentCurve k t) = m := by
        have hdiv : l (symmetricMomentCurve k t) / m = 1 := by linarith
        exact (div_eq_one_iff_eq hm.ne').mp hdiv
      exact ⟨curve_mem_orbitope k t, fun y hy => (hmax y hy).trans_eq hmval.symm⟩
    · rintro ⟨_, hsup⟩
      have htmax := hmax _ (curve_mem_orbitope k t)
      have htmin := hsup _ (curve_mem_orbitope k t₀)
      have hmval : l (symmetricMomentCurve k t) = m := by
        dsimp [m] at htmin ⊢
        exact le_antisymm htmax htmin
      rw [hmval, div_self hm.ne']
      ring

/-- For nonempty finite samples, normalized globally nonnegative raked
polynomials with the exact zero curve set characterize exposed faces. -/
theorem samplePolytope_isExposed_iff_polynomial {k : ℕ} (hk : 0 < k)
    (T : Finset ℝ) (hT : T.Nonempty) :
    IsExposed ℝ (orbitope k) (samplePolytope k T) ↔
      ∃ a b : Fin k → ℝ,
        (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
        (∀ t, rakedPolynomial 1 a b t = 0 ↔
          symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ)) := by
  constructor
  · exact exists_normalized_polynomial_of_samplePolytope_isExposed hk T hT
  · rintro ⟨a, b, hn, hz⟩
    exact samplePolytope_isExposed_of_polynomial T 1 a b hn hz

/-- A real analytic function with vanishing value and derivative has
analytic order at least two. Two analytic divided differences provide
the required local factorization even for a locally zero function. -/
theorem two_le_analytic_order_of_value_deriv_eq_zero {f : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (hz : f z = 0) (hd : deriv f z = 0) :
    (2 : ℕ∞) ≤ hf.order := by
  have hg : AnalyticAt ℝ (dslope f z) z := by
    obtain ⟨p, hp⟩ := hf
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hgz : dslope f z z = 0 := by simpa only [dslope_same] using hd
  have hH : AnalyticAt ℝ (dslope (dslope f z) z) z := by
    obtain ⟨p, hp⟩ := hg
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  apply (hf.natCast_le_order_iff (n := 2)).mpr
  refine ⟨dslope (dslope f z) z, hH, Eventually.of_forall ?_⟩
  intro t
  have h₁ := sub_smul_dslope f z t
  have h₂ := sub_smul_dslope (dslope f z) z t
  simp only [hz, hgz, sub_zero, smul_eq_mul] at h₁ h₂ ⊢
  rw [pow_two, mul_assoc, h₂, h₁]

theorem rakedPolynomial_two_le_order_of_nonneg {k : ℕ}
    (c : ℝ) (a b : Fin k → ℝ) {z : ℝ}
    (hn : ∀ t, 0 ≤ rakedPolynomial c a b t)
    (hz : rakedPolynomial c a b z = 0) :
    (2 : ℕ∞) ≤ (rakedPolynomial_analyticAt c a b z).order := by
  have hmin : IsLocalMin (rakedPolynomial c a b) z :=
    Eventually.of_forall fun t => by simpa only [hz] using hn t
  exact two_le_analytic_order_of_value_deriv_eq_zero
    (rakedPolynomial_analyticAt c a b z) hz hmin.deriv_eq_zero

/-- The supporting polynomial recovered from an actual exposed sample
face satisfies the usual double-node Hermite conditions at every sample
parameter. -/
theorem exists_nonnegative_double_node_polynomial_of_isExposed
    {k : ℕ} (hk : 0 < k) (T : Finset ℝ) (hT : T.Nonempty)
    (hex : IsExposed ℝ (orbitope k) (samplePolytope k T)) :
    ∃ a b : Fin k → ℝ,
      (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t ∈ T, (2 : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b t).order) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ)) := by
  obtain ⟨a, b, hn, hz⟩ :=
    exists_normalized_polynomial_of_samplePolytope_isExposed hk T hT hex
  refine ⟨a, b, hn, ?_, hz⟩
  intro t ht
  exact rakedPolynomial_two_le_order_of_nonneg 1 a b hn ((hz t).mpr ⟨t, ht, rfl⟩)

end
end BLN.Geometry
