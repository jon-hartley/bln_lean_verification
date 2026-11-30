import BLN.EndpointUniqueness

/-!
# Finite zero counts on a semicircle

The tangent-polynomial representation is combined with the actual sum of
algebraic root multiplicities. This gives the arbitrary finite-configuration
zero-count statement for zero-constant raked polynomials and consequently
uniqueness of normalized Hermite interpolation. No interpolation or
zero-counting statement is assumed.
-/

namespace BLN.PolynomialMultiplicity

noncomputable section

open Polynomial Set Filter
open scoped BigOperators Topology

theorem sum_rootMultiplicities_le_natDegree (P : Polynomial ℝ) (S : Finset ℝ) :
    ∑ x ∈ S, P.rootMultiplicity x ≤ P.natDegree := by
  classical
  simp_rw [← count_roots]
  calc
    ∑ x ∈ S, P.roots.count x ≤ ∑ x ∈ S ∪ P.roots.toFinset, P.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; positivity)
    _ = P.roots.card := Multiset.sum_count_eq_card fun x hx =>
      Finset.mem_union_right S (Multiset.mem_toFinset.mpr hx)
    _ ≤ P.natDegree := card_roots' P

theorem sum_rootMultiplicities_le_natDegree_injective {ι : Type*} [Fintype ι]
    (P : Polynomial ℝ) (x : ι → ℝ) (hx : Function.Injective x) :
    ∑ i, P.rootMultiplicity (x i) ≤ P.natDegree := by
  classical
  have h := sum_rootMultiplicities_le_natDegree P (Finset.univ.image x)
  rw [Finset.sum_image (fun i _ j _ hij => hx hij)] at h
  exact h

end

end BLN.PolynomialMultiplicity

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric PolynomialMultiplicity
open scoped BigOperators Topology

private theorem shifted_cos_analyticAt (c t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => cos (u - c)) t :=
  (real_cos_analyticAt (t - c)).comp' (f := fun u : ℝ => u - c)
    (analyticAt_id.sub analyticAt_const)

private theorem shifted_tan_analyticAt (c t : ℝ) (ht : cos (t - c) ≠ 0) :
    AnalyticAt ℝ (fun u : ℝ => tan (u - c)) t := by
  simpa only [tan_eq_sin_div_cos, Pi.div_apply] using
    (shifted_sin_analyticAt c t).div (shifted_cos_analyticAt c t) ht

private theorem shifted_tan_deriv_ne_zero (c t : ℝ) (ht : cos (t - c) ≠ 0) :
    deriv (fun u : ℝ => tan (u - c)) t ≠ 0 := by
  have hd := (hasDerivAt_tan ht).comp t ((hasDerivAt_id t).sub_const c)
  have hd' : deriv (fun u : ℝ => tan (u - c)) t = 1 / cos (t - c) ^ 2 := by
    simpa only [Function.comp_def, mul_one] using hd.deriv
  rw [hd']
  exact one_div_ne_zero (pow_ne_zero 2 ht)

private theorem rakedTangentPolynomial_local_representation {k : ℕ}
    (a b : Fin k → ℝ) (c z : ℝ) (hz : cos (z - c) ≠ 0) :
    rakedPolynomial 0 a b =ᶠ[𝓝 z] fun t => cos (t - c) ^ (2 * k - 1) *
      (rakedTangentPolynomial c a b).eval (tan (t - c)) := by
  have hcont : ContinuousAt (fun u : ℝ => cos (u - c)) z :=
    (continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
  filter_upwards [hcont.eventually_ne hz] with t ht
  exact rakedTangentPolynomial_eval c a b t ht

theorem rakedPolynomial_eq_zero_of_tangentPolynomial_eq_zero {k : ℕ}
    (a b : Fin k → ℝ) (c : ℝ) (hP : rakedTangentPolynomial c a b = 0) :
    rakedPolynomial 0 a b = 0 := by
  have hloc : rakedPolynomial 0 a b =ᶠ[𝓝 c] (fun _ => 0) := by
    have hc : cos (c - c) ≠ 0 := by simp
    filter_upwards [rakedTangentPolynomial_local_representation a b c c hc] with t ht
    simpa only [hP, Polynomial.eval_zero, mul_zero] using ht
  exact AnalyticOnNhd.eq_of_eventuallyEq
    (fun t _ => rakedPolynomial_analyticAt 0 a b t)
    (fun _ _ => analyticAt_const) hloc

/-- The sum of prescribed finite lower multiplicities on one open
semicircle is at most `2k-1` for a nonzero zero-constant raked polynomial. -/
theorem rakedPolynomial_sum_orders_le {ι : Type*} [Fintype ι] {k : ℕ}
    (a b : Fin k → ℝ) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 0 a b (x i)).order)
    (hnonzero : rakedPolynomial 0 a b ≠ 0) :
    ∑ i, m i ≤ 2 * k - 1 := by
  classical
  let P := rakedTangentPolynomial c a b
  have hP : P ≠ 0 := fun h => hnonzero
    (rakedPolynomial_eq_zero_of_tangentPolynomial_eq_zero a b c h)
  have hφ : Function.Injective (fun i => tan (x i - c)) := by
    intro i j hij
    apply hx
    have he := strictMonoOn_tan.injOn (hchart i) (hchart j) hij
    linarith
  have hi (i : ι) : m i ≤ P.rootMultiplicity (tan (x i - c)) := by
    have hc : cos (x i - c) ≠ 0 := ne_of_gt (cos_pos_of_mem_Ioo (hchart i))
    have he := order_eq_rootMultiplicity_of_local_representation hP
      (rakedPolynomial_analyticAt 0 a b (x i))
      ((shifted_cos_analyticAt c (x i)).pow (2 * k - 1))
      (pow_ne_zero _ hc) (shifted_tan_analyticAt c (x i) hc)
      (shifted_tan_deriv_ne_zero c (x i) hc)
      (rakedTangentPolynomial_local_representation a b c (x i) hc)
    have hm := (horder i).trans_eq he
    exact_mod_cast hm
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans
    ((sum_rootMultiplicities_le_natDegree_injective P _ hφ).trans
      (rakedTangentPolynomial_natDegree c a b))

/-- Vanishing conditions exceeding the zero-constant degree force global
vanishing, for any finite configuration in an open semicircle. -/
theorem rakedPolynomial_eq_zero_of_orders {ι : Type*} [Fintype ι] {k : ℕ}
    (a b : Fin k → ℝ) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 0 a b (x i)).order)
    (hdegree : 2 * k - 1 < ∑ i, m i) :
    rakedPolynomial 0 a b = 0 := by
  by_contra hn
  exact (not_lt_of_ge (rakedPolynomial_sum_orders_le a b x m c hx hchart horder hn)) hdegree

/-- Uniqueness for arbitrary prescribed multiplicities of total `2k`
on a common open semicircle. The constant term may be any fixed value. -/
theorem rakedPolynomial_eq_of_orders {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b a' b' : Fin k → ℝ) (constant : ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k)
    (ha : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a b (x i)).order)
    (hb : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a' b' (x i)).order) :
    rakedPolynomial constant a b = rakedPolynomial constant a' b' := by
  have hd := rakedPolynomial_sub_same_constant constant a b a' b'
  have hord (i : ι) : (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 0 (fun j => a j - a' j)
        (fun j => b j - b' j) (x i)).order := by
    have hi := nat_le_order_sub (rakedPolynomial_analyticAt constant a b (x i))
      (rakedPolynomial_analyticAt constant a' b' (x i)) (ha i) (hb i)
    have he := ((rakedPolynomial_analyticAt constant a b (x i)).sub
      (rakedPolynomial_analyticAt constant a' b' (x i))).order_congr
        (Eventually.of_forall fun t => congrFun hd t)
    exact hi.trans_eq he.symm
  have hz := rakedPolynomial_eq_zero_of_orders (fun j => a j - a' j)
    (fun j => b j - b' j) x m c hx hchart hord (by omega)
  exact sub_eq_zero.mp (hd.trans hz)

end

end BLN.Geometry
