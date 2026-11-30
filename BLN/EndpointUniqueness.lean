import BLN.TrigonometricPolynomialization
import BLN.PolynomialMultiplicity
import BLN.EndpointMultiplicity

/-!
# Uniqueness of the normalized two-endpoint interpolant

A zero-constant raked polynomial has at most `2k-1` zeros with
multiplicity on an open semicircle unless it is identically zero.
Here the two-point instance is proved from an explicit polynomial
coordinate, standard analytic orders, and polynomial root multiplicity.
It identifies the constructed endpoint polynomial with every normalized
raked interpolant satisfying the required endpoint conditions.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric PolynomialMultiplicity
open scoped Topology BigOperators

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

/-- Two zeros on one open semicircle cannot have total order exceeding
the polynomial degree of a nonzero zero-constant raked polynomial. -/
theorem rakedPolynomial_eq_zero_of_two_orders {k m n : ℕ}
    (a b : Fin k → ℝ) {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (hm : (m : ℕ∞) ≤ (rakedPolynomial_analyticAt 0 a b 0).order)
    (hn : (n : ℕ∞) ≤ (rakedPolynomial_analyticAt 0 a b L).order)
    (hdegree : 2 * k - 1 < m + n) :
    ∀ t : ℝ, rakedPolynomial 0 a b t = 0 := by
  let c := L / 2
  let carrier : ℝ → ℝ := fun t => cos (t - c) ^ (2 * k - 1)
  let φ : ℝ → ℝ := fun t => tan (t - c)
  have hmem0 : 0 - c ∈ Ioo (-(π / 2)) (π / 2) := by
    dsimp [c]
    constructor <;> linarith [pi_pos]
  have hmemL : L - c ∈ Ioo (-(π / 2)) (π / 2) := by
    dsimp [c]
    constructor <;> linarith [pi_pos]
  have hc0 : cos (0 - c) ≠ 0 := ne_of_gt (cos_pos_of_mem_Ioo hmem0)
  have hcL : cos (L - c) ≠ 0 := ne_of_gt (cos_pos_of_mem_Ioo hmemL)
  have hφ : φ 0 ≠ φ L := ne_of_lt (strictMonoOn_tan hmem0 hmemL (by linarith))
  obtain ⟨P, hPdeg, hPeval⟩ := rakedPolynomial_tangent_representation c a b
  have hrep (z : ℝ) (hz : cos (z - c) ≠ 0) :
      rakedPolynomial 0 a b =ᶠ[𝓝 z] fun t => carrier t * P.eval (φ t) := by
    have hcont : ContinuousAt (fun u : ℝ => cos (u - c)) z :=
      (continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
    have hev := hcont.eventually_ne hz
    filter_upwards [hev] with t ht
    exact hPeval t ht
  have hPzero : P = 0 := polynomial_eq_zero_of_two_local_orders
    (rakedPolynomial_analyticAt 0 a b 0) (rakedPolynomial_analyticAt 0 a b L)
    ((shifted_cos_analyticAt c 0).pow _) ((shifted_cos_analyticAt c L).pow _)
    (pow_ne_zero _ hc0) (pow_ne_zero _ hcL)
    (shifted_tan_analyticAt c 0 hc0) (shifted_tan_analyticAt c L hcL)
    (shifted_tan_deriv_ne_zero c 0 hc0) (shifted_tan_deriv_ne_zero c L hcL)
    (hrep 0 hc0) (hrep L hcL) hφ hm hn (hPdeg.trans_lt hdegree)
  have hloc : rakedPolynomial 0 a b =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [hrep 0 hc0] with t ht
    simpa only [hPzero, Polynomial.eval_zero, mul_zero] using ht
  have hglobal : rakedPolynomial 0 a b = (fun _ => 0) :=
    AnalyticOnNhd.eq_of_eventuallyEq
      (fun t _ => rakedPolynomial_analyticAt 0 a b t)
      (fun _ _ => analyticAt_const) hloc
  intro t
  exact congrFun hglobal t

theorem rakedPolynomial_sub_same_constant {k : ℕ} (c : ℝ)
    (a b a' b' : Fin k → ℝ) :
    (rakedPolynomial c a b - rakedPolynomial c a' b') =
      rakedPolynomial 0 (fun j => a j - a' j) (fun j => b j - b' j) := by
  funext t
  simp only [Pi.sub_apply, rakedPolynomial, zero_add]
  rw [show c + (∑ j, (a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
      b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * t))) -
      (c + (∑ j, (a' j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
      b' j * sin (((2 * j.val + 1 : ℕ) : ℝ) * t)))) =
      (∑ j, (a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
      b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * t))) -
      (∑ j, (a' j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
      b' j * sin (((2 * j.val + 1 : ℕ) : ℝ) * t))) by ring]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The two-endpoint Hermite conditions determine a normalized raked
polynomial uniquely. Orders are lower bounds, so this also excludes
interpolants with any extra endpoint vanishing. -/
theorem rakedPolynomial_eq_of_endpoint_orders {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (a b a' b' : Fin (p + q) → ℝ)
    {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (ha0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order)
    (haL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order)
    (hb0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a' b' 0).order)
    (hbL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a' b' L).order) :
    rakedPolynomial 1 a b = rakedPolynomial 1 a' b' := by
  have hd := rakedPolynomial_sub_same_constant 1 a b a' b'
  have h0 := nat_le_order_sub (rakedPolynomial_analyticAt 1 a b 0)
    (rakedPolynomial_analyticAt 1 a' b' 0) ha0 hb0
  have hL' := nat_le_order_sub (rakedPolynomial_analyticAt 1 a b L)
    (rakedPolynomial_analyticAt 1 a' b' L) haL hbL
  have he0 := ((rakedPolynomial_analyticAt 1 a b 0).sub
    (rakedPolynomial_analyticAt 1 a' b' 0)).order_congr
      (Eventually.of_forall fun t => congrFun hd t)
  have heL := ((rakedPolynomial_analyticAt 1 a b L).sub
    (rakedPolynomial_analyticAt 1 a' b' L)).order_congr
      (Eventually.of_forall fun t => congrFun hd t)
  have hz := rakedPolynomial_eq_zero_of_two_orders
    (fun j => a j - a' j) (fun j => b j - b' j) hL hLpi
    (h0.trans_eq he0.symm) (hL'.trans_eq heL.symm) (by omega)
  funext t
  have hdt := congrFun hd t
  simpa only [Pi.sub_apply, hz t, sub_eq_zero] using hdt

end

end BLN.Geometry

namespace BLN.Trigonometric

noncomputable section

open Real Set Filter
open scoped Topology

/-- The integral construction is the unique constant-one raked Hermite
interpolant with endpoint orders at least `2p` and `2q`. The phase is
constrained by its concrete integral equation. -/
theorem rakedPolynomial_eq_endpointPolynomial {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (a b : Fin (p + q) → ℝ)
    {L s : ℝ} (hL : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0)
    (ha0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order)
    (haL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order) :
    Geometry.rakedPolynomial 1 a b = endpointPolynomial p q L s := by
  obtain ⟨a', b', hab⟩ := endpointPolynomial_raked_representation hp hq hL hLpi hs hphase
  have he0 := (endpointPolynomial_analyticAt hp hq L s 0).order_congr
    (Eventually.of_forall hab)
  have heL := (endpointPolynomial_analyticAt hp hq L s L).order_congr
    (Eventually.of_forall hab)
  have hb0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a' b' 0).order := by
    rw [he0, endpointPolynomial_order_zero hp hq hL hLpi hs]
  have hbL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a' b' L).order := by
    rw [heL, endpointPolynomial_order_length hp hq hL hLpi hs hphase]
  exact (Geometry.rakedPolynomial_eq_of_endpoint_orders hp hq a b a' b'
    hL hLpi ha0 haL hb0 hbL).trans (funext hab).symm

/-- Canonical form of endpoint interpolation uniqueness: the only
assumptions are the ordinary semicircle and positive-multiplicity
conditions and the interpolant's two endpoint order bounds. -/
theorem rakedPolynomial_eq_canonicalEndpointPolynomial {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (a b : Fin (p + q) → ℝ)
    {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (ha0 : (2 * p : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b 0).order)
    (haL : (2 * q : ℕ) ≤ (rakedPolynomial_analyticAt 1 a b L).order) :
    Geometry.rakedPolynomial 1 a b =
      endpointPolynomial p q L (endpointPhase p q L) := by
  have hs := endpointPhase_spec p q hL hLpi
  exact rakedPolynomial_eq_endpointPolynomial hp hq a b hL hLpi hs.1 hs.2 ha0 haL

end

end BLN.Trigonometric
