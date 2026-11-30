import BLN.ReferenceConnection
import BLN.GammaBounds
import BLN.RightAngleContraction
import BLN.OuterNormalization
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Quantitative estimates for the actual centered reference

The beta constant is the actual polynomial interval integral from
`BalancedReference`. Its proved recurrence identifies it with a Gamma
quotient. Gamma log-convexity gives the needed square-root lower bound.
The centered inner integral is bounded by integrating an elementary
polynomial majorant. These facts yield quantitative bounds for the actual
centered obstruction, not for an assumed reference formula.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set

theorem centeredBeta_succ (k : ℕ) (hk : 0 < k) :
    centeredBeta (k + 1) = centeredBeta k * (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
  rw [centeredBeta_eq_betaValue (by omega), centeredBeta_eq_betaValue hk,
    BLN.Reference.betaValue_succ k hk]
  push_cast
  rfl

/-- Exact Gamma normalization of the actual centered beta integral. -/
theorem centeredBeta_mul_gamma {k : ℕ} (hk : 0 < k) :
    centeredBeta k * Real.Gamma ((k : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (k : ℝ) := by
  have hk1 : 1 ≤ k := hk
  induction k, hk1 using Nat.le_induction with
  | base =>
      have hb : centeredBeta 1 = 2 := by
        rw [centeredBeta_eq_betaValue (by norm_num)]
        norm_num [BLN.Reference.betaValue]
      rw [hb]
      norm_num only [Nat.cast_one, Real.Gamma_one, mul_one]
      have harg : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
      rw [harg, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      ring
  | succ k hk1 ih =>
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hp : 0 < (k : ℝ) + 1 / 2 := by linarith
      have hne : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
      have he : (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by ring
      rw [centeredBeta_succ k (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [he, Real.Gamma_add_one (ne_of_gt hp), Real.Gamma_add_one (ne_of_gt hkpos)]
      calc
        _ = (k : ℝ) * (centeredBeta k * Real.Gamma ((k : ℝ) + 1 / 2)) := by
          field_simp
          ring
        _ = _ := by rw [ih (by omega)]; ring

theorem centeredBeta_eq_gamma {k : ℕ} (hk : 0 < k) :
    centeredBeta k = Real.sqrt Real.pi * Real.Gamma (k : ℝ) /
      Real.Gamma ((k : ℝ) + 1 / 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact (eq_div_iff (ne_of_gt (Real.Gamma_pos_of_pos (by linarith)))).2
    (centeredBeta_mul_gamma hk)

/-- A lower bound for the actual beta integral, deduced from the proved
half-step Gamma inequality. -/
theorem centeredBeta_lower {k : ℕ} (hk : 0 < k) :
    Real.sqrt (Real.pi / (k : ℝ)) ≤ centeredBeta k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkpos
  have hΓ : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hkpos
  have hhalf := (div_le_iff₀ hΓ).1 (BLN.gamma_half_step_upper hkpos)
  rw [Real.sqrt_div Real.pi_pos.le]
  apply (div_le_iff₀ hs).2
  apply (mul_le_mul_right hΓ).1
  calc
    _ = centeredBeta k * Real.Gamma ((k : ℝ) + 1 / 2) := (centeredBeta_mul_gamma hk).symm
    _ ≤ centeredBeta k * (Real.sqrt (k : ℝ) * Real.Gamma (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hhalf (centeredBeta_pos k).le
    _ = _ := by ring

/-- The elementary polynomial majorant integrates exactly. -/
theorem insidePrimitive_upper {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 1 ≤ z) :
    insidePrimitive k z ≤ (z ^ 2 - 1) ^ k / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hc : Continuous (fun t : ℝ => (t ^ 2 - 1) ^ (k - 1)) :=
    ((continuous_id.pow 2).sub continuous_const).pow (k - 1)
  have hcx : Continuous (fun t : ℝ => t * (t ^ 2 - 1) ^ (k - 1)) := continuous_id.mul hc
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ k / (2 * (k : ℝ)))
      (x * (x ^ 2 - 1) ^ (k - 1)) x := by
    apply ((((hasDerivAt_pow 2 x).sub_const 1).pow k).div_const (2 * (k : ℝ))).congr_deriv
    norm_num
    field_simp
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_hx : x ∈ uIcc (1 : ℝ) z) => hd x) (hcx.intervalIntegrable 1 z)
  simp only [one_pow, sub_self, zero_pow (ne_of_gt hk), zero_div, sub_zero] at hftc
  unfold insidePrimitive
  rw [← hftc]
  apply intervalIntegral.integral_mono_on hz (hc.intervalIntegrable 1 z) (hcx.intervalIntegrable 1 z)
  intro x hx
  have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith [hx.1]
  have hp : 0 ≤ (x ^ 2 - 1) ^ (k - 1) := pow_nonneg hsq _
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) hp]

private theorem centered_denominator_lower {k : ℕ} (hk : 0 < k) :
    Real.sqrt (Real.pi * (k : ℝ)) ≤ (k : ℝ) * centeredBeta k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hkpos)
  have he : Real.sqrt (Real.pi * (k : ℝ)) = (k : ℝ) * Real.sqrt (Real.pi / (k : ℝ)) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp
    have hsq := congrArg (fun t : ℝ => Real.sqrt Real.pi * t) (Real.sq_sqrt hkpos.le)
    linear_combination hsq
  rw [he]
  exact mul_le_mul_of_nonneg_left (centeredBeta_lower hk) hkpos.le

/-- Uniform elementary upper bound for the actual centered obstruction. -/
theorem centered_obstruction_upper {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 0 r ≤ ((1 + r) / (1 - r)) ^ k /
      (2 * Real.sqrt (Real.pi * (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hb : 0 < centeredBeta k := centeredBeta_pos k
  have hv : 0 < 1 - r := by linarith
  have hs : 0 < Real.sqrt (Real.pi * (k : ℝ)) := Real.sqrt_pos.2 (mul_pos Real.pi_pos hkpos)
  have hz : 1 ≤ projectiveMap r 1 1 := by
    rw [centered_upper_eq_sqrt hrlo hrhi]
    apply Real.le_sqrt_of_sq_le
    norm_num only [one_pow]
    apply (le_div_iff₀ hv).2
    linarith
  have he : (projectiveMap r 1 1) ^ 2 - 1 = (1 + r) / (1 - r) := by
    rw [centered_upper_eq_sqrt hrlo hrhi, Real.sq_sqrt (div_nonneg (by norm_num) hv.le)]
    field_simp
    ring
  have hi := insidePrimitive_upper hk hz
  rw [he] at hi
  have hbase : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith) hv.le
  have hden := centered_denominator_lower hk
  rw [centered_obstruction_eq hk hrlo hrhi]
  calc
    _ ≤ (((1 + r) / (1 - r)) ^ k / (2 * (k : ℝ))) / centeredBeta k :=
      div_le_div_of_nonneg_right hi hb.le
    _ = ((1 + r) / (1 - r)) ^ k / (2 * ((k : ℝ) * centeredBeta k)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hbase _) (by positivity) (by linarith)

/-- The initial centered value has the explicit square-root upper bound. -/
theorem centered_obstruction_at_zero_upper {k : ℕ} (hk : 0 < k) :
    obstruction k 0 0 ≤ 1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) := by
  simpa only [add_zero, sub_zero, div_one, one_pow] using
    centered_obstruction_upper hk (r := 0) (by norm_num) (by norm_num)

/-- A rational logarithmic estimate controls the reference's power at
the safe point. The constants are checked using the library's explicit
bound for `log 2`. -/
theorem centered_safe_power_lt_eight {k : ℕ} (hk : 128 ≤ k) :
    (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ k < 8 := by
  have hkreal : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hv : 0 < (k : ℝ) - 1 := by linarith
  have hq : 0 < ((k : ℝ) + 1) / ((k : ℝ) - 1) := div_pos (by linarith) hv
  have hlog : Real.log (((k : ℝ) + 1) / ((k : ℝ) - 1)) ≤ 2 / ((k : ℝ) - 1) := by
    have he : ((k : ℝ) + 1) / ((k : ℝ) - 1) - 1 = 2 / ((k : ℝ) - 1) := by
      field_simp
      ring
    simpa only [he] using Real.log_le_sub_one_of_pos hq
  have hfrac : (k : ℝ) * (2 / ((k : ℝ) - 1)) ≤ 256 / 127 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).2
    linarith
  have hlog8 : (256 / 127 : ℝ) < Real.log 8 := by
    have h := Real.log_two_gt_d9
    have he : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [he, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  apply (Real.log_lt_log_iff (pow_pos hq k) (by norm_num : (0 : ℝ) < 8)).1
  rw [Real.log_pow]
  exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hlog hkpos.le) hfrac) hlog8

/-- The actual centered obstruction is below one quarter at `r=1/k`
for the full large-dimension range used by the tangent argument. -/
theorem centered_obstruction_at_safe_lt_quarter {k : ℕ} (hk : 128 ≤ k) :
    obstruction k 0 (1 / (k : ℝ)) < 1 / 4 := by
  have hkreal : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hrpos : 0 < 1 / (k : ℝ) := one_div_pos.2 hkpos
  have hrhi : 1 / (k : ℝ) < 1 := (div_lt_one hkpos).2 (by linarith)
  have hratio : (1 + 1 / (k : ℝ)) / (1 - 1 / (k : ℝ)) =
      ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
    field_simp
  have hbound := centered_obstruction_upper (k := k) (by omega)
    (r := 1 / (k : ℝ)) (by linarith) hrhi
  rw [hratio] at hbound
  have hs : 0 < Real.sqrt (Real.pi * (k : ℝ)) := Real.sqrt_pos.2 (mul_pos Real.pi_pos hkpos)
  have hs16 : 16 < Real.sqrt (Real.pi * (k : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.pi_gt_three]
  calc
    obstruction k 0 (1 / (k : ℝ)) ≤ _ := hbound
    _ < 8 / (2 * Real.sqrt (Real.pi * (k : ℝ))) :=
      div_lt_div_of_pos_right (centered_safe_power_lt_eight hk) (by positivity)
    _ < 1 / 4 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.pi * (k : ℝ)))).2
      linarith

/-- The general centered initial bound is already below one eighth from
dimension six onward. -/
theorem centered_obstruction_at_zero_lt_eighth {k : ℕ} (hk : 6 ≤ k) :
    obstruction k 0 0 < 1 / 8 := by
  have hkreal : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 4 < Real.sqrt (Real.pi * (k : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.pi_gt_three]
  apply lt_of_le_of_lt (centered_obstruction_at_zero_upper (by omega : 0 < k))
  apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.pi * (k : ℝ)))).2
  linarith

/-- The exceptional centered dimension-four value is evaluated using the
actual polynomial primitive and its exact beta normalization. -/
theorem centered_obstruction_four_at_zero :
    obstruction 4 0 0 = 1 / 2 - 9 * Real.sqrt 2 / 32 := by
  rw [centered_obstruction_eq_polynomial_reference (by norm_num : 0 < 4)
    (r := 0) (by norm_num) (by norm_num)]
  norm_num [BLN.Reference.referenceP, BLN.Reference.betaValue, Finset.sum_range_succ,
    List.range_succ, List.foldl_append]
  ring

theorem centered_obstruction_four_lt_eighth : obstruction 4 0 0 < 1 / 8 := by
  rw [centered_obstruction_four_at_zero]
  have hs : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Right-angle contraction and the centered estimates settle all splits
whose smaller endpoint multiplicity is at least two. -/
theorem rightAngle_obstruction_lt_eighth_of_two_le {p q : ℕ}
    (hp : 2 ≤ p) (hpq : p ≤ q) :
    obstruction (p + q) (q - p) 0 < 1 / 8 := by
  apply lt_of_le_of_lt (rightAngle_obstruction_le_center (by omega : 1 ≤ p) hpq)
  by_cases hp2 : p = 2
  · subst p
    exact centered_obstruction_four_lt_eighth
  · exact centered_obstruction_at_zero_lt_eighth (by omega : 6 ≤ 2 * p)

private def smallBasePolynomial (μ x : ℝ) : ℝ :=
  -μ / 7 - x ^ 3 / 3 - 4 * x ^ 5 / 15 - 8 * x ^ 7 / 105

private def smallBasePrimitive (μ x : ℝ) : ℝ :=
  smallBasePolynomial μ x * powerWeight 0 ((3 : ℝ) + 1 / 2) 0 x

private theorem smallBasePrimitive_hasDerivAt (μ x : ℝ) :
    HasDerivAt (smallBasePrimitive μ)
      ((μ - x) * powerWeight 1 ((4 : ℝ) + 1 / 2) 0 x) x := by
  have hQ : 0 < Q 0 x := Q_pos (by norm_num) (by norm_num)
  have hP : HasDerivAt (smallBasePolynomial μ)
      (-x ^ 2 - (4 / 3) * x ^ 4 - (8 / 15) * x ^ 6) x := by
    have h := (((hasDerivAt_const x (-μ / 7)).sub
      ((hasDerivAt_pow 3 x).div_const 3)).sub
      (((hasDerivAt_pow 5 x).const_mul 4).div_const 15)).sub
      (((hasDerivAt_pow 7 x).const_mul 8).div_const 105)
    apply h.congr_deriv
    norm_num
    ring
  have hw : HasDerivAt (powerWeight 0 ((3 : ℝ) + 1 / 2) 0)
      (-7 * x * powerWeight 0 ((4 : ℝ) + 1 / 2) 0 x) x := by
    apply (powerWeight_hasDerivAt_raw 0 ((3 : ℝ) + 1 / 2)
      (by norm_num) (by norm_num) x).congr_deriv
    norm_num only [powerWeight, Nat.cast_zero, zero_mul, zero_add, pow_zero,
      one_mul, sub_zero]
    ring
  have hshift : powerWeight 0 ((3 : ℝ) + 1 / 2) 0 x =
      Q 0 x * powerWeight 0 ((4 : ℝ) + 1 / 2) 0 x := by
    unfold powerWeight
    simp only [pow_zero, one_mul]
    rw [show -((3 : ℝ) + 1 / 2) = -((4 : ℝ) + 1 / 2) + 1 by ring,
      Real.rpow_add hQ, Real.rpow_one]
    ring
  apply (hP.mul hw).congr_deriv
  rw [hshift]
  unfold smallBasePolynomial powerWeight Q
  norm_num
  ring

/-- The actual moment mean in the exceptional `(p,q)=(1,3)` base case. -/
theorem smallBase_mean : mean 4 2 0 = 8 / 15 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl,
    mean_eq_polynomialMean (k := 4) (h := 1) (by norm_num) (by norm_num)
      (r := 0) (by norm_num) (by norm_num)]
  norm_num [BLN.MomentPolynomials.polynomialMean, BLN.MomentPolynomials.D]

/-- Exact evaluation of the actual unbalanced small base. The proof
integrates its explicit elementary primitive and uses the actual outer
normalization; it does not assume a finite-evaluator connection. -/
theorem smallBase_obstruction : obstruction 4 2 0 = 169857 / 1419857 := by
  have houter : outerMass 4 2 0 = 16 / 105 := by
    rw [outerMass_eq_closed (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 4 - 1)
      (r := 0) (by norm_num) (by norm_num), centeredBeta_eq_betaValue (by norm_num)]
    norm_num [BLN.MomentPolynomials.D, BLN.MomentPolynomials.risingProduct,
      BLN.MomentPolynomials.ascendingProduct, centeredScale, BLN.Reference.betaValue,
      List.range_succ, List.foldl_append]
  have hcont : Continuous (fun x : ℝ => ((8 / 15 : ℝ) - x) *
      powerWeight 1 ((4 : ℝ) + 1 / 2) 0 x) :=
    (continuous_const.sub continuous_id).mul
      (powerWeight_continuous _ _ (by norm_num) (by norm_num))
  have hinner : innerMass 4 2 0 =
      smallBasePrimitive (8 / 15) (8 / 15) - smallBasePrimitive (8 / 15) 0 := by
    simp only [innerMass, smallBase_mean]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x (_hx : x ∈ uIcc (0 : ℝ) (8 / 15)) => smallBasePrimitive_hasDerivAt (8 / 15) x)
      (hcont.intervalIntegrable 0 (8 / 15))
  have hs : Real.sqrt (Q 0 (8 / 15)) = 17 / 15 := by
    apply (Real.sqrt_eq_iff_eq_sq (Q_pos (by norm_num) (by norm_num)).le (by norm_num)).2
    norm_num [Q]
  have hs0 : Real.sqrt (Q 0 0) = 1 := by norm_num [Q]
  unfold obstruction
  rw [houter, hinner]
  unfold smallBasePrimitive
  have hw (x : ℝ) : powerWeight 0 ((3 : ℝ) + 1 / 2) 0 x =
      1 / ((Q 0 x) ^ 3 * Real.sqrt (Q 0 x)) := by
    simpa only [Nat.cast_ofNat, pow_zero] using
      powerWeight_half_integer 0 3 (r := 0) (x := x) (by norm_num) (by norm_num)
  rw [hw (8 / 15), hw 0, hs, hs0]
  norm_num [smallBasePolynomial, Q]

theorem smallBase_obstruction_lt_eighth : obstruction 4 2 0 < 1 / 8 := by
  rw [smallBase_obstruction]
  norm_num

/-- Every physical split of total dimension at least four has actual
right-angle obstruction below one eighth. -/
theorem rightAngle_obstruction_lt_eighth {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hk : 4 ≤ p + q) :
    obstruction (p + q) (q - p) 0 < 1 / 8 := by
  by_cases hp2 : 2 ≤ p
  · exact rightAngle_obstruction_lt_eighth_of_two_le hp2 hpq
  · have hp1 : p = 1 := by omega
    subst p
    have hq3 : 3 ≤ q := by omega
    have hbound := rightAngle_obstruction_antitone_larger
      (p := 1) (q := 3) (q' := q) (by norm_num) (by norm_num) hq3
    exact lt_of_le_of_lt hbound smallBase_obstruction_lt_eighth

/-- The same uniform initial bound in the dimension/imbalance indices
used by the final analytic target. -/
theorem obstruction_at_zero_lt_eighth {k h : ℕ}
    (hk : 4 ≤ k) (hh : h ≤ k - 2) (hparity : h % 2 = k % 2) :
    obstruction k h 0 < 1 / 8 := by
  let p : ℕ := (k - h) / 2
  let q : ℕ := k - p
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hpq : p ≤ q := by dsimp [p, q]; omega
  have hsum : p + q = k := by dsimp [p, q]; omega
  have hdiff : q - p = h := by dsimp [p, q]; omega
  have h := rightAngle_obstruction_lt_eighth hp hpq (by omega : 4 ≤ p + q)
  simpa only [hsum, hdiff] using h

/-- Strict positivity of the actual inner mass follows from its positive
integrand on the interior of its positive mean interval. -/
theorem innerMass_pos {k h : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < innerMass k h r := by
  let μ : ℝ := mean k h r
  have hμ : 0 < μ := mean_pos hk hrlo hrhi
  have hc : Continuous (fun x => (μ - x) *
      powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x) :=
    (continuous_const.sub continuous_id).mul (powerWeight_continuous _ _ hrlo hrhi)
  change 0 < ∫ x in (0 : ℝ)..μ,
    (μ - x) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x
  apply intervalIntegral.integral_pos hμ hc.continuousOn
  · intro x hx
    exact mul_nonneg (sub_nonneg.mpr hx.2) (powerWeight_nonneg hrlo hrhi hx.1.le)
  · refine ⟨μ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (by linarith) (powerWeight_pos hrlo hrhi (by linarith))

theorem obstruction_pos {k h : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < obstruction k h r :=
  div_pos (innerMass_pos hk hrlo hrhi) (outerMass_pos hk hrlo hrhi)

end

end BLN.Analytic
