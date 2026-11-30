import BLN.PowerWeight
import BLN.MomentPolynomials
import Mathlib.Tactic.LinearCombination

/-!
# Identities for the actual improper moment integrals

The inversion substitution below uses mathlib's change-of-variables theorem
on the positive half-line. It applies to the concrete `Analytic.moment`
definition, rather than to a separately postulated moment sequence.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem Q_inv (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Q r x⁻¹ = Q r x / x ^ 2 := by
  unfold Q
  field_simp
  ring

theorem powerWeight_inversion {j l : ℕ} {K r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hx : 0 < x)
    (hdegree : (j : ℝ) + (l : ℝ) + 2 = 2 * K) :
    x ^ (-2 : ℝ) * powerWeight j K r x⁻¹ = powerWeight l K r x := by
  have hpow : (x⁻¹) ^ j = x ^ (-(j : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hx.le, Real.rpow_neg hx.le,
      Real.rpow_natCast]
  have hQ : (Q r x⁻¹) ^ (-K) = (Q r x) ^ (-K) * x ^ (2 * K) := by
    rw [Q_inv r hx.ne', Real.div_rpow (Q_pos hrlo hrhi).le (sq_nonneg x)]
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    rw [show (2 : ℝ) * -K = -(2 * K) by ring, Real.rpow_neg hx.le, div_inv_eq_mul]
  unfold powerWeight
  rw [hpow, hQ]
  calc
    _ = (x ^ (-2 : ℝ) * x ^ (-(j : ℝ)) * x ^ (2 * K)) * (Q r x) ^ (-K) := by ring
    _ = x ^ ((-2 : ℝ) + -(j : ℝ) + 2 * K) * (Q r x) ^ (-K) := by
      rw [Real.rpow_add hx, Real.rpow_add hx]
    _ = _ := by
      rw [show (-2 : ℝ) + -(j : ℝ) + 2 * K = (l : ℝ) by linarith,
        Real.rpow_natCast]

/-- Exact inversion symmetry of the actual improper moments. -/
theorem moment_inversion {k j l : ℕ}
    (hindices : j + l + 1 = 2 * k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : moment k j r = moment k l r := by
  have hsub := integral_comp_rpow_Ioi (powerWeight j ((k : ℝ) + 1 / 2) r)
    (p := (-1 : ℝ)) (by norm_num)
  have hdeg : (j : ℝ) + (l : ℝ) + 2 = 2 * ((k : ℝ) + 1 / 2) := by
    have hh : (j : ℝ) + (l : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hindices
    linarith
  change (∫ x in Ioi (0 : ℝ), powerWeight j ((k : ℝ) + 1 / 2) r x) = _
  rw [← hsub]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simpa only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, smul_eq_mul,
    show (-1 : ℝ) - 1 = -2 by norm_num] using
      powerWeight_inversion hrlo hrhi hx hdeg

theorem centered_mean_eq_one {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : mean k 0 r = 1 := by
  unfold mean
  simp only [Nat.sub_zero]
  rw [moment_inversion (j := k) (l := k - 1) (by omega) hrlo hrhi]
  exact div_self (ne_of_gt (moment_pos (by omega : k - 1 < 2 * k) hrlo hrhi))

/-- The elementary paired-integrand comparison behind the mean bound. -/
theorem paired_weight_le (j n : ℕ) (K : ℝ) {r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hx : 0 ≤ x) :
    powerWeight (j + 1) K r x + powerWeight (j + n) K r x ≤
      powerWeight j K r x + powerWeight (j + n + 1) K r x := by
  have hsign : 0 ≤ (1 - x) * (1 - x ^ n) := by
    by_cases hx1 : x ≤ 1
    · exact mul_nonneg (sub_nonneg.mpr hx1)
        (sub_nonneg.mpr (pow_le_one₀ hx hx1))
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx1')
        (sub_nonpos.mpr (one_le_pow₀ hx1'))
  have hw := mul_nonneg (mul_nonneg (pow_nonneg hx j) hsign)
    (Real.rpow_pos_of_pos (Q_pos (x := x) hrlo hrhi) (-K)).le
  unfold powerWeight
  simp only [pow_add, pow_one]
  nlinarith only [hw]

/-- Moments decrease up to the center; inversion handles the opposite side. -/
theorem moment_succ_le {k j : ℕ} (hj : j < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : moment k (j + 1) r ≤ moment k j r := by
  let n : ℕ := 2 * (k - j - 1)
  have h0 : j < 2 * k := by omega
  have h1 : j + 1 < 2 * k := by omega
  have h2 : j + n < 2 * k := by dsimp [n]; omega
  have h3 : j + n + 1 < 2 * k := by dsimp [n]; omega
  have hi0 := (moment_integrable h0 hrlo hrhi).integrableOn (s := Ioi (0 : ℝ))
  have hi1 := (moment_integrable h1 hrlo hrhi).integrableOn (s := Ioi (0 : ℝ))
  have hi2 := (moment_integrable h2 hrlo hrhi).integrableOn (s := Ioi (0 : ℝ))
  have hi3 := (moment_integrable h3 hrlo hrhi).integrableOn (s := Ioi (0 : ℝ))
  have hcomp := setIntegral_mono_on (hi1.add hi2) (hi0.add hi3) measurableSet_Ioi
    (fun x hx => paired_weight_le j n ((k : ℝ) + 1 / 2) hrlo hrhi hx.le)
  simp only [Pi.add_apply] at hcomp
  rw [integral_add hi1 hi2, integral_add hi0 hi3] at hcomp
  change moment k (j + 1) r + moment k (j + n) r ≤
    moment k j r + moment k (j + n + 1) r at hcomp
  rw [moment_inversion (j := j + n) (l := j + 1) (by dsimp [n]; omega) hrlo hrhi,
    moment_inversion (j := j + n + 1) (l := j) (by dsimp [n]; omega) hrlo hrhi] at hcomp
  linarith

/-- The concrete moment-ratio mean never exceeds one for the physical
orientation `p≤q` (and for every auxiliary index in the same range). -/
theorem mean_le_one {k h : ℕ} (hk : 0 < k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : mean k h r ≤ 1 := by
  have hidx : k - 1 - h + 1 = k - h := by omega
  have hj : k - 1 - h < k := by omega
  have hden := moment_pos (by omega : k - 1 - h < 2 * k) hrlo hrhi
  have hm := moment_succ_le hj hrlo hrhi
  rw [hidx] at hm
  unfold mean
  exact (div_le_one hden).2 hm

/-- The concrete primitive used in the three-term moment recurrence. -/
theorem moment_primitive_hasDerivAt (k j : ℕ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (powerWeight (j + 1) ((k : ℝ) - 1 / 2) r)
      (((j : ℝ) + 1) * powerWeight j ((k : ℝ) + 1 / 2) r x +
        r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3) *
          powerWeight (j + 1) ((k : ℝ) + 1 / 2) r x -
        (2 * (k : ℝ) - (j : ℝ) - 2) *
          powerWeight (j + 2) ((k : ℝ) + 1 / 2) r x) x := by
  apply (powerWeight_hasDerivAt_raw (j + 1) ((k : ℝ) - 1 / 2) hrlo hrhi x).congr_deriv
  have he0 : -((k : ℝ) - 1 / 2) = -((k : ℝ) + 1 / 2) + 1 := by ring
  have he1 : -((k : ℝ) - 1 / 2) - 1 = -((k : ℝ) + 1 / 2) := by ring
  rw [he1, he0, Real.rpow_add_one (ne_of_gt (Q_pos hrlo hrhi))]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    powerWeight, pow_add, pow_one, Q]
  ring

/-- Integration by parts for the actual improper integrals, including
integrability and both vanishing boundary terms. -/
theorem moment_recurrence {k j : ℕ} (hj : j + 2 < 2 * k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (2 * (k : ℝ) - (j : ℝ) - 2) * moment k (j + 2) r =
      r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3) * moment k (j + 1) r +
        ((j : ℝ) + 1) * moment k j r := by
  let f : ℝ → ℝ := powerWeight (j + 1) ((k : ℝ) - 1 / 2) r
  let g : ℝ → ℝ := fun x =>
    ((j : ℝ) + 1) * powerWeight j ((k : ℝ) + 1 / 2) r x +
      r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3) *
        powerWeight (j + 1) ((k : ℝ) + 1 / 2) r x -
      (2 * (k : ℝ) - (j : ℝ) - 2) *
        powerWeight (j + 2) ((k : ℝ) + 1 / 2) r x
  have hi0 := (moment_integrable (by omega : j < 2 * k) hrlo hrhi).integrableOn
    (s := Ioi (0 : ℝ))
  have hi1 := (moment_integrable (by omega : j + 1 < 2 * k) hrlo hrhi).integrableOn
    (s := Ioi (0 : ℝ))
  have hi2 := (moment_integrable hj hrlo hrhi).integrableOn (s := Ioi (0 : ℝ))
  have hgi : IntegrableOn g (Ioi (0 : ℝ)) :=
    ((hi0.const_mul ((j : ℝ) + 1)).add
      (hi1.const_mul (r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3)))).sub
        (hi2.const_mul (2 * (k : ℝ) - (j : ℝ) - 2))
  have hlimit : Tendsto f atTop (𝓝 0) := by
    apply powerWeight_tendsto_zero_atTop (j + 1) hrlo hrhi
    have hh : (j : ℝ) + 2 < 2 * (k : ℝ) := by exact_mod_cast hj
    norm_num
    linarith
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (f := f) (f' := g)
    (fun x _ => moment_primitive_hasDerivAt k j hrlo hrhi x) hgi hlimit
  have hf0 : f 0 = 0 := powerWeight_zero (by omega : 0 < j + 1) _ _
  rw [hf0, sub_self] at hint
  dsimp [g] at hint
  have hi01 : IntegrableOn (fun x =>
      ((j : ℝ) + 1) * powerWeight j ((k : ℝ) + 1 / 2) r x +
        r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3) *
          powerWeight (j + 1) ((k : ℝ) + 1 / 2) r x) (Ioi (0 : ℝ)) :=
    (hi0.const_mul _).add (hi1.const_mul _)
  rw [integral_sub hi01 (hi2.const_mul _),
    integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  change ((j : ℝ) + 1) * moment k j r +
    r * (2 * (k : ℝ) - 2 * (j : ℝ) - 3) * moment k (j + 1) r -
    (2 * (k : ℝ) - (j : ℝ) - 2) * moment k (j + 2) r = 0 at hint
  linarith

/-- The recurrence polynomials are precisely the normalized actual moments.
This is a cross-multiplied identity, so it contains no division convention. -/
theorem D_mul_centered_moment {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    BLN.MomentPolynomials.D (k : ℝ) h r * moment k (k - 1) r =
      BLN.MomentPolynomials.fallingProduct (k : ℝ) h * moment k (k - 1 - h) r := by
  induction h using Nat.twoStepInduction with
  | zero => simp only [BLN.MomentPolynomials.D, BLN.MomentPolynomials.fallingProduct,
      Nat.sub_zero, one_mul]
  | one =>
      have hrec := moment_recurrence (k := k) (j := k - 2) (by omega) hrlo hrhi
      have hj0 : k - 2 + 2 = k := by omega
      have hj1 : k - 2 + 1 = k - 1 := by omega
      have hj2 : k - 1 - 1 = k - 2 := by omega
      have hjc : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk]
        norm_num
      rw [hj0, hj1, hjc,
        moment_inversion (j := k) (l := k - 1) (by omega) hrlo hrhi] at hrec
      simp only [BLN.MomentPolynomials.D, BLN.MomentPolynomials.fallingProduct,
        Nat.cast_zero, zero_add, mul_one, hj2]
      nlinarith only [hrec]
  | more h ih ih1 =>
      have hi0 := ih (by omega)
      have hi1 := ih1 (by omega)
      have hrec := moment_recurrence (k := k) (j := k - (h + 3)) (by omega) hrlo hrhi
      have hj0 : k - (h + 3) + 2 = k - 1 - h := by omega
      have hj1 : k - (h + 3) + 1 = k - 1 - (h + 1) := by omega
      have hj2 : k - (h + 3) = k - 1 - (h + 2) := by omega
      have hjc : ((k - (h + 3) : ℕ) : ℝ) = (k : ℝ) - ((h : ℝ) + 3) := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hj0, hj1, hjc, hj2] at hrec
      rw [BLN.MomentPolynomials.D]
      simp only [BLN.MomentPolynomials.fallingProduct, Nat.cast_add, Nat.cast_one] at hi1 ⊢
      linear_combination
        ((k : ℝ) ^ 2 - ((h : ℝ) + 1) ^ 2) * hi0 -
          (2 * ((h : ℝ) + 1) + 1) * r * hi1 +
          ((k : ℝ) - ((h : ℝ) + 1)) *
            BLN.MomentPolynomials.fallingProduct (k : ℝ) h * hrec

theorem fallingProduct_pos {k h : ℕ} (hh : h < k) :
    0 < BLN.MomentPolynomials.fallingProduct (k : ℝ) h := by
  induction h with
  | zero => norm_num [BLN.MomentPolynomials.fallingProduct]
  | succ h ih =>
      rw [BLN.MomentPolynomials.fallingProduct]
      apply mul_pos
      · have hc : (h : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hh
        linarith
      · exact ih (by omega)

/-- Positivity of the actual recurrence polynomial follows from its moment
interpretation, rather than being assumed as a denominator condition. -/
theorem D_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    0 < BLN.MomentPolynomials.D (k : ℝ) h r := by
  have hc := moment_pos (by omega : k - 1 < 2 * k) hrlo hrhi
  have hm := moment_pos (by omega : k - 1 - h < 2 * k) hrlo hrhi
  have hf := fallingProduct_pos (by omega : h < k)
  have hp : 0 < BLN.MomentPolynomials.D (k : ℝ) h r * moment k (k - 1) r := by
    rw [D_mul_centered_moment hk hh hrlo hrhi]
    exact mul_pos hf hm
  exact (mul_pos_iff_of_pos_right hc).1 hp

/-- Identification of the actual moment mean with the polynomial quotient. -/
theorem mean_eq_polynomialMean {k h : ℕ} (hk : 2 ≤ k) (hh : h + 1 ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    mean k (h + 1) r = BLN.MomentPolynomials.polynomialMean (k : ℝ) h r := by
  have hc := moment_pos (by omega : k - 1 < 2 * k) hrlo hrhi
  have hm := moment_pos (by omega : k - 1 - (h + 1) < 2 * k) hrlo hrhi
  have hd := D_pos hk hh hrlo hrhi
  have h0 := D_mul_centered_moment hk (by omega : h ≤ k - 1) hrlo hrhi
  have h1 := D_mul_centered_moment hk hh hrlo hrhi
  have hj : k - (h + 1) = k - 1 - h := by omega
  unfold mean BLN.MomentPolynomials.polynomialMean
  rw [hj]
  apply (div_eq_div_iff (ne_of_gt hm) (ne_of_gt hd)).2
  apply mul_right_cancel₀ (ne_of_gt hc)
  calc
    _ = moment k (k - 1 - h) r *
        (BLN.MomentPolynomials.D (k : ℝ) (h + 1) r * moment k (k - 1) r) := by ring
    _ = moment k (k - 1 - h) r *
        (BLN.MomentPolynomials.fallingProduct (k : ℝ) (h + 1) *
          moment k (k - 1 - (h + 1)) r) := by rw [h1]
    _ = ((k : ℝ) - ((h : ℝ) + 1)) *
        (BLN.MomentPolynomials.fallingProduct (k : ℝ) h * moment k (k - 1 - h) r) *
          moment k (k - 1 - (h + 1)) r := by
      rw [BLN.MomentPolynomials.fallingProduct]
      ring
    _ = _ := by rw [← h0]; ring

/-- The Riccati law for the actual moment ratio, obtained from the proved
moment-polynomial identification on a neighborhood of the parameter. -/
theorem mean_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (mean k h)
      (((k : ℝ) - (h : ℝ) + 2 * (h : ℝ) * r * mean k h r -
        ((k : ℝ) + (h : ℝ)) * (mean k h r) ^ 2) / (1 - r ^ 2)) r := by
  cases h with
  | zero =>
      have heq : mean k 0 =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds hrlo hrhi] with x hx
        exact centered_mean_eq_one (by omega) hx.1 hx.2
      have hd := (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq heq
      have hm : mean k 0 r = 1 := centered_mean_eq_one (k := k) (by omega) hrlo hrhi
      simpa only [hm, Nat.cast_zero,
        sub_zero, mul_zero, zero_mul, add_zero, one_pow, mul_one, sub_self, zero_div] using hd
  | succ h =>
      have hc : 1 - r ^ 2 ≠ 0 := by
        have hp := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
        apply ne_of_gt
        nlinarith only [hp]
      have heq : mean k (h + 1) =ᶠ[𝓝 r]
          BLN.MomentPolynomials.polynomialMean (k : ℝ) h := by
        filter_upwards [Ioo_mem_nhds hrlo hrhi] with x hx
        exact mean_eq_polynomialMean hk hh hx.1 hx.2
      have hd := (BLN.MomentPolynomials.polynomialMean_hasDerivAt (k : ℝ) r h hc
        (ne_of_gt (D_pos hk hh hrlo hrhi))).congr_of_eventuallyEq heq
      rw [← mean_eq_polynomialMean hk hh hrlo hrhi] at hd
      simpa only [Nat.cast_add, Nat.cast_one] using hd

/-- The logarithmic derivative of the recurrence polynomial, expressed
using the actual moment mean and without a quotient by the polynomial. -/
theorem DPrime_actual_mean {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - r ^ 2) * BLN.MomentPolynomials.DPrime (k : ℝ) h r =
      (((k : ℝ) + (h : ℝ)) * mean k h r - (k : ℝ) - (h : ℝ) * r) *
        BLN.MomentPolynomials.D (k : ℝ) h r := by
  cases h with
  | zero =>
      rw [centered_mean_eq_one (by omega) hrlo hrhi]
      simp [BLN.MomentPolynomials.DPrime]
  | succ h =>
      have hp := (BLN.MomentPolynomials.D_differential_pair (k : ℝ) r h).2
      have hm : mean k (h + 1) r * BLN.MomentPolynomials.D (k : ℝ) (h + 1) r =
          ((k : ℝ) - ((h : ℝ) + 1)) * BLN.MomentPolynomials.D (k : ℝ) h r := by
        rw [mean_eq_polynomialMean hk hh hrlo hrhi]
        exact div_mul_cancel₀ _ (ne_of_gt (D_pos hk hh hrlo hrhi))
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination hp - ((k : ℝ) + ((h : ℝ) + 1)) * hm

end

end BLN.Analytic
