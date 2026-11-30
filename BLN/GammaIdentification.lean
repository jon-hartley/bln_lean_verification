import BLN.GammaBounds
import BLN.MomentIdentities

/-!
# Identification of the actual right-angle mean and Gamma normalization

The actual improper moments satisfy the recurrence proved in
`MomentIdentities`. At zero that recurrence has two terms. The explicit
Gamma quotient satisfies the same two-step recurrence and initial values,
so induction identifies it with the actual moment mean. The bilinear
polynomial identity and Gamma's functional equation also identify the
normalizing amplitude. No beta-integral substitution is assumed.
-/

noncomputable section

namespace BLN

theorem rightAngleGammaMean_zero {k : ℝ} (hk : 0 < k) :
    rightAngleGammaMean k 0 = 1 := by
  have hg0 : Real.Gamma (k / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < k / 2))
  have hg1 : Real.Gamma (k / 2 + 1 / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < k / 2 + 1 / 2))
  simp only [rightAngleGammaMean, sub_zero, add_zero]
  field_simp
  ring

theorem rightAngleGammaMean_one {k : ℝ} (hk : 1 < k) :
    rightAngleGammaMean k 1 = (k - 1) / k := by
  have h0 : 0 < (k - 1) / 2 := by linarith
  have h1 : 0 < k / 2 := by linarith
  have hΓ0 : Real.Gamma ((k - 1) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos h0)
  have hΓ1 : Real.Gamma (k / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos h1)
  have he0 : (k - 1) / 2 + 1 / 2 = k / 2 := by ring
  have he1 : (k + 1) / 2 = (k - 1) / 2 + 1 := by ring
  have he2 : (k + 1) / 2 + 1 / 2 = k / 2 + 1 := by ring
  unfold rightAngleGammaMean
  rw [he0, he2, he1, Real.Gamma_add_one (ne_of_gt h0), Real.Gamma_add_one (ne_of_gt h1)]
  field_simp
  ring

/-- Gamma's functional equation gives the exact two-step recurrence of
the explicit right-angle mean. -/
theorem rightAngleGammaMean_add_two {k h : ℝ} (hh : 0 ≤ h) (hhk : h + 2 < k) :
    rightAngleGammaMean k (h + 2) =
      ((k - h - 2) * (k + h)) / ((k - h - 1) * (k + h + 1)) *
        rightAngleGammaMean k h := by
  let a : ℝ := (k - h - 2) / 2
  let b : ℝ := (k + h) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have ha' : 0 < a + 1 / 2 := by linarith
  have hb' : 0 < b + 1 / 2 := by linarith
  have hΓa : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
  have hΓa' : Real.Gamma (a + 1 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha')
  have hΓb : Real.Gamma b ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb)
  have hΓb' : Real.Gamma (b + 1 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb')
  have hnew : rightAngleGammaMean k (h + 2) =
      (Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1)) /
        (Real.Gamma a * Real.Gamma (b + 1 / 2 + 1)) := by
    unfold rightAngleGammaMean
    congr 2 <;> congr 1 <;> dsimp [a, b] <;> ring
  have hold : rightAngleGammaMean k h =
      (Real.Gamma (a + 1 / 2 + 1) * Real.Gamma b) /
        (Real.Gamma (a + 1) * Real.Gamma (b + 1 / 2)) := by
    unfold rightAngleGammaMean
    congr 2 <;> congr 1 <;> dsimp [a, b] <;> ring
  have hcoef : ((k - h - 2) * (k + h)) / ((k - h - 1) * (k + h + 1)) =
      (a * b) / ((a + 1 / 2) * (b + 1 / 2)) := by
    apply (div_eq_div_iff
      (mul_ne_zero (by linarith : k - h - 1 ≠ 0) (by linarith : k + h + 1 ≠ 0))
      (mul_ne_zero (ne_of_gt ha') (ne_of_gt hb'))).2
    dsimp [a, b]
    ring
  rw [hnew, hold, hcoef, Real.Gamma_add_one (ne_of_gt hb),
    Real.Gamma_add_one (ne_of_gt hb'), Real.Gamma_add_one (ne_of_gt ha'),
    Real.Gamma_add_one (ne_of_gt ha)]
  field_simp
  ring

/-- The descending finite product is exactly the corresponding Gamma
quotient, stated without division. -/
theorem gamma_fallingProduct (k : ℝ) (h : ℕ) (hh : (h : ℝ) < k) :
    Real.Gamma (k - (h : ℝ)) * MomentPolynomials.fallingProduct k h = Real.Gamma k := by
  induction h with
  | zero => simp [MomentPolynomials.fallingProduct]
  | succ h ih =>
      have hhreal : (h : ℝ) + 1 < k := by exact_mod_cast hh
      have hp : 0 < k - ((h : ℝ) + 1) := by linarith
      have hΓ : Real.Gamma (k - (h : ℝ)) =
          (k - ((h : ℝ) + 1)) * Real.Gamma (k - ((h : ℝ) + 1)) := by
        have he : k - (h : ℝ) = (k - ((h : ℝ) + 1)) + 1 := by ring
        conv_lhs => rw [he]
        exact Real.Gamma_add_one (ne_of_gt hp)
      rw [MomentPolynomials.fallingProduct]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        _ = ((k - ((h : ℝ) + 1)) * Real.Gamma (k - ((h : ℝ) + 1))) *
            MomentPolynomials.fallingProduct k h := by ring
        _ = _ := by rw [← hΓ]; exact ih (by linarith)

/-- The canonical rising product is the Gamma quotient with increasing
argument, again in cross-multiplied form. -/
theorem gamma_risingProduct {k : ℝ} (hk : 0 < k) (h : ℕ) :
    Real.Gamma k * MomentPolynomials.risingProduct k h = Real.Gamma (k + (h : ℝ)) := by
  induction h with
  | zero => simp [MomentPolynomials.risingProduct, MomentPolynomials.ascendingProduct]
  | succ h ih =>
      have hp : 0 < k + (h : ℝ) := by positivity
      rw [MomentPolynomials.risingProduct_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        _ = (k + (h : ℝ)) * (Real.Gamma k * MomentPolynomials.risingProduct k h) := by ring
        _ = (k + (h : ℝ)) * Real.Gamma (k + (h : ℝ)) := by rw [ih]
        _ = _ := by rw [← Real.Gamma_add_one (ne_of_gt hp)]; congr 1; ring

namespace Analytic

/-- The two-term moment recurrence at zero induces this recurrence for
the actual mean. All integrability and boundary identities were proved in
`MomentIdentities`. -/
theorem mean_at_zero_add_two {k h : ℕ} (hk : 2 ≤ k) (hh : h + 2 ≤ k - 1) :
    mean k (h + 2) 0 =
      (((k : ℝ) - (h : ℝ) - 2) * ((k : ℝ) + (h : ℝ))) /
        (((k : ℝ) - (h : ℝ) - 1) * ((k : ℝ) + (h : ℝ) + 1)) * mean k h 0 := by
  have hj0 : k - (h + 3) + 2 = k - 1 - h := by omega
  have hj1 : k - (h + 2) + 2 = k - h := by omega
  have hnew0 : k - 1 - (h + 2) = k - (h + 3) := by omega
  have hjc0 : ((k - (h + 3) : ℕ) : ℝ) = (k : ℝ) - ((h : ℝ) + 3) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hjc1 : ((k - (h + 2) : ℕ) : ℝ) = (k : ℝ) - ((h : ℝ) + 2) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hrec0 := moment_recurrence (k := k) (j := k - (h + 3))
    (by omega) (r := 0) (by norm_num) (by norm_num)
  have hrec1 := moment_recurrence (k := k) (j := k - (h + 2))
    (by omega) (r := 0) (by norm_num) (by norm_num)
  rw [hj0, hjc0] at hrec0
  rw [hj1, hjc1] at hrec1
  simp only [zero_mul, zero_add] at hrec0 hrec1
  have hden0 : moment k (k - (h + 3)) 0 ≠ 0 :=
    ne_of_gt (moment_pos (by omega) (by norm_num) (by norm_num))
  have hden1 : moment k (k - 1 - h) 0 ≠ 0 :=
    ne_of_gt (moment_pos (by omega) (by norm_num) (by norm_num))
  have hhr : (h : ℝ) + 2 < (k : ℝ) := by exact_mod_cast (show h + 2 < k by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hne0 : (k : ℝ) - (h : ℝ) - 1 ≠ 0 := by linarith
  have hne1 : (k : ℝ) + (h : ℝ) + 1 ≠ 0 := by linarith
  unfold mean
  rw [hnew0]
  field_simp
  linear_combination
    ((k : ℝ) + (h : ℝ)) * moment k (k - h) 0 * hrec0 -
      ((k : ℝ) + (h : ℝ) + 1) * moment k (k - 1 - h) 0 * hrec1

/-- Identification of the actual moment-ratio mean with the explicit
Gamma quotient for every admissible integer imbalance. -/
theorem mean_at_zero_eq_gamma {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    mean k h 0 = rightAngleGammaMean (k : ℝ) (h : ℝ) := by
  have hkreal : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  induction h using Nat.twoStepInduction with
  | zero =>
      rw [Nat.cast_zero, rightAngleGammaMean_zero (by linarith)]
      exact centered_mean_eq_one (by omega) (by norm_num) (by norm_num)
  | one =>
      rw [Nat.cast_one, rightAngleGammaMean_one hkreal,
        mean_eq_polynomialMean (h := 0) hk hh (by norm_num) (by norm_num)]
      simp [MomentPolynomials.polynomialMean, MomentPolynomials.D]
  | more h ih _ih1 =>
      rw [mean_at_zero_add_two hk hh, ih (by omega)]
      have hhr : (h : ℝ) + 2 < (k : ℝ) := by
        exact_mod_cast (show h + 2 < k by omega)
      simp only [Nat.cast_add, Nat.cast_ofNat]
      exact (rightAngleGammaMean_add_two (Nat.cast_nonneg h) hhr).symm

/-- The actual mean and the recurrence polynomial satisfy the precise
right-angle squared-amplitude normalization. -/
theorem mean_mul_D_sq_at_zero {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    mean k h 0 * (MomentPolynomials.D (k : ℝ) h 0) ^ 2 =
      MomentPolynomials.fallingProduct (k : ℝ) h * MomentPolynomials.risingProduct (k : ℝ) h := by
  cases h with
  | zero =>
      rw [centered_mean_eq_one (by omega) (by norm_num) (by norm_num)]
      simp [MomentPolynomials.D, MomentPolynomials.fallingProduct,
        MomentPolynomials.risingProduct, MomentPolynomials.ascendingProduct]
  | succ h =>
      have hD : MomentPolynomials.D (k : ℝ) (h + 1) 0 ≠ 0 :=
        ne_of_gt (D_pos hk hh (by norm_num) (by norm_num))
      have hmean : mean k (h + 1) 0 * MomentPolynomials.D (k : ℝ) (h + 1) 0 =
          ((k : ℝ) - ((h : ℝ) + 1)) * MomentPolynomials.D (k : ℝ) h 0 := by
        rw [mean_eq_polynomialMean hk hh (by norm_num) (by norm_num)]
        exact div_mul_cancel₀ _ hD
      have hpair := MomentPolynomials.D_outer_normalization (k : ℝ) 0 h
      simp only [neg_zero] at hpair
      have hprod : MomentPolynomials.D (k : ℝ) h 0 * MomentPolynomials.D (k : ℝ) (h + 1) 0 =
          MomentPolynomials.fallingProduct (k : ℝ) h *
            MomentPolynomials.risingProduct (k : ℝ) (h + 1) := by
        rw [MomentPolynomials.risingProduct_succ_shift]
        nlinarith only [hpair]
      change mean k (h + 1) 0 * (MomentPolynomials.D (k : ℝ) (h + 1) 0) ^ 2 = _
      calc
        _ = (mean k (h + 1) 0 * MomentPolynomials.D (k : ℝ) (h + 1) 0) *
            MomentPolynomials.D (k : ℝ) (h + 1) 0 := by ring
        _ = ((k : ℝ) - ((h : ℝ) + 1)) *
            (MomentPolynomials.D (k : ℝ) h 0 * MomentPolynomials.D (k : ℝ) (h + 1) 0) := by
          rw [hmean]
          ring
        _ = ((k : ℝ) - ((h : ℝ) + 1)) *
            (MomentPolynomials.fallingProduct (k : ℝ) h *
              MomentPolynomials.risingProduct (k : ℝ) (h + 1)) := by rw [hprod]
        _ = _ := by rw [MomentPolynomials.fallingProduct]; ring

/-- Exact Gamma amplitude for the actual normalization polynomial and
actual mean. Every factor is positive in the admissible range. -/
theorem mean_mul_normalization_sq_eq_gamma {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    mean k h 0 *
      (MomentPolynomials.D (k : ℝ) h 0 / MomentPolynomials.risingProduct (k : ℝ) h) ^ 2 =
      (Real.Gamma (k : ℝ)) ^ 2 /
        (Real.Gamma ((k : ℝ) - (h : ℝ)) * Real.Gamma ((k : ℝ) + (h : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hhk : (h : ℝ) < (k : ℝ) := by exact_mod_cast (show h < k by omega)
  have hΓk : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hkpos)
  have hΓlo : Real.Gamma ((k : ℝ) - (h : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hΓhi : Real.Gamma ((k : ℝ) + (h : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hrise : MomentPolynomials.risingProduct (k : ℝ) h ≠ 0 :=
    ne_of_gt (MomentPolynomials.risingProduct_pos hkpos h)
  have hquad := mean_mul_D_sq_at_zero hk hh
  have hfirst : mean k h 0 *
      (MomentPolynomials.D (k : ℝ) h 0 / MomentPolynomials.risingProduct (k : ℝ) h) ^ 2 =
        MomentPolynomials.fallingProduct (k : ℝ) h / MomentPolynomials.risingProduct (k : ℝ) h := by
    rw [div_pow, ← mul_div_assoc, hquad]
    field_simp
    ring
  have hfall : MomentPolynomials.fallingProduct (k : ℝ) h =
      Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) - (h : ℝ)) := by
    apply (eq_div_iff hΓlo).2
    simpa only [mul_comm] using gamma_fallingProduct (k : ℝ) h hhk
  have hrising : MomentPolynomials.risingProduct (k : ℝ) h =
      Real.Gamma ((k : ℝ) + (h : ℝ)) / Real.Gamma (k : ℝ) := by
    apply (eq_div_iff hΓk).2
    simpa only [mul_comm] using gamma_risingProduct hkpos h
  rw [hfirst, hfall, hrising]
  field_simp
  ring

/-- The logarithm of the actual polynomial amplitude is the explicit
Gamma expression needed by the slope estimate. -/
theorem log_normalization_at_zero {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    Real.log (MomentPolynomials.D (k : ℝ) h 0 / MomentPolynomials.risingProduct (k : ℝ) h) =
      Real.log (Real.Gamma (k : ℝ)) -
        (Real.log (Real.Gamma ((k : ℝ) - (h : ℝ))) +
          Real.log (Real.Gamma ((k : ℝ) + (h : ℝ))) + Real.log (mean k h 0)) / 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hhk : (h : ℝ) < (k : ℝ) := by exact_mod_cast (show h < k by omega)
  have hμ : mean k h 0 ≠ 0 :=
    ne_of_gt (mean_pos (by omega : 0 < k) (by norm_num) (by norm_num))
  have hD : MomentPolynomials.D (k : ℝ) h 0 ≠ 0 :=
    ne_of_gt (D_pos hk hh (by norm_num) (by norm_num))
  have hrise : MomentPolynomials.risingProduct (k : ℝ) h ≠ 0 :=
    ne_of_gt (MomentPolynomials.risingProduct_pos hkpos h)
  have hΓk : Real.Gamma (k : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hkpos)
  have hΓlo : Real.Gamma ((k : ℝ) - (h : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hΓhi : Real.Gamma ((k : ℝ) + (h : ℝ)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have heq := congrArg Real.log (mean_mul_normalization_sq_eq_gamma hk hh)
  rw [Real.log_mul hμ (pow_ne_zero 2 (div_ne_zero hD hrise)),
    Real.log_pow, Real.log_div (pow_ne_zero 2 hΓk) (mul_ne_zero hΓlo hΓhi),
    Real.log_pow, Real.log_mul hΓlo hΓhi] at heq
  norm_num at heq
  linarith

/-- The Gamma half-step bound is now a bound for the actual projective
moment mean, with its integral identification discharged. -/
theorem mean_at_zero_uniform_lower {k h : ℕ} (hk : 4 ≤ k) (hh : h ≤ k - 2) :
    Real.sqrt (2 / (3 * ((k : ℝ) - 1))) ≤ mean k h 0 := by
  rw [mean_at_zero_eq_gamma (by omega : 2 ≤ k) (by omega : h ≤ k - 1)]
  apply rightAngleGammaMean_uniform_lower
  · exact_mod_cast hk
  · exact Nat.cast_nonneg h
  · have hhr : (h : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show h + 2 ≤ k by omega)
    linarith

end Analytic

end BLN
