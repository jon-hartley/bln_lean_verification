import BLN.SlopeDerivative
import BLN.GammaIdentification

/-! # Right-angle estimates for the actual slope -/

namespace BLN.Analytic

noncomputable section

open BLN.MomentPolynomials

theorem log_slope_at_zero_eq_gamma {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    Real.log (slope k h 0) = BLN.rightAngleGammaLogSlope (k : ℝ) (h : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmpos := mean_pos (k := k) (h := h) (by omega) (r := 0) (by norm_num) (by norm_num)
  have hA : 0 < D (k : ℝ) h 0 / risingProduct (k : ℝ) h :=
    div_pos (D_pos hk hh (by norm_num) (by norm_num)) (risingProduct_pos hkpos h)
  have hqpos : 0 < Q 0 (mean k h 0) := Q_pos (by norm_num) (by norm_num)
  have hcosh : Real.log (Real.cosh (-Real.log (mean k h 0))) =
      Real.log (Q 0 (mean k h 0)) - Real.log 2 - Real.log (mean k h 0) := by
    rw [Real.cosh_neg, Real.cosh_log hmpos]
    have he : (mean k h 0 + (mean k h 0)⁻¹) / 2 =
        Q 0 (mean k h 0) / (2 * mean k h 0) := by
      unfold Q
      field_simp
      ring
    rw [he, Real.log_div hqpos.ne' (mul_ne_zero (by norm_num) hmpos.ne'),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmpos.ne']
    ring
  unfold slope
  simp only [sub_zero, mul_one]
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hqpos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    Real.log_mul hA.ne' (pow_pos hmpos _).ne', Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hqpos,
    log_normalization_at_zero hk hh]
  unfold BLN.rightAngleGammaLogSlope BLN.gammaSlopeLog
  rw [← mean_at_zero_eq_gamma hk hh, hcosh, Nat.cast_sub (by omega : h ≤ k)]
  ring

theorem slope_at_zero_eq_gamma {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    slope k h 0 = BLN.rightAngleGammaSlope (k : ℝ) (h : ℝ) := by
  rw [← Real.exp_log (slope_pos hk hh (by norm_num) (by norm_num)),
    log_slope_at_zero_eq_gamma hk hh]
  rfl

theorem log_slope_at_zero_lt {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h) (hh : h ≤ k - 2) :
    Real.log (slope k h 0) < ((h : ℝ) / (k : ℝ)) ^ 2 / 32 := by
  rw [slope_at_zero_eq_gamma (by omega : 2 ≤ k) (by omega : h ≤ k - 1)]
  apply BLN.log_rightAngleGammaSlope_lt
  · exact_mod_cast hk
  · exact_mod_cast (show 0 < h by omega)
  · have hp : (h : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show h + 2 ≤ k by omega)
    linarith

theorem slope_at_zero_bound {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h) (hh : h ≤ k - 2) :
    slope k h 0 ≤ 1 + ((h : ℝ) / (k : ℝ)) ^ 2 / 16 := by
  rw [slope_at_zero_eq_gamma (by omega : 2 ≤ k) (by omega : h ≤ k - 1)]
  apply BLN.rightAngleGammaSlope_bound
  · exact_mod_cast hk
  · exact_mod_cast (show 0 < h by omega)
  · have hp : (h : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show h + 2 ≤ k by omega)
    linarith

end

end BLN.Analytic
