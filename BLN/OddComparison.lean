import BLN.SlopeDecay
import BLN.SlopeMonotonicity
import BLN.OddReference

/-! # Comparison of the actual slopes with the odd balanced reference -/

namespace BLN.Analytic

noncomputable section

open Set

theorem negative_log_slope_upper {k h r m : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hm0 : 0 < m) :
    -BLN.slopeLogExpression k h r m ≤
      (2 * k - 1 / 2) * ((1 - m) ^ 2 / ((1 - r) * Q r m)) := by
  have hc := BLN.slope_scalar_positive hrlo hrhi
  have hv : 0 < 1 - r := by linarith
  have hq : 0 < Q r m := Q_pos hrlo hrhi
  have hid := BLN.slope_log_identity (k := k) (h := h) hc.ne' hv.ne' hm0.ne' hq.ne'
  change (1 - r ^ 2) * m * Q r m * BLN.slopeLogExpression k h r m = _ at hid
  have hscale : 0 < (1 - r ^ 2) * m * Q r m := mul_pos (mul_pos hc hm0) hq
  apply (mul_le_mul_left hscale).1
  have heq : (1 - r ^ 2) * m * Q r m *
      ((2 * k - 1 / 2) * ((1 - m) ^ 2 / ((1 - r) * Q r m))) =
      (2 * k - 1 / 2) * (1 + r) * m * (1 - m) ^ 2 := by
    field_simp [hv.ne', hq.ne']
    ring
  rw [heq]
  nlinarith only [hid, sq_nonneg ((1 - r ^ 2) * BLN.slopeRiccati k h r m)]

theorem deficit_square_lower {k h r m : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hrlo : -1 < r) (hrhi : r < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (hR : h * Q r m < k * (1 - m ^ 2)) :
    h ^ 2 / (2 * k ^ 2) < (1 - m) ^ 2 / ((1 - r) * Q r m) := by
  have hv : 0 < 1 - r := by linarith
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < Q r m := Q_pos hrlo hrhi
  have hm2 : 0 < 1 - m ^ 2 := by nlinarith
  have hR2 : (h * Q r m) ^ 2 < (k * (1 - m ^ 2)) ^ 2 :=
    (sq_lt_sq₀ (mul_pos hh hq).le (mul_pos hk hm2).le).2 hR
  have hquad : (1 - r) * (1 + m) ^ 2 ≤ 2 * Q r m := by
    have hnonneg := mul_nonneg hp.le (sq_nonneg (1 - m))
    unfold Q
    nlinarith only [hnonneg]
  have hmul := mul_le_mul_of_nonneg_left hquad
    (mul_nonneg (sq_nonneg h) hq.le)
  have hcancel : h ^ 2 * ((1 - r) * Q r m) < (1 - m) ^ 2 * (2 * k ^ 2) := by
    apply (mul_lt_mul_right (pow_pos (show 0 < 1 + m by linarith) 2)).1
    nlinarith only [hR2, hmul]
  exact (div_lt_div_iff₀ (by positivity) (mul_pos hv hq)).2 hcancel

theorem odd_coefficient_lower {k r m : ℝ} (hk : 5 ≤ k)
    (hrlo : -1 < r) (hrhi : r ≤ 1 / 3) (hm : 0 < m)
    (hmean : 1 ≤ (k - 1) * m) :
    2 * k / 3 < 2 * k - 1 / 2 - (1 + r) / m := by
  have hinv : 1 / m ≤ k - 1 := (div_le_iff₀ hm).2 (by nlinarith only [hmean])
  have hp : 0 ≤ 1 + r := by linarith
  have hratio : (1 + r) / m ≤ (4 / 3) * (k - 1) := by
    calc
      _ = (1 + r) * (1 / m) := by ring
      _ ≤ (4 / 3) * (k - 1) := mul_le_mul (by linarith) hinv (by positivity) (by norm_num)
  linarith

theorem odd_negative_log_slope_lower {k h : ℕ} (hk : 5 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r ≤ 1 / 3) :
    (h : ℝ) ^ 2 / (3 * (k : ℝ)) <
      -BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) := by
  have hr1 : r < 1 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hm := mean_pos (k := k) (h := h) (by omega) hrlo hr1
  have hm1 := BLN.PositiveCoefficients.mean_lt_one (by omega : 2 ≤ k) hh0
    (by omega : h ≤ k - 1) hrlo hr1
  have hδ : 0 < BLN.slopeRiccati (k : ℝ) (h : ℝ) r (mean k h r) :=
    meanPrime_pos (by omega) hh0 (by omega) hrlo hr1
  have hR : (h : ℝ) * Q r (mean k h r) < (k : ℝ) * (1 - (mean k h r) ^ 2) := by
    have hn := (lt_div_iff₀ (BLN.slope_scalar_positive hrlo hr1)).1 hδ
    rw [zero_mul, riccati_deficit_identity] at hn
    linarith only [hn]
  have hdef := deficit_square_lower hkpos hhpos hrlo hr1 hm hm1 hR
  have hcoef := odd_coefficient_lower (by exact_mod_cast hk) hrlo hrhi hm
    (BLN.PositiveCoefficients.one_le_k_sub_one_mul_mean (by omega) hh0 (by omega) hrlo hr1)
  have hprod := mul_lt_mul_of_pos_left hdef (show 0 < 2 * (k : ℝ) / 3 by positivity)
  have hdefpos : 0 < (1 - mean k h r) ^ 2 / ((1 - r) * Q r (mean k h r)) :=
    lt_trans (by positivity) hdef
  have hprod' := mul_lt_mul_of_pos_right hcoef hdefpos
  have hbase : (2 * (k : ℝ) / 3) * ((h : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) =
      (h : ℝ) ^ 2 / (3 * (k : ℝ)) := by field_simp; ring
  rw [hbase] at hprod
  exact (hprod.trans hprod').trans_le
    (negative_log_slope_lower hrlo hr1 hm hm1.le hδ.le
      (meanPrime_deficit_bound (by omega) hh0 hh hrlo hr1))

theorem mean_one_deficit_identity {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - mean k 1 r) ^ 2 / ((1 - r) * Q r (mean k 1 r)) =
      1 / (2 * (k : ℝ) * ((k : ℝ) - 1) + 1 - (2 * (k : ℝ) - 1) * r) := by
  have hkr : (k : ℝ) - r ≠ 0 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hv : 1 - r ≠ 0 := by linarith
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 2 * (k : ℝ) * ((k : ℝ) - 1) + 1 - (2 * (k : ℝ) - 1) * r ≠ 0 := by
    have hp := mul_pos (show 0 < 2 * (k : ℝ) - 1 by linarith)
      (show 0 < 1 - r by linarith)
    apply ne_of_gt
    nlinarith only [hp, sq_nonneg ((k : ℝ) - 1)]
  rw [mean_one_eq hk hrlo hrhi]
  have hdef : 1 - ((k : ℝ) - 1) / ((k : ℝ) - r) = (1 - r) / ((k : ℝ) - r) := by
    field_simp [hkr]
  have hq : Q r (((k : ℝ) - 1) / ((k : ℝ) - r)) =
      (1 - r) * (2 * (k : ℝ) * ((k : ℝ) - 1) + 1 - (2 * (k : ℝ) - 1) * r) /
        ((k : ℝ) - r) ^ 2 := by
    unfold Q
    field_simp [hkr]
    ring
  rw [hdef, hq]
  field_simp [hkr, hv, hden]
  ring

theorem odd_reference_negative_log_slope_upper {k : ℕ} (hk : 5 ≤ k)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r ≤ 1 / 3) :
    -BLN.slopeLogExpression (k : ℝ) 1 r (mean k 1 r) < 2 / (k : ℝ) := by
  have hr1 : r < 1 := by linarith
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlarge : (k : ℝ) * (2 * (k : ℝ) - 1 / 2) <
      2 * (2 * (k : ℝ) * ((k : ℝ) - 1) + 1 - (2 * (k : ℝ) - 1) * r) := by
    have hbound := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ 2 * (k : ℝ) - 1 by linarith)
    have hquad := mul_nonneg (show 0 ≤ (k : ℝ) - 5 by linarith) hkpos.le
    nlinarith only [hbound, hquad, hkR]
  have hden : 0 < 2 * (k : ℝ) * ((k : ℝ) - 1) + 1 - (2 * (k : ℝ) - 1) * r := by
    have hpositive : 0 < (k : ℝ) * (2 * (k : ℝ) - 1 / 2) :=
      mul_pos hkpos (by linarith)
    linarith
  have hupper := negative_log_slope_upper (k := (k : ℝ)) (h := 1) hrlo hr1
    (mean_pos (k := k) (h := 1) (by omega) hrlo hr1)
  rw [mean_one_deficit_identity (by omega) hrlo hr1] at hupper
  apply hupper.trans_lt
  rw [mul_one_div]
  apply (div_lt_div_iff₀ hden hkpos).2
  nlinarith only [hlarge]

def relativeSlope (k h : ℕ) (r : ℝ) : ℝ := slope k h r / slope k 1 r

theorem relativeSlope_hasDerivAt {k h : ℕ} (hk : 5 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (relativeSlope k h)
      (relativeSlope k h r *
        (BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) -
          BLN.slopeLogExpression (k : ℝ) 1 r (mean k 1 r))) r := by
  have hpos := slope_pos (k := k) (h := 1) (by omega) (by omega) hrlo hrhi
  have hd := (slope_hasDerivAt (by omega) hh hrlo hrhi).div
    (slope_hasDerivAt (k := k) (h := 1) (by omega) (by omega) hrlo hrhi) hpos.ne'
  apply hd.congr_deriv
  unfold relativeSlope
  simp only [Nat.cast_one]
  field_simp
  ring

/-- The relative slope to the physical odd balanced reference strictly
decreases on the entire interval needed for the odd critical root. -/
theorem relativeSlope_strictAnti {k h : ℕ} (hk : 5 ≤ k) (hh0 : 3 ≤ h)
    (hh : h ≤ k - 2) : StrictAntiOn (relativeSlope k h) (Ioc (-1) (1 / 3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc (-1) (1 / 3))
  · intro r hr
    exact (relativeSlope_hasDerivAt hk hh hr.1 (by linarith [hr.2])).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r ∈ Ioc (-1 : ℝ) (1 / 3) := interior_subset hr
    have hr1 : r < 1 := by linarith [hr'.2]
    rw [(relativeSlope_hasDerivAt hk hh hr'.1 hr1).deriv]
    apply mul_neg_of_pos_of_neg
    · exact div_pos (slope_pos (by omega) (by omega) hr'.1 hr1)
        (slope_pos (by omega) (by omega) hr'.1 hr1)
    · have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh0
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hfrac : 2 / (k : ℝ) ≤ (h : ℝ) ^ 2 / (3 * (k : ℝ)) := by
        apply (div_le_div_iff₀ hkpos (by positivity)).2
        have hsq : (6 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
        nlinarith only [mul_nonneg hkpos.le (sub_nonneg.mpr hsq)]
      have h1 := odd_negative_log_slope_lower hk (by omega) hh hr'.1 hr'.2
      have h2 := odd_reference_negative_log_slope_upper hk hr'.1 hr'.2
      linarith

end

end BLN.Analytic
