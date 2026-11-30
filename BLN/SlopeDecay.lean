import BLN.SlopeGamma
import BLN.TangentBounds

/-! # Quantitative algebra for the uniform slope decay -/

namespace BLN.Analytic

noncomputable section

open Set

/-- A direct squared identity gives the deficit estimate without introducing
the positive quadratic root of the Riccati equation. -/
theorem deficit_lower_of_riccati {x r m : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hR : x * Q r m ≤ 1 - m ^ 2) :
    (1 - r) / (1 + r) * (1 - Real.sqrt (1 - x ^ 2)) ≤
      (1 - m) ^ 2 / Q r m := by
  have hQ : 0 < Q r m := Q_pos (by linarith) hr1
  have hc : 0 < 1 - r ^ 2 := BLN.slope_scalar_positive (by linarith) hr1
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  have hR2 : (x * Q r m) ^ 2 ≤ (1 - m ^ 2) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hx0 hQ.le) (by linarith)).2 hR
  have hidentity : (2 * m - r * (1 + m ^ 2)) ^ 2 +
      (1 - r ^ 2) * (1 - m ^ 2) ^ 2 = (Q r m) ^ 2 := by
    unfold Q
    ring
  have hproduct := mul_le_mul_of_nonneg_left hR2 hc.le
  have hbound : ((2 * m - r * (1 + m ^ 2)) / Q r m) ^ 2 ≤
      1 - x ^ 2 * (1 - r ^ 2) := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hQ 2)).2
    nlinarith only [hidentity, hproduct]
  have hw := Real.le_sqrt_of_sq_le hbound
  have hs0 := Real.sqrt_nonneg (1 - x ^ 2)
  have hs2 := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by linarith)
  have hs1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by nlinarith
  have hsd : 0 ≤ 1 - Real.sqrt (1 - x ^ 2) := sub_nonneg.mpr hs1
  have hrd : 0 ≤ 1 - r := by linarith
  have hcross : 0 ≤ 2 * Real.sqrt (1 - x ^ 2) * r *
      (1 - Real.sqrt (1 - x ^ 2)) * (1 - r) := by positivity
  have hroot : Real.sqrt (1 - x ^ 2 * (1 - r ^ 2)) ≤
      Real.sqrt (1 - x ^ 2) + (1 - Real.sqrt (1 - x ^ 2)) * r := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith only [hs2, hcross]
  have hmul := (div_le_iff₀ hQ).1 (hw.trans hroot)
  have hrp : 0 < 1 + r := by linarith
  apply (le_div_iff₀ hQ).2
  have hconvert : (1 - r) * (1 - Real.sqrt (1 - x ^ 2)) * Q r m ≤
      (1 - m) ^ 2 * (1 + r) := by
    unfold Q at hmul ⊢
    nlinarith only [hmul]
  calc
    _ = ((1 - r) * (1 - Real.sqrt (1 - x ^ 2)) * Q r m) / (1 + r) := by ring
    _ ≤ _ := (div_le_iff₀ hrp).2 hconvert

/-- The Riccati quantity has the deficit form used by the preceding lemma. -/
theorem riccati_deficit_identity (k h r m : ℝ) :
    (k - h) + 2 * h * r * m - (k + h) * m ^ 2 =
      k * (1 - m ^ 2) - h * Q r m := by
  unfold Q
  ring

theorem negative_log_slope_lower {k h r m : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hδ : 0 ≤ BLN.slopeRiccati k h r m)
    (hbound : (1 - r) * BLN.slopeRiccati k h r m ≤ 1 - m) :
    (2 * k - 1 / 2 - (1 + r) / m) * ((1 - m) ^ 2 / ((1 - r) * Q r m)) ≤
      -BLN.slopeLogExpression k h r m := by
  have hc := BLN.slope_scalar_positive hrlo hrhi
  have hv : 0 < 1 - r := by linarith
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < Q r m := Q_pos hrlo hrhi
  have hlinear : (1 - r ^ 2) * BLN.slopeRiccati k h r m ≤ (1 + r) * (1 - m) := by
    have hh := mul_le_mul_of_nonneg_left hbound hp.le
    nlinarith only [hh]
  have hsquare : ((1 - r ^ 2) * BLN.slopeRiccati k h r m) ^ 2 ≤
      ((1 + r) * (1 - m)) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hc.le hδ) (mul_nonneg hp.le (by linarith))).2 hlinear
  have hid := BLN.slope_log_identity (k := k) (h := h) hc.ne' hv.ne' hm0.ne' hq.ne'
  change (1 - r ^ 2) * m * Q r m * BLN.slopeLogExpression k h r m = _ at hid
  have hscale : 0 < (1 - r ^ 2) * m * Q r m := mul_pos (mul_pos hc hm0) hq
  apply (mul_le_mul_left hscale).1
  have heq : (1 - r ^ 2) * m * Q r m *
      ((2 * k - 1 / 2 - (1 + r) / m) * ((1 - m) ^ 2 / ((1 - r) * Q r m))) =
      (2 * k - 1 / 2) * (1 + r) * m * (1 - m) ^ 2 - ((1 + r) * (1 - m)) ^ 2 := by
    field_simp [hm0.ne', hv.ne', hq.ne']
    ring
  rw [heq]
  nlinarith only [hid, hsquare]

theorem reciprocal_mean_uniform_bound {k m : ℝ} (hk : 128 ≤ k)
    (hm : Real.sqrt (2 / (3 * (k - 1))) ≤ m) :
    0 < m ∧ 1 / m ≤ 7 * k / 64 := by
  have hkpos : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have hfrac : (64 / (7 * k)) ^ 2 ≤ 2 / (3 * (k - 1)) := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos (mul_pos (by norm_num) hkpos) 2)
      (mul_pos (by norm_num) hkm)).2
    have hp := mul_nonneg (show 0 ≤ k - 128 by linarith) hkpos.le
    nlinarith only [hp, hk]
  have hlo := (Real.le_sqrt_of_sq_le hfrac).trans hm
  have hmpos : 0 < m := lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) hlo
  refine ⟨hmpos, ?_⟩
  have hproduct := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 7) hkpos)).1 hlo
  apply (div_le_iff₀ hmpos).2
  nlinarith only [hproduct]

theorem slope_coefficient_uniform_lower {k r m : ℝ} (hk : 128 ≤ k)
    (hr0 : 0 ≤ r) (hrtau : r ≤ 1 / k)
    (hm : Real.sqrt (2 / (3 * (k - 1))) ≤ m) :
    2 * k * (15449 / 16384) ≤ 2 * k - 1 / 2 - (1 + r) / m := by
  have hkpos : 0 < k := by linarith
  obtain ⟨hmpos, hinv⟩ := reciprocal_mean_uniform_bound hk hm
  have hrt : r ≤ 1 / 128 := hrtau.trans ((div_le_div_iff₀ hkpos (by norm_num)).2 (by linarith))
  have hrp : 0 ≤ 1 + r := by linarith
  have hratio : (1 + r) / m ≤ (129 / 128) * (7 * k / 64) := by
    calc
      _ = (1 + r) * (1 / m) := by ring
      _ ≤ (129 / 128) * (7 * k / 64) :=
        mul_le_mul (by linarith) hinv (by positivity) (by norm_num)
  nlinarith only [hratio, hk]

theorem uniform_negative_log_slope {k h r m : ℝ} (hk : 128 ≤ k)
    (hh0 : 0 ≤ h) (hhk : h ≤ k) (hr0 : 0 ≤ r) (hrtau : r ≤ 1 / k)
    (hm1 : m ≤ 1) (hm : Real.sqrt (2 / (3 * (k - 1))) ≤ m)
    (hδ : 0 ≤ BLN.slopeRiccati k h r m)
    (hbound : (1 - r) * BLN.slopeRiccati k h r m ≤ 1 - m) :
    (37 / 20) * k * (1 - Real.sqrt (1 - (h / k) ^ 2)) ≤
      -BLN.slopeLogExpression k h r m := by
  have hkpos : 0 < k := by linarith
  have hrt : r ≤ 1 / 128 := hrtau.trans ((div_le_div_iff₀ hkpos (by norm_num)).2 (by linarith))
  have hrhi : r < 1 := by linarith
  have hrlo : -1 < r := by linarith
  have hv : 0 < 1 - r := by linarith
  have hp : 0 < 1 + r := by linarith
  obtain ⟨hmpos, _⟩ := reciprocal_mean_uniform_bound hk hm
  have hq : 0 < Q r m := Q_pos hrlo hrhi
  have hx0 : 0 ≤ h / k := div_nonneg hh0 hkpos.le
  have hx1 : h / k ≤ 1 := (div_le_iff₀ hkpos).2 (by linarith)
  have hs1 : Real.sqrt (1 - (h / k) ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (h / k)]⟩
  have hs : 0 ≤ 1 - Real.sqrt (1 - (h / k) ^ 2) := by linarith
  have hR : (h / k) * Q r m ≤ 1 - m ^ 2 := by
    have hc := BLN.slope_scalar_positive hrlo hrhi
    have hn : 0 ≤ (k - h) + 2 * h * r * m - (k + h) * m ^ 2 := by
      have hh := (le_div_iff₀ hc).1 hδ
      simpa only [zero_mul] using hh
    rw [riccati_deficit_identity] at hn
    calc
      _ = (h * Q r m) / k := by ring
      _ ≤ _ := (div_le_iff₀ hkpos).2 (by nlinarith only [hn])
  have hdef := deficit_lower_of_riccati hx0 hx1 hr0 hrhi hmpos hm1 hR
  have hrat : (127 / 129 : ℝ) ≤ (1 - r) / (1 + r) :=
    (le_div_iff₀ hp).2 (by nlinarith only [hrt])
  have hdef' : (127 / 129) * (1 - Real.sqrt (1 - (h / k) ^ 2)) ≤
      (1 - m) ^ 2 / ((1 - r) * Q r m) := by
    calc
      _ ≤ (1 - r) / (1 + r) * (1 - Real.sqrt (1 - (h / k) ^ 2)) :=
        mul_le_mul_of_nonneg_right hrat hs
      _ ≤ (1 - m) ^ 2 / Q r m := hdef
      _ ≤ (1 - m) ^ 2 / ((1 - r) * Q r m) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hv hq)
        nlinarith only [mul_nonneg hr0 hq.le]
  have hcoef := slope_coefficient_uniform_lower hk hr0 hrtau hm
  have hcpos : 0 ≤ 2 * k * (15449 / 16384) := by positivity
  have hprod := mul_le_mul hcoef hdef'
    (mul_nonneg (by norm_num) hs) (hcpos.trans hcoef)
  have hconst : (37 / 20) * k * (1 - Real.sqrt (1 - (h / k) ^ 2)) ≤
      (2 * k * (15449 / 16384)) *
        ((127 / 129) * (1 - Real.sqrt (1 - (h / k) ^ 2))) := by
    have hh := mul_nonneg hkpos.le hs
    nlinarith only [hh]
  exact hconst.trans (hprod.trans (negative_log_slope_lower hrlo hrhi hmpos hm1 hδ hbound))

end

end BLN.Analytic
