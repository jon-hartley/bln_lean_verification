import BLN.TangentBounds
import Mathlib.Tactic

/-!
# Scalar estimates for the certificate-free refinement

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
These lemmas have explicit hypotheses and do not assert any unproved analytic
estimate. The old verified release is deliberately left unchanged.
-/

namespace BLN.UniformRefinement

/-- General version of the tangent assembly, retaining both the upper
reference value `fMax` and the lower reference value `aMin`. -/
theorem tangent_margin
    {u H a f rho0 rhot T G A B aMin fMax : ℝ}
    (hu : 0 ≤ u) (ha : aMin ≤ a) (haf : a ≤ f) (hf : f ≤ fMax)
    (hf1 : f ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : H - a < G) (h0 : rho0 ≤ 1 + A * u)
    (ht : rhot ≤ 1 - B * u)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    T < 1 + G + (A * (fMax - aMin) - B * (1 - fMax)) * u := by
  have hdelta : 0 ≤ f - a := sub_nonneg.mpr haf
  have htail : 0 ≤ 1 - f := sub_nonneg.mpr hf1
  have hprod0 := mul_le_mul_of_nonneg_right h0 hdelta
  have hprodt := mul_le_mul_of_nonneg_right ht htail
  have hprodA := mul_le_mul_of_nonneg_left
    (show f - a ≤ fMax - aMin by linarith) (mul_nonneg hA hu)
  have hprodB := mul_le_mul_of_nonneg_left
    (show 1 - fMax ≤ 1 - f by linarith) (mul_nonneg hB hu)
  nlinarith only [hprod0, hprodt, hprodA, hprodB, hgap, hT]

/-- More convenient form of the general margin lemma. -/
theorem centered_margin
    {u H a f rho0 rhot T G A B aMin fMax : ℝ}
    (hu : 0 ≤ u) (ha : aMin ≤ a) (haf : a ≤ f) (hf : f ≤ fMax)
    (hf1 : f ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : H - a < G) (h0 : rho0 ≤ 1 + A * u)
    (ht : rhot ≤ 1 - B * u)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    1 - T > (B * (1 - fMax) - A * (fMax - aMin)) * u - G := by
  have h := tangent_margin hu ha haf hf hf1 hA hB hgap h0 ht hT
  linarith

/-- Large dimension margin with the new uniform constants. -/
theorem large_margin
    {u H a f rho0 rhot T : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (haf : a ≤ f) (hf : f < 15 / 32)
    (hgap : H - a < u / 6) (h0 : rho0 ≤ 1 + u / 16)
    (ht : rhot ≤ 1 - 2 * u / 3)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    1 - T > 81 * u / 512 := by
  have hb := centered_margin (u := u) (G := u / 6) (A := 1 / 16)
    (B := 2 / 3) (aMin := 0) (fMax := 15 / 32)
    hu.le ha haf hf.le (by linarith) (by norm_num) (by norm_num)
    hgap (by linarith) (by linarith) hT
  linarith

/-- The moderate-imbalance margin at all k >= 4. -/
theorem moderate_margin_four
    {u H a f rho0 rhot T : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (haf : a ≤ f) (haMax : a < 17 / 160)
    (hf : f < 7 / 10) (hgap : H - a ≤ 3277 / 2280 * a * u)
    (h0 : rho0 ≤ 1 + u / 40) (ht : rhot ≤ 1 - 4 * u / 7)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    1 - T > 3109 * u / 2553600 := by
  have hg : H - a < (3277 / 2280 * (17 / 160)) * u := by
    apply lt_of_le_of_lt hgap
    have hp := mul_lt_mul_of_pos_right haMax hu
    nlinarith only [hp]
  have hb := centered_margin (u := u) (A := 1 / 40) (B := 4 / 7)
    (aMin := 0) (fMax := 7 / 10) hu.le ha haf hf.le (by linarith)
    (by norm_num) (by norm_num) hg (by linarith) (by linarith) hT
  linarith

/-- Stronger moderate-imbalance margin starting at k=7. -/
theorem moderate_margin_seven
    {u H a f rho0 rhot T : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (haf : a ≤ f) (haMax : a < 5 / 64)
    (hf : f < 11 / 20) (hgap : H - a ≤ 3277 / 2280 * a * u)
    (h0 : rho0 ≤ 1 + u / 40) (ht : rhot ≤ 1 - 11 * u / 18)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    1 - T > 108683 * u / 729600 := by
  have hg : H - a < (3277 / 2280 * (5 / 64)) * u := by
    apply lt_of_le_of_lt hgap
    have hp := mul_lt_mul_of_pos_right haMax hu
    nlinarith only [hp]
  have hb := centered_margin (u := u) (A := 1 / 40) (B := 11 / 18)
    (aMin := 0) (fMax := 11 / 20) hu.le ha haf hf.le (by linarith)
    (by norm_num) (by norm_num) hg (by linarith) (by linarith) hT
  linarith

/-- The common small-even estimate, not a dimension-by-dimension check. -/
theorem small_even_margin
    {u H a f rho0 rhot T : ℝ}
    (hu : 9 / 25 ≤ u) (ha : 1 / 18 < a) (haf : a ≤ f)
    (hf : f < 7 / 12) (hH : H < 1 / 8)
    (h0 : rho0 ≤ 1 + u / 16) (ht : rhot ≤ 1 - 11 * u / 20)
    (hT : T ≤ H + rho0 * (f - a) + rhot * (1 - f)) :
    1 - T > 17 / 14400 := by
  have hg : H - a < 5 / 72 := by linarith
  have hb := centered_margin (u := u) (A := 1 / 16) (B := 11 / 20)
    (aMin := 1 / 18) (fMax := 7 / 12) (by linarith) ha.le haf hf.le
    (by linarith) (by norm_num) (by norm_num) hg
    (by linarith) (by linarith) hT
  linarith

/-- Uniform correction when passing from the centered to the physical odd
reference. `R` can be either one or 17/16. Handles a negative correction
without multiplying an inequality by a negative factor. -/
theorem odd_correction
    {k rho rho1 R : ℝ} (hk : 5 ≤ k) (hrho : 0 ≤ rho)
    (hR : rho ≤ R) (hrho1 : 1 - 109 / (96 * k ^ 2) ≤ rho1) :
    rho * (1 / rho1 - 1) ≤ R * (109 / (96 * k ^ 2 - 109)) := by
  have hk2 : 25 ≤ k ^ 2 := by nlinarith [sq_nonneg (k - 5)]
  have hk96 : 0 < 96 * k ^ 2 := by linarith
  have hd : 0 < 96 * k ^ 2 - 109 := by linarith
  have hR0 : 0 ≤ R := hrho.trans hR
  have hpos : 0 < rho1 := by
    have hf : 109 / (96 * k ^ 2) < (1 : ℝ) :=
      (div_lt_iff₀ hk96).2 (by linarith)
    linarith
  have hcross : 96 * k ^ 2 - 109 ≤ rho1 * (96 * k ^ 2) := by
    have h := (le_div_iff₀ hk96).1 (show 1 - rho1 ≤ 109 / (96 * k ^ 2) by linarith)
    nlinarith only [h]
  have hinv : 1 / rho1 ≤ (96 * k ^ 2) / (96 * k ^ 2 - 109) :=
    (div_le_div_iff₀ hpos hd).2 (by nlinarith only [hcross])
  have hdiff : 1 / rho1 - 1 ≤ 109 / (96 * k ^ 2 - 109) := by
    have h := (le_div_iff₀ hd).1 hinv
    exact (le_div_iff₀ hd).2 (by nlinarith only [h])
  exact (mul_le_mul_of_nonneg_left hdiff hrho).trans
    (mul_le_mul_of_nonneg_right hR (by positivity))

/-- A deficit u/7 absorbs the larger of the two odd-reference corrections. -/
theorem seventh_absorbs_correction {k h : ℝ} (hk : 5 ≤ k) (hh : 3 ≤ h) :
    1853 / (16 * (96 * k ^ 2 - 109)) < (h / k) ^ 2 / 7 := by
  have hk2 : 25 ≤ k ^ 2 := by nlinarith [sq_nonneg (k - 5)]
  have hh2 : 9 ≤ h ^ 2 := by nlinarith [sq_nonneg (h - 3)]
  have hd : 0 < 96 * k ^ 2 - 109 := by linarith
  have hk7 : 0 < 7 * k ^ 2 := by positivity
  calc
    _ < 9 / (7 * k ^ 2) := by
      apply (div_lt_div_iff₀ (mul_pos (by norm_num) hd) hk7).2
      nlinarith only [hk2]
    _ ≤ h ^ 2 / (7 * k ^ 2) := div_le_div_of_nonneg_right hh2 hk7.le
    _ = _ := by rw [div_pow]; ring

/-- Arithmetic behind the improved Riccati-gap comparison. -/
theorem initial_gap_margin {u H a rho d : ℝ}
    (hu : 0 ≤ u) (hu4 : u ≤ 1 / 4) (ha : 0 ≤ a)
    (hrho : rho ≤ 1 + u / 40) (hd : d ≤ 80 * u / 77)
    (hcompare : (1 - d) * H ≤ rho * a) :
    H - a ≤ 3277 / 2280 * a * u := by
  by_cases hgap : H - a ≤ 0
  · exact hgap.trans (by positivity)
  · have hg : 0 ≤ H - a := le_of_lt (lt_of_not_ge hgap)
    have hdmax : d ≤ 20 / 77 := by linarith
    have hprod1 := mul_le_mul_of_nonneg_right hrho ha
    have hprod2 := mul_le_mul_of_nonneg_right hd ha
    have hprod3 := mul_le_mul_of_nonneg_right hdmax hg
    nlinarith only [hcompare, hprod1, hprod2, hprod3]

end BLN.UniformRefinement
