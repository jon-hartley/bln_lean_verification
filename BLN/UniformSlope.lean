import BLN.SlopeDecay
import BLN.SlopeMonotonicity
import BLN.DecayComparison

/-! # Uniform decay estimate for the actual slope -/

namespace BLN.Analytic

noncomputable section

open Set

theorem uniform_log_slope_decay {k h : ℕ} (hk : 128 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {r : ℝ} (hr0 : 0 ≤ r) (hrtau : r ≤ 1 / (k : ℝ)) :
    (37 / 20) * (k : ℝ) * (1 - Real.sqrt (1 - ((h : ℝ) / (k : ℝ)) ^ 2)) ≤
      -BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 1 / (k : ℝ) < 1 := (div_lt_one hkpos).2 (by exact_mod_cast (show 1 < k by omega))
  have hrlo : -1 < r := by linarith
  have hrhi : r < 1 := hrtau.trans_lt ht
  have hm : Real.sqrt (2 / (3 * ((k : ℝ) - 1))) ≤ mean k h r := by
    apply (mean_at_zero_uniform_lower (by omega : 4 ≤ k) hh).trans
    exact (BLN.PositiveCoefficients.mean_strictMonoOn (by omega) hh0 (by omega)).monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨hrlo, hrhi⟩ hr0
  apply uniform_negative_log_slope (by exact_mod_cast hk) (Nat.cast_nonneg h)
    (by exact_mod_cast (show h ≤ k by omega)) hr0 hrtau
    (mean_le_one (by omega) (by omega) hrlo hrhi) hm
  · exact (meanPrime_pos (by omega) hh0 (by omega) hrlo hrhi).le
  · exact meanPrime_deficit_bound (by omega) hh0 hh hrlo hrhi

/-- The manuscript's decay estimate at `1/k`, proved for the actual
moment-integral derivative ratio in every dimension at least 128. -/
theorem slope_at_safe_bound {k h : ℕ} (hk : 128 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) :
    slope k h (1 / (k : ℝ)) ≤ 1 - 3 * ((h : ℝ) / (k : ℝ)) ^ 2 / 4 := by
  let t : ℝ := 1 / (k : ℝ)
  let x : ℝ := (h : ℝ) / (k : ℝ)
  let C : ℝ := (37 / 20) * (k : ℝ) * (1 - Real.sqrt (1 - x ^ 2))
  let H : ℝ → ℝ := fun r => Real.log (slope k h r) + C * r
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := div_pos (by norm_num) hkpos
  have ht1 : t < 1 := (div_lt_one hkpos).2 (by exact_mod_cast (show 1 < k by omega))
  have hmem : ∀ r ∈ Icc 0 t, r ∈ Ioo (-1) 1 := by
    intro r hr
    exact ⟨by linarith [hr.1], hr.2.trans_lt ht1⟩
  have hd : ∀ r ∈ Icc 0 t, HasDerivAt H
      (BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) + C) r := by
    intro r hr
    simpa only [mul_one, id_eq] using (log_slope_hasDerivAt (by omega) hh (hmem r hr).1 (hmem r hr).2).add
      ((hasDerivAt_id r).const_mul C)
  have hanti : AntitoneOn H (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro r hr
      exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hd r hr').deriv]
      have hb := uniform_log_slope_decay hk hh0 hh hr'.1 hr'.2
      change C ≤ -BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) at hb
      linarith
  have hval := hanti ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
  have hCt : C * t = (37 / 20) * (1 - Real.sqrt (1 - x ^ 2)) := by
    dsimp [C, t]
    field_simp [hkpos.ne']
    ring
  change Real.log (slope k h t) + C * t ≤ Real.log (slope k h 0) + C * 0 at hval
  rw [hCt, mul_zero, add_zero] at hval
  have hzero := log_slope_at_zero_lt (by omega : 4 ≤ k) hh0 hh
  change Real.log (slope k h 0) < x ^ 2 / 32 at hzero
  have hlog : Real.log (slope k h t) ≤
      x ^ 2 / 16 - (37 / 20) * (1 - Real.sqrt (1 - x ^ 2)) := by
    nlinarith only [hval, hzero, sq_nonneg x]
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg h) hkpos.le
  have hx1 : x < 1 := (div_lt_one hkpos).2 (by exact_mod_cast (show h < k by omega))
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hnumeric := BLN.sqrt_log_decay_comparison (sq_nonneg x) hx2
  have hright : 0 < 1 - 3 * x ^ 2 / 4 := by nlinarith
  exact (Real.log_le_log_iff
    (slope_pos (by omega) (by omega) (by linarith : -1 < t) ht1) hright).1
      (hlog.trans hnumeric)

end

end BLN.Analytic
