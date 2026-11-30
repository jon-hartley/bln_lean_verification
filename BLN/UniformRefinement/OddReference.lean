import BLN.OddSlopeBounds

/-!
# Improved odd-reference logarithmic bound
Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
The argument reuses the proved logarithmic formula from the original project.
-/
namespace BLN.Analytic
noncomputable section
open Set Filter
open scoped Topology

theorem refined_log_slope_one_at_safe_lower {k : ℕ} (hk : 5 ≤ k) :
    -109 / (96 * (k : ℝ) ^ 2) ≤ Real.log (slope k 1 (1 / (k : ℝ))) := by
  let e : ℝ := 1 / (k : ℝ)
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have he : 0 < e := one_div_pos.2 hkpos
  have hehalf : e ≤ 1 / 2 := (div_le_iff₀ hkpos).2 (by linarith)
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hehalf)]
  have hminus : 0 < 1 - e ^ 2 := by linarith
  have hhalf : 0 < 1 - e ^ 2 / 2 := by linarith
  have hlog0 : -e ^ 2 / (1 - e ^ 2) ≤ Real.log (1 - e ^ 2) := by
    have h := Real.one_sub_inv_le_log_of_pos hminus
    have heq : 1 - (1 - e ^ 2)⁻¹ = -e ^ 2 / (1 - e ^ 2) := by field_simp
    simpa only [heq] using h
  have hlogRatio : -e ^ 2 / (2 * (1 - e ^ 2)) ≤
      Real.log (1 - e ^ 2) - Real.log (1 - e ^ 2 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hminus hhalf)
    rw [Real.log_div hminus.ne' hhalf.ne'] at h
    have heq : 1 - ((1 - e ^ 2) / (1 - e ^ 2 / 2))⁻¹ =
        -e ^ 2 / (2 * (1 - e ^ 2)) := by field_simp; ring
    simpa only [heq] using h
  have hlogPlus := log_one_add_lower_quadratic he.le
  have hweighted := mul_le_mul_of_nonneg_left hlogRatio (show 0 ≤ (k : ℝ) - 1 / 2 by linarith)
  have hbound : -e ^ 2 / (1 - e ^ 2) + e / 2 - e ^ 2 / 4 -
      ((k : ℝ) - 1 / 2) * e ^ 2 / (2 * (1 - e ^ 2)) ≤
        Real.log (slope k 1 (1 / (k : ℝ))) := by
    rw [log_slope_one_at_safe_formula (by omega : 4 ≤ k)]
    change _ ≤ Real.log (1 - e ^ 2) + (1 / 2) * Real.log (1 + e) +
      ((k : ℝ) - 1 / 2) * (Real.log (1 - e ^ 2) - Real.log (1 - e ^ 2 / 2))
    linear_combination hlog0 + (1 / 2) * hlogPlus + hweighted
  have hke : (k : ℝ) * e = 1 := by dsimp [e]; field_simp
  have hke2 : (k : ℝ) * e ^ 2 = e := by
    calc
      _ = ((k : ℝ) * e) * e := by ring
      _ = e := by rw [hke, one_mul]
  have heq : -e ^ 2 / (1 - e ^ 2) + e / 2 - e ^ 2 / 4 -
      ((k : ℝ) - 1 / 2) * e ^ 2 / (2 * (1 - e ^ 2)) =
        -e ^ 2 * (1 + e / 2 - e ^ 2 / 4) / (1 - e ^ 2) := by
    have hterm : ((k : ℝ) - 1 / 2) * e ^ 2 = e - e ^ 2 / 2 := by nlinarith only [hke2]
    rw [hterm]
    field_simp [hminus.ne']
    ring
  rw [heq] at hbound
  have he5 : e ≤ 1 / 5 := (div_le_iff₀ hkpos).2 (by linarith)
  have hco : 0 ≤ 109 * (1 - e ^ 2) - 96 * (1 + e / 2 - e ^ 2 / 4) := by
    calc
      _ = (1 - 5 * e) * (13 + 17 * e) := by ring
      _ ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have hlower : -109 * e ^ 2 / 96 ≤ -e ^ 2 * (1 + e / 2 - e ^ 2 / 4) / (1 - e ^ 2) := by
    apply (le_div_iff₀ hminus).2
    nlinarith only [mul_nonneg (sq_nonneg e) hco]
  have hfinal := le_trans hlower hbound
  convert hfinal using 1
  dsimp [e]
  ring

/-- Actual odd-reference slope lower bound at the safe parameter. -/
theorem refined_slope_one_at_safe_lower {k : ℕ} (hk : 5 ≤ k) :
    1 - 109 / (96 * (k : ℝ) ^ 2) ≤ slope k 1 (1 / (k : ℝ)) := by
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr0 : 0 < 1 / (k : ℝ) := one_div_pos.2 hkpos
  have hr1 : 1 / (k : ℝ) < 1 := (div_lt_one hkpos).2 (by linarith)
  have hpos := slope_pos (k := k) (h := 1) (by omega) (by omega) (by linarith) hr1
  have hu := Real.log_le_sub_one_of_pos hpos
  have hl := refined_log_slope_one_at_safe_lower hk
  have hneg : -109 / (96 * (k : ℝ) ^ 2) = -(109 / (96 * (k : ℝ) ^ 2)) := by ring
  rw [hneg] at hl
  set s := slope k 1 (1 / (k : ℝ)) with hs
  set a := 109 / (96 * (k : ℝ) ^ 2) with ha
  linarith


end
end BLN.Analytic
