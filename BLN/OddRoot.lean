import BLN.CenteredThird
import BLN.OddSlopeBounds

/-! # Location of the actual odd balanced critical root -/

namespace BLN.Analytic

noncomputable section

theorem obstruction_one_at_third_gt_one {k : ℕ} (hk : 5 ≤ k) :
    1 < obstruction k 1 (1 / 3) := by
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hfrac : (4 / 5 : ℝ) ≤ ((k : ℝ) - 1) / (k : ℝ) :=
    (le_div_iff₀ hkpos).2 (by linarith)
  have hcenter := centered_obstruction_at_third_gt hk
  have hproduct := mul_le_mul_of_nonneg_right hfrac (by linarith : 0 ≤ obstruction k 0 (1 / 3))
  have hcomparison := obstruction_one_ge_centered_fraction (k := k) (by omega)
    (r := 1 / 3) (by norm_num) (by norm_num)
  nlinarith only [hcenter, hproduct, hcomparison]

/-- Every actual physical odd balanced critical parameter lies strictly
below one third, within the interval of relative slope monotonicity. -/
theorem odd_critical_root_lt_third {k : ℕ} (hk : 5 ≤ k)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (hroot : obstruction k 1 r = 1) :
    r < 1 / 3 := by
  by_contra hn
  have hle : 1 / 3 ≤ r := le_of_not_gt hn
  have hmono := (obstruction_strictMono (k := k) (h := 1) (by omega) (by omega)).monotoneOn
    (show (1 / 3 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) ⟨hrlo, hrhi⟩ hle
  rw [hroot] at hmono
  have hstrict := obstruction_one_at_third_gt_one hk
  linarith

end

end BLN.Analytic
