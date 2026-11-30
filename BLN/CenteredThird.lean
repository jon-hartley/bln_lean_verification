import BLN.CenteredEstimates

/-! # A quantitative lower bound at parameter one third -/

namespace BLN.Analytic

noncomputable section

open Set MeasureTheory

theorem centeredBeta_lt_one {k : ℕ} (hk : 4 ≤ k) : centeredBeta k < 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [centeredBeta_eq_betaValue (by norm_num : 0 < 4)]
      norm_num [BLN.Reference.betaValue, List.range_succ, List.foldl]
  | succ k hk ih =>
      rw [centeredBeta_succ k (by omega)]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      apply (div_lt_iff₀ (show 0 < 2 * (k : ℝ) + 1 by positivity)).2
      have hm := mul_lt_mul_of_pos_right ih (show 0 < 2 * (k : ℝ) by positivity)
      linarith

/-- A complementary primitive estimate follows by comparing the exact
derivative of `(z²−1)^k` with a constant multiple of the integrand. -/
theorem insidePrimitive_lower {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 1 ≤ z) :
    (z ^ 2 - 1) ^ k / (2 * (k : ℝ) * z) ≤ insidePrimitive k z := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hzpos : 0 < z := by linarith
  have hc : Continuous (fun t : ℝ => (t ^ 2 - 1) ^ (k - 1)) :=
    ((continuous_id.pow 2).sub continuous_const).pow (k - 1)
  have hleft : Continuous (fun t : ℝ => 2 * (k : ℝ) * t * (t ^ 2 - 1) ^ (k - 1)) :=
    ((continuous_const.mul continuous_id).mul hc)
  have hright : Continuous (fun t : ℝ => (2 * (k : ℝ) * z) * (t ^ 2 - 1) ^ (k - 1)) :=
    continuous_const.mul hc
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ k)
      (2 * (k : ℝ) * t * (t ^ 2 - 1) ^ (k - 1)) t := by
    intro t
    convert ((hasDerivAt_pow 2 t).sub_const 1).pow k using 1
    norm_num
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hleft.intervalIntegrable 1 z)
  norm_num only [one_pow, sub_self, zero_pow (Nat.ne_of_gt hk), sub_zero] at hftc
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hz (hleft.intervalIntegrable 1 z)
    (hright.intervalIntegrable 1 z) (fun t ht => by
      have htbase : 0 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
      have hp := mul_nonneg (show 0 ≤ 2 * (k : ℝ) by positivity)
        (pow_nonneg htbase (k - 1))
      have hm := mul_le_mul_of_nonneg_right ht.2 hp
      nlinarith only [hm])
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) * z)).2
  simpa only [insidePrimitive, mul_comm] using hmono

theorem power_two_ge_linear {k : ℕ} (hk : 5 ≤ k) :
    (32 : ℝ) * (k : ℝ) ≤ 5 * (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ, Nat.cast_succ]
      have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith only [ih, hkR]

/-- The actual centered obstruction at one third is uniformly above
eight fifths once the dimension is at least five. -/
theorem centered_obstruction_at_third_gt {k : ℕ} (hk : 5 ≤ k) :
    (8 / 5 : ℝ) < obstruction k 0 (1 / 3) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hz : 1 ≤ Real.sqrt (3 : ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hzpos : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hzlt : Real.sqrt (3 : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hA := insidePrimitive_lower (k := k) (by omega) hz
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hA
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num] at hA
  have hpower : (8 / 5 : ℝ) ≤ (2 : ℝ) ^ k / (4 * (k : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have hb := power_two_ge_linear hk
    linarith only [hb]
  have hden : (2 : ℝ) ^ k / (4 * (k : ℝ)) <
      (2 : ℝ) ^ k / (2 * (k : ℝ) * Real.sqrt 3) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    have hm := mul_lt_mul_of_pos_left hzlt (show 0 < 2 * (k : ℝ) by positivity)
    nlinarith only [hm]
  have hApos : 0 < insidePrimitive k (Real.sqrt 3) :=
    lt_of_lt_of_le (by positivity) hA
  have hnorm : insidePrimitive k (Real.sqrt 3) ≤
      insidePrimitive k (Real.sqrt 3) / centeredBeta k := by
    apply (le_div_iff₀ (centeredBeta_pos k)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (centeredBeta_lt_one (by omega : 4 ≤ k)).le hApos.le
  have heq : obstruction k 0 (1 / 3) = insidePrimitive k (Real.sqrt 3) / centeredBeta k := by
    rw [centered_obstruction_eq (by omega : 0 < k) (by norm_num) (by norm_num),
      centered_upper_eq_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  exact (hpower.trans_lt hden).trans_le (hA.trans hnorm)

end

end BLN.Analytic
