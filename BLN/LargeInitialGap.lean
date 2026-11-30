import BLN.CenteredEstimates

/-!
# The two large-imbalance regimes of the initial-gap estimate

These inequalities apply to the actual obstruction integrals. Physical
parity converts the dimension and imbalance into endpoint multiplicities,
so right-angle transport contraction compares with the centered reference
in dimension `k-h`. No beta contraction assumption is used.
-/

namespace BLN.Analytic

noncomputable section

/-- Physical parity identifies the smaller-endpoint centered reference
appearing in the actual right-angle contraction. -/
theorem obstruction_at_zero_le_smaller_center {k h : ℕ}
    (hk : 2 ≤ k) (hh : h ≤ k - 2) (hparity : h % 2 = k % 2) :
    obstruction k h 0 ≤ obstruction (k - h) 0 0 := by
  let p : ℕ := (k - h) / 2
  let q : ℕ := k - p
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hpq : p ≤ q := by dsimp [p, q]; omega
  have hsum : p + q = k := by dsimp [p, q]; omega
  have hdiff : q - p = h := by dsimp [p, q]; omega
  have hcenter : 2 * p = k - h := by dsimp [p]; omega
  have h := rightAngle_obstruction_le_center hp hpq
  simpa only [hsum, hdiff, hcenter] using h

/-- In the intermediate regime the remaining centered dimension exceeds
32. Its actual square-root bound is therefore below one sixteenth. -/
theorem intermediate_initial_value_lt_sixteenth {k h : ℕ}
    (hk : 128 ≤ k) (hh : h ≤ k - 2) (hparity : h % 2 = k % 2)
    (hsquare : ((h : ℝ) / (k : ℝ)) ^ 2 ≤ 1 / 2) :
    obstruction k h 0 < 1 / 16 := by
  have hkreal : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hx : (h : ℝ) / (k : ℝ) < 3 / 4 := by
    nlinarith [sq_nonneg ((h : ℝ) / (k : ℝ) - 3 / 4)]
  have hhreal : (h : ℝ) < (3 / 4) * (k : ℝ) := (div_lt_iff₀ hkpos).1 hx
  have hm : (32 : ℝ) < ((k - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : h ≤ k)]
    linarith
  have hmn : 0 < k - h := by omega
  have hs : 8 < Real.sqrt (Real.pi * ((k - h : ℕ) : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.pi_gt_three]
  calc
    obstruction k h 0 ≤ obstruction (k - h) 0 0 :=
      obstruction_at_zero_le_smaller_center (by omega) hh hparity
    _ ≤ 1 / (2 * Real.sqrt (Real.pi * ((k - h : ℕ) : ℝ))) :=
      centered_obstruction_at_zero_upper hmn
    _ < 1 / 16 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.pi * ((k - h : ℕ) : ℝ)))).2
      linarith

/-- Both large-imbalance regimes of the initial gap, including the
boundary `h/k = 1/2`. -/
theorem large_initial_gap {k h : ℕ}
    (hk : 128 ≤ k) (hh : h ≤ k - 2) (hparity : h % 2 = k % 2)
    (hlarge : 1 / 2 ≤ (h : ℝ) / (k : ℝ)) :
    obstruction k h 0 - obstruction k 0 0 < ((h : ℝ) / (k : ℝ)) ^ 2 / 4 := by
  have hcenter : 0 < obstruction k 0 0 :=
    obstruction_pos (by omega : 0 < k) (by norm_num) (by norm_num)
  by_cases hsquare : ((h : ℝ) / (k : ℝ)) ^ 2 ≤ 1 / 2
  · have hsmall := intermediate_initial_value_lt_sixteenth hk hh hparity hsquare
    have hsq : (1 / 4 : ℝ) ≤ ((h : ℝ) / (k : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((h : ℝ) / (k : ℝ) - 1 / 2)]
    linarith
  · have hsmall := obstruction_at_zero_lt_eighth (by omega : 4 ≤ k) hh hparity
    have hsq : (1 / 2 : ℝ) < ((h : ℝ) / (k : ℝ)) ^ 2 := lt_of_not_ge hsquare
    linarith

end

end BLN.Analytic
