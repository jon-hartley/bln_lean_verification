import BLN.SlopeDerivative
import BLN.PositiveCoefficients

/-! # Strict slope monotonicity and actual tangent comparisons -/

namespace BLN.Analytic

noncomputable section

open Set

theorem meanPrime_pos {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    0 < meanPrime k h r := by
  have hd := BLN.PositiveCoefficients.mean_deriv_pos hk hh0 hh hrlo hrhi
  rw [(mean_hasDerivAt hk hh hrlo hrhi).deriv] at hd
  exact hd

theorem meanPrime_deficit_bound {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - r) * meanPrime k h r ≤ 1 - mean k h r := by
  have hd := BLN.PositiveCoefficients.mean_deficit_deriv_bound hk hh0 (by omega : h < k - 1)
    hrlo hrhi
  rw [(mean_hasDerivAt hk (by omega : h ≤ k - 1) hrlo hrhi).deriv] at hd
  exact hd

/-- Every mean bound in this strict logarithmic-slope inequality has been
proved for the concrete moment mean. -/
theorem slope_log_negative {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) < 0 := by
  apply BLN.slope_log_expression_negative (by exact_mod_cast hk) hrlo hrhi
    (mean_pos (by omega) hrlo hrhi)
    (BLN.PositiveCoefficients.mean_lt_one (by omega) hh0 (by omega) hrlo hrhi)
    (BLN.PositiveCoefficients.one_le_k_sub_one_mul_mean (by omega) hh0 (by omega) hrlo hrhi)
  · exact (meanPrime_pos (by omega) hh0 (by omega) hrlo hrhi).le
  · exact meanPrime_deficit_bound (by omega) hh0 hh hrlo hrhi

theorem slope_strictAnti {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) : StrictAntiOn (slope k h) (Ioo (-1) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (-1) 1)
  · intro r hr
    exact (slope_hasDerivAt (by omega) hh hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(slope_hasDerivAt (by omega) hh hr.1 hr.2).deriv]
    exact mul_neg_of_pos_of_neg (slope_pos (by omega) (by omega) hr.1 hr.2)
      (slope_log_negative hk hh0 hh hr.1 hr.2)

/-- Tangent comparison for the actual integrals throughout the parameter
domain, with no derivative or coefficient assumptions remaining. -/
theorem obstruction_centered_tangent {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) :
    obstruction k h b ≤ obstruction k h a + slope k h a *
      (obstruction k 0 b - obstruction k 0 a) := by
  have hmem : ∀ r ∈ Icc a b, r ∈ Ioo (-1) 1 := by
    intro r hr
    exact ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hb⟩
  apply BLN.tangent_of_antitone_ratio (Gprime := obstructionDerivative k 0) hab
  · intro r hr
    exact obstruction_hasDerivAt_slope (by omega) hh (hmem r hr).1 (hmem r hr).2
  · intro r hr
    exact obstruction_hasDerivAt (by omega) (by omega) (hmem r hr).1 (hmem r hr).2
  · intro r hr
    exact (obstructionDerivative_pos (by omega) (by omega) (hmem r hr).1 (hmem r hr).2).le
  · intro x hx y hy hxy
    exact (slope_strictAnti hk hh0 hh).antitoneOn (hmem x hx) (hmem y hy) hxy

def centeredTangent (k h : ℕ) (r : ℝ) : ℝ :=
  obstruction k h r + slope k h r * (1 - obstruction k 0 r)

/-- A concrete tangent certificate suffices for strict comparison at any
centered critical root. This is an implication, not a placeholder axiom. -/
theorem below_centered_root_of_tangent {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) {t r : ℝ}
    (htlo : -1 < t) (hthi : t < 1) (hrlo : -1 < r) (hrhi : r < 1)
    (htsafe : obstruction k 0 t < 1) (htangent : centeredTangent k h t < 1)
    (hroot : obstruction k 0 r = 1) : obstruction k h r < 1 := by
  have htr : t < r := by
    by_contra hn
    have hrt : r ≤ t := le_of_not_gt hn
    have hv := (centered_obstruction_strictMono (k := k) (by omega)).monotoneOn
      ⟨hrlo, hrhi⟩ ⟨htlo, hthi⟩ hrt
    rw [hroot] at hv
    linarith
  have hv := obstruction_centered_tangent hk hh0 hh htlo hrhi htr.le
  rw [hroot] at hv
  exact hv.trans_lt htangent

end

end BLN.Analytic
