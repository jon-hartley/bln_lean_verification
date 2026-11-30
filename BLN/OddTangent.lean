import BLN.OddComparison
import BLN.SlopeComparison

/-! # Actual tangent comparison with the physical odd reference -/

namespace BLN.Analytic

noncomputable section

open Set

theorem relativeSlope_pos {k h : ℕ} (hk : 5 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 0 < relativeSlope k h r :=
  div_pos (slope_pos (by omega) (by omega) hrlo hrhi)
    (slope_pos (by omega) (by omega) hrlo hrhi)

theorem obstruction_hasDerivAt_relative {k h : ℕ} (hk : 5 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (obstruction k h) (relativeSlope k h r * obstructionDerivative k 1 r) r := by
  have hd := obstruction_hasDerivAt_slope (k := k) (h := h) (by omega) hh hrlo hrhi
  apply hd.congr_deriv
  rw [obstructionDerivative_eq_slope_mul_centered (k := k) (h := 1) (by omega) (by omega) hrlo hrhi]
  have hs := (slope_pos (k := k) (h := 1) (by omega) (by omega) hrlo hrhi).ne'
  unfold relativeSlope
  field_simp
  ring

theorem obstruction_odd_tangent {k h : ℕ} (hk : 5 ≤ k) (hh0 : 3 ≤ h)
    (hh : h ≤ k - 2) {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1 / 3) (hab : a ≤ b) :
    obstruction k h b ≤ obstruction k h a + relativeSlope k h a *
      (obstruction k 1 b - obstruction k 1 a) := by
  have hmem : ∀ r ∈ Icc a b, r ∈ Ioc (-1) (1 / 3) := by
    intro r hr
    exact ⟨lt_of_lt_of_le ha hr.1, hr.2.trans hb⟩
  apply BLN.tangent_of_antitone_ratio (Gprime := obstructionDerivative k 1) hab
  · intro r hr
    exact obstruction_hasDerivAt_relative hk hh (hmem r hr).1 (by linarith [(hmem r hr).2])
  · intro r hr
    exact obstruction_hasDerivAt (by omega) (by omega) (hmem r hr).1
      (by linarith [(hmem r hr).2])
  · intro r hr
    exact (obstructionDerivative_pos (by omega) (by omega) (hmem r hr).1
      (by linarith [(hmem r hr).2])).le
  · intro x hx y hy hxy
    exact (relativeSlope_strictAnti hk hh0 hh).antitoneOn (hmem x hx) (hmem y hy) hxy

def oddTangent (k h : ℕ) (r : ℝ) : ℝ :=
  obstruction k h r + relativeSlope k h r * (1 - obstruction k 1 r)

theorem below_odd_root_of_tangent {k h : ℕ} (hk : 5 ≤ k) (hh0 : 3 ≤ h)
    (hh : h ≤ k - 2) {t r : ℝ}
    (htlo : -1 < t) (hthi : t < 1) (hrlo : -1 < r) (hrthird : r ≤ 1 / 3)
    (htsafe : obstruction k 1 t < 1) (htangent : oddTangent k h t < 1)
    (hroot : obstruction k 1 r = 1) : obstruction k h r < 1 := by
  have hrhi : r < 1 := by linarith
  have htr : t < r := by
    by_contra hn
    have hrt : r ≤ t := le_of_not_gt hn
    have hv := (obstruction_strictMono (k := k) (h := 1) (by omega) (by omega)).monotoneOn
      ⟨hrlo, hrhi⟩ ⟨htlo, hthi⟩ hrt
    rw [hroot] at hv
    linarith
  have hv := obstruction_odd_tangent hk hh0 hh htlo hrthird htr.le
  rw [hroot] at hv
  exact hv.trans_lt htangent

theorem oddTangent_le_centered_correction {k h : ℕ} (hk : 5 ≤ k)
    (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    oddTangent k h r ≤ centeredTangent k h r + slope k h r * (1 / slope k 1 r - 1) := by
  apply BLN.odd_reference_tangent_transfer
    (slope_pos (by omega) (by omega) hrlo hrhi).le
    (slope_pos (by omega) (by omega) hrlo hrhi)
    (obstruction_ge_slope_mul_centered (by omega) (by omega) (by omega) hrlo hrhi)

end

end BLN.Analytic
