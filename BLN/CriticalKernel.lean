import BLN.PowerWeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A direct pointwise comparison before the critical parameter

This module proves an inequality for the actual projective quadratic and its
real powers. If `2*K*r ≤ μ`, `0 < μ ≤ 1`, and `K ≥ 1/2`, the inner kernel is
bounded by the outer kernel on `0 < x < μ`. For nonpositive `r` the comparison
is immediate from the quadratic ordering. For nonnegative `r`, an actual
logarithmic ratio is proved monotone by its explicitly verified derivative.

The result contains no assumed gamma estimate, moment derivative identity, or
critical-root lower bound. Turning it into a strict integral comparison uses
the positive outer tail and is a separate integration argument.
-/

namespace BLN.Analytic

noncomputable section

open Set

def criticalLogRatio (K r μ x : ℝ) : ℝ :=
  Real.log (μ + x) - Real.log (μ - x) -
    K * (Real.log (Q (-r) x) - Real.log (Q r x))

def criticalLogDerivative (K r μ x : ℝ) : ℝ :=
  2 * μ / (μ ^ 2 - x ^ 2) -
    4 * K * r * (1 - x ^ 2) / (Q r x * Q (-r) x)

/-- The exact derivative of the actual logarithmic kernel ratio. -/
theorem criticalLogRatio_hasDerivAt {K r μ x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hμ : 0 < μ)
    (hx0 : 0 ≤ x) (hxμ : x < μ) :
    HasDerivAt (criticalLogRatio K r μ) (criticalLogDerivative K r μ x) x := by
  have hp : 0 < μ + x := add_pos_of_pos_of_nonneg hμ hx0
  have hm : 0 < μ - x := by linarith
  have hdiff : 0 < μ ^ 2 - x ^ 2 := by
    have h := mul_pos hm hp
    nlinarith only [h]
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  have hQneg : 0 < Q (-r) x := Q_pos (by linarith) (by linarith)
  have hd := ((((hasDerivAt_id x).const_add μ).log
    (by simpa only [id_eq] using hp.ne')).sub
    (((hasDerivAt_id x).const_sub μ).log
      (by simpa only [id_eq] using hm.ne'))).sub
    ((((Q_hasDerivAt (-r) x).log hQneg.ne').sub
      ((Q_hasDerivAt r x).log hQ.ne')).const_mul K)
  convert hd using 1
  dsimp [criticalLogDerivative]
  field_simp [hp.ne', hm.ne', hdiff.ne', hQ.ne', hQneg.ne']
  dsimp [Q]
  ring

/-- The polynomial comparison that controls the positive-parameter case. -/
theorem critical_quadratic_product_bound {r μ x : ℝ}
    (hr0 : 0 ≤ r) (hrμ : r ≤ μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (μ ^ 2 - x ^ 2) * (1 - x ^ 2) ≤ Q r x * Q (-r) x := by
  have hμsq : μ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hμ0 (by norm_num : (0 : ℝ) ≤ 1)).2 hμ1
  have hrsq : r ^ 2 ≤ μ ^ 2 := (sq_le_sq₀ hr0 hμ0).2 hrμ
  have hc : 0 ≤ 3 + μ ^ 2 - 4 * r ^ 2 := by linarith
  have hp := mul_nonneg (sq_nonneg x) hc
  dsimp [Q]
  nlinarith only [hμsq, hp]

/-- Nonnegativity of the verified logarithmic derivative. -/
theorem criticalLogDerivative_nonneg {K r μ x : ℝ}
    (hK : 1 / 2 ≤ K) (hrlo : -1 < r) (hrhi : r < 1) (hr0 : 0 ≤ r)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hbound : 2 * K * r ≤ μ)
    (hx0 : 0 ≤ x) (hxμ : x < μ) :
    0 ≤ criticalLogDerivative K r μ x := by
  have hp : 0 < μ + x := add_pos_of_pos_of_nonneg hμ0 hx0
  have hm : 0 < μ - x := by linarith
  have hdiff : 0 < μ ^ 2 - x ^ 2 := by
    have h := mul_pos hm hp
    nlinarith only [h]
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  have hQneg : 0 < Q (-r) x := Q_pos (by linarith) (by linarith)
  have hQprod : 0 < Q r x * Q (-r) x := mul_pos hQ hQneg
  have hrμ : r ≤ μ := by
    have h := mul_nonneg (show 0 ≤ 2 * K - 1 by linarith) hr0
    nlinarith only [h, hbound]
  have hx1 : x ≤ 1 := by linarith
  have hxsq : x ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hx0 (by norm_num : (0 : ℝ) ≤ 1)).2 hx1
  have hfac : 0 ≤ (1 - x ^ 2) * (μ ^ 2 - x ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hxsq) hdiff.le
  have h₁ := mul_le_mul_of_nonneg_right hbound hfac
  have h₂ := mul_le_mul_of_nonneg_left
    (critical_quadratic_product_bound (x := x) hr0 hrμ hμ0.le hμ1)
    (show 0 ≤ 2 * μ by linarith)
  have hfrac : 4 * K * r * (1 - x ^ 2) / (Q r x * Q (-r) x) ≤
      2 * μ / (μ ^ 2 - x ^ 2) := by
    apply (div_le_div_iff₀ hQprod hdiff).2
    nlinarith only [h₁, h₂]
  dsimp [criticalLogDerivative]
  linarith only [hfrac]

/-- The actual logarithmic ratio is nonnegative on the inner interval. -/
theorem criticalLogRatio_nonneg {K r μ x : ℝ}
    (hK : 1 / 2 ≤ K) (hrlo : -1 < r) (hrhi : r < 1) (hr0 : 0 ≤ r)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hbound : 2 * K * r ≤ μ)
    (hx0 : 0 ≤ x) (hxμ : x < μ) :
    0 ≤ criticalLogRatio K r μ x := by
  have hmono : MonotoneOn (criticalLogRatio K r μ) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (f' := criticalLogDerivative K r μ)
    · intro y hy
      exact (criticalLogRatio_hasDerivAt hrlo hrhi hμ0 hy.1
        (lt_of_le_of_lt hy.2 hxμ)).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Icc 0 x := interior_subset hy
      exact (criticalLogRatio_hasDerivAt hrlo hrhi hμ0 hy'.1
        (lt_of_le_of_lt hy'.2 hxμ)).hasDerivWithinAt
    · intro y hy
      have hy' : y ∈ Icc 0 x := interior_subset hy
      exact criticalLogDerivative_nonneg hK hrlo hrhi hr0 hμ0 hμ1 hbound hy'.1
        (lt_of_le_of_lt hy'.2 hxμ)
  have h := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hzero : criticalLogRatio K r μ 0 = 0 := by simp [criticalLogRatio, Q]
  rwa [hzero] at h

/-- Direct comparison of the actual inner and outer projective kernels.
The equality boundary `2*K*r = μ` is included. -/
theorem critical_kernel_comparison {K r μ x : ℝ}
    (hK : 1 / 2 ≤ K) (hrlo : -1 < r) (hrhi : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hbound : 2 * K * r ≤ μ)
    (hx0 : 0 < x) (hxμ : x < μ) :
    (μ - x) * (Q r x) ^ (-K) ≤ (μ + x) * (Q (-r) x) ^ (-K) := by
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  have hQneg : 0 < Q (-r) x := Q_pos (by linarith) (by linarith)
  have hm : 0 < μ - x := by linarith
  have hp : 0 < μ + x := add_pos hμ0 hx0
  by_cases hr0 : 0 ≤ r
  · have hl := criticalLogRatio_nonneg hK hrlo hrhi hr0 hμ0 hμ1 hbound hx0.le hxμ
    have hleft : 0 < (μ - x) * (Q r x) ^ (-K) :=
      mul_pos hm (Real.rpow_pos_of_pos hQ _)
    have hright : 0 < (μ + x) * (Q (-r) x) ^ (-K) :=
      mul_pos hp (Real.rpow_pos_of_pos hQneg _)
    apply (Real.log_le_log_iff hleft hright).1
    rw [Real.log_mul hm.ne' (Real.rpow_pos_of_pos hQ _).ne',
      Real.log_mul hp.ne' (Real.rpow_pos_of_pos hQneg _).ne',
      Real.log_rpow hQ, Real.log_rpow hQneg]
    dsimp [criticalLogRatio] at hl
    nlinarith only [hl]
  · have hrneg : r ≤ 0 := le_of_lt (lt_of_not_ge hr0)
    have horder : Q (-r) x ≤ Q r x := by
      have h := mul_nonpos_of_nonpos_of_nonneg hrneg hx0.le
      dsimp [Q]
      nlinarith only [h]
    have hpow := Real.rpow_le_rpow_of_nonpos hQneg horder
      (show -K ≤ 0 by linarith)
    calc
      (μ - x) * (Q r x) ^ (-K) ≤ (μ - x) * (Q (-r) x) ^ (-K) :=
        mul_le_mul_of_nonneg_left hpow hm.le
      _ ≤ (μ + x) * (Q (-r) x) ^ (-K) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQneg _).le

/-- The same pointwise comparison with the actual natural-power weight. -/
theorem critical_powerWeight_comparison (a : ℕ) {K r μ x : ℝ}
    (hK : 1 / 2 ≤ K) (hrlo : -1 < r) (hrhi : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hbound : 2 * K * r ≤ μ)
    (hx0 : 0 < x) (hxμ : x < μ) :
    (μ - x) * powerWeight a K r x ≤ (μ + x) * powerWeight a K (-r) x := by
  have h := mul_le_mul_of_nonneg_left
    (critical_kernel_comparison hK hrlo hrhi hμ0 hμ1 hbound hx0 hxμ)
    (pow_nonneg hx0.le a)
  dsimp [powerWeight]
  nlinarith only [h]

end

end BLN.Analytic
