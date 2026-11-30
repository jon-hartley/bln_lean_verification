import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic cancellation and sign in the BLN logarithmic-slope argument

The rational expressions below are the ones obtained after substituting the
Riccati equation and the logarithmic derivative of the moment polynomial into
the proposed formula for the logarithmic slope derivative. This module proves
the exact cancellation and its strict sign under explicit mean bounds.

It does not derive the moment-polynomial identities from integrals, identify
`slopeLogExpression` with an actual logarithmic derivative, or prove the
coefficient-ratio bounds for the mean. Those analytic identifications and bounds
remain outside this module or explicit hypotheses.
-/

noncomputable section

namespace BLN

def slopeQuadratic (r μ : ℝ) : ℝ := μ ^ 2 - 2 * r * μ + 1

/-- The derivative prescribed by the Riccati equation. -/
def slopeRiccati (k h r μ : ℝ) : ℝ :=
  ((k - h) + 2 * h * r * μ - (k + h) * μ ^ 2) / (1 - r ^ 2)

/-- The prescribed logarithmic derivative of the moment polynomial. -/
def slopeMomentQuotient (k h r μ : ℝ) : ℝ :=
  ((k + h) * μ - k - h * r) / (1 - r ^ 2)

/-- The expression obtained by formally differentiating the closed slope
formula and substituting the two rational expressions above. -/
def slopeLogExpression (k h r μ : ℝ) : ℝ :=
  slopeMomentQuotient k h r μ + (k - h) * slopeRiccati k h r μ / μ +
    (k - 1 / 2) *
      (-1 / (1 - r) -
        (2 * (μ - r) * slopeRiccati k h r μ - 2 * μ) / slopeQuadratic r μ)

/-- The central cancellation is an exact rational identity. No sign or
integrality hypothesis is needed, only the displayed nonzero denominators. -/
theorem slope_log_identity {k h r μ : ℝ}
    (hc : 1 - r ^ 2 ≠ 0) (hv : 1 - r ≠ 0)
    (hμ : μ ≠ 0) (hQ : slopeQuadratic r μ ≠ 0) :
    (1 - r ^ 2) * μ * slopeQuadratic r μ * slopeLogExpression k h r μ =
      ((1 - r ^ 2) * slopeRiccati k h r μ) ^ 2 -
        (2 * k - 1 / 2) * (1 + r) * μ * (1 - μ) ^ 2 := by
  dsimp [slopeLogExpression, slopeMomentQuotient, slopeRiccati,
    slopeQuadratic] at hQ ⊢
  field_simp [hc, hv, hμ, hQ]
  ring

/-- Positivity of the scalar factor appearing in the derivative identity. -/
theorem slope_scalar_positive {r : ℝ} (hr_lower : -1 < r) (hr_upper : r < 1) :
    0 < 1 - r ^ 2 := by
  have hp := mul_pos (show 0 < 1 - r by linarith)
    (show 0 < 1 + r by linarith)
  nlinarith

/-- The quadratic is positive in the parameter range used by the proof. -/
theorem slope_quadratic_positive {r μ : ℝ} (hr : r < 1) (hμ : 0 < μ) :
    0 < slopeQuadratic r μ := by
  have hp : 0 < 2 * (1 - r) * μ :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hμ
  dsimp [slopeQuadratic]
  nlinarith [sq_nonneg (1 - μ)]

/-- The negative coefficient dominates `1+r` under the reciprocal mean bound.
The stated dimension hypothesis agrees with the analytic application. -/
theorem slope_coefficient_gap {k r μ : ℝ}
    (hk : 4 ≤ k) (hr : r < 1) (hμ : 0 < μ)
    (hmean : 1 ≤ (k - 1) * μ) :
    1 + r < (2 * k - 1 / 2) * μ := by
  have hkpos : 0 < 2 * k - 1 / 2 := by linarith
  nlinarith [hkpos]

/-- Strict negativity of the numerator in the logarithmic-slope identity.
Here `δ` is arbitrary: its only derivative-related assumptions are its
nonnegativity and the explicitly stated coefficient-ratio upper bound. -/
theorem slope_rhs_negative {k r μ δ : ℝ}
    (hk : 4 ≤ k) (hr_lower : -1 < r) (hr_upper : r < 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hmean : 1 ≤ (k - 1) * μ)
    (hδ : 0 ≤ δ) (hbound : (1 - r) * δ ≤ 1 - μ) :
    ((1 - r ^ 2) * δ) ^ 2 -
      (2 * k - 1 / 2) * (1 + r) * μ * (1 - μ) ^ 2 < 0 := by
  have hc := slope_scalar_positive hr_lower hr_upper
  have hrp : 0 < 1 + r := by linarith
  have hd : 0 < 1 - μ := by linarith
  have hleft : 0 ≤ (1 - r ^ 2) * δ := mul_nonneg hc.le hδ
  have hright : 0 ≤ (1 + r) * (1 - μ) := mul_nonneg hrp.le hd.le
  have hlinear : (1 - r ^ 2) * δ ≤ (1 + r) * (1 - μ) := by
    have hm := mul_le_mul_of_nonneg_left hbound hrp.le
    nlinarith only [hm]
  have hsquare : ((1 - r ^ 2) * δ) ^ 2 ≤ ((1 + r) * (1 - μ)) ^ 2 :=
    (sq_le_sq₀ hleft hright).2 hlinear
  have hgap := slope_coefficient_gap hk hr_upper hμ₀ hmean
  have hcoefficient : (1 + r) ^ 2 < (2 * k - 1 / 2) * (1 + r) * μ := by
    have hm := mul_lt_mul_of_pos_right hgap hrp
    nlinarith only [hm]
  have hstrict : ((1 + r) * (1 - μ)) ^ 2 <
      (2 * k - 1 / 2) * (1 + r) * μ * (1 - μ) ^ 2 := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right hcoefficient (pow_pos hd 2)
  linarith

/-- Strict negativity of the rational logarithmic-slope expression after the
Riccati substitution. Its interpretation as an actual logarithmic derivative
requires the additional analytic identities described in the module header. -/
theorem slope_log_expression_negative {k h r μ : ℝ}
    (hk : 4 ≤ k) (hr_lower : -1 < r) (hr_upper : r < 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hmean : 1 ≤ (k - 1) * μ)
    (hδ : 0 ≤ slopeRiccati k h r μ)
    (hbound : (1 - r) * slopeRiccati k h r μ ≤ 1 - μ) :
    slopeLogExpression k h r μ < 0 := by
  have hc := slope_scalar_positive hr_lower hr_upper
  have hv : 0 < 1 - r := by linarith
  have hQ := slope_quadratic_positive hr_upper hμ₀
  have hidentity := slope_log_identity (k := k) (h := h)
    (ne_of_gt hc) (ne_of_gt hv) (ne_of_gt hμ₀) (ne_of_gt hQ)
  have hrhs := slope_rhs_negative hk hr_lower hr_upper hμ₀ hμ₁ hmean hδ hbound
  have hproduct : (1 - r ^ 2) * μ * slopeQuadratic r μ *
      slopeLogExpression k h r μ < 0 := by
    rw [hidentity]
    exact hrhs
  have hfactor : 0 < (1 - r ^ 2) * μ * slopeQuadratic r μ :=
    mul_pos (mul_pos hc hμ₀) hQ
  by_contra hnot
  have hnonneg := mul_nonneg hfactor.le (le_of_not_gt hnot)
  linarith

end BLN
