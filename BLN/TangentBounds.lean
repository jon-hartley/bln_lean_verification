import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic support for the uniform BLN tangent estimates

This module checks several algebraic implications in Sections 4–7 of the
candidate proof. All estimates involving moment integrals, derivatives, gamma
functions, total variation, and concavity remain explicit hypotheses. The
variables below are arbitrary real numbers; no identification with a geometric
threshold is asserted. Consequently these support lemmas are a partial
formalization, not a Lean proof of the Barvinok–Lee–Novik conjecture.
-/

namespace BLN

/-- The rational product used in the uniform logarithmic-slope estimate. -/
theorem decay_constant_product :
    (37 / 40 : ℝ) < (15449 / 16384 : ℝ) * (127 / 129 : ℝ) := by
  norm_num

/-- Positivity of the quadratic which bounds the derivative numerator of `G`.
The conclusion is valid on all of `ℝ`, so no interval restriction is needed. -/
theorem decay_quadratic_positive (z : ℝ) :
    0 < 74 - 245 * z + 207 * z ^ 2 := by
  nlinarith [sq_nonneg (414 * z - 245)]

/-- Positivity of the cubic derivative numerator on the required interval.
In fact the same argument works whenever `z ≤ 1`. -/
theorem slope_cubic_positive {z : ℝ} (hz : z ≤ 1) :
    0 < 74 - 245 * z + 222 * z ^ 2 - 15 * z ^ 3 := by
  have hp := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)
  nlinarith [decay_quadratic_positive z]

/-- Algebraic assembly of the centered tangent estimate.

`Fh₀`, `F₀`, and `Fτ` represent the unbalanced value at zero and the centered
values at zero and at the tangent point. The hypothesis `hT` is what follows
from the concavity estimate between zero and the tangent point. Every analytic
input is listed explicitly. No lower bound on `ρ₀ - 1` is assumed. -/
theorem uniform_centered_tangent_bound
    {x Fh₀ F₀ Fτ ρ₀ ρτ T : ℝ}
    (hF₀ : 0 ≤ F₀)
    (hF₀τ : F₀ ≤ Fτ)
    (hFτ : Fτ < (1 / 4 : ℝ))
    (hgap : Fh₀ - F₀ < x ^ 2 / 4)
    (hρ₀ : ρ₀ ≤ 1 + x ^ 2 / 16)
    (hρτ : ρτ ≤ 1 - 3 * x ^ 2 / 4)
    (hT : T ≤ Fh₀ + ρ₀ * (Fτ - F₀) + ρτ * (1 - Fτ)) :
    T < 1 - 19 * x ^ 2 / 64 := by
  have hdelta : 0 ≤ Fτ - F₀ := sub_nonneg.mpr hF₀τ
  have htail : 0 ≤ 1 - Fτ := by linarith
  have hgrowth₁ :
      (ρ₀ - 1) * (Fτ - F₀) ≤ (x ^ 2 / 16) * (Fτ - F₀) :=
    mul_le_mul_of_nonneg_right (by linarith) hdelta
  have hdelta_bound : 0 ≤ (1 / 4 : ℝ) - (Fτ - F₀) := by linarith
  have hgrowth₂ : (x ^ 2 / 16) * (Fτ - F₀) ≤ x ^ 2 / 64 := by
    have hp := mul_nonneg (sq_nonneg x) hdelta_bound
    nlinarith
  have hdecay₁ :
      (3 * x ^ 2 / 4) * (1 - Fτ) ≤ (1 - ρτ) * (1 - Fτ) :=
    mul_le_mul_of_nonneg_right (by linarith) htail
  have htail_bound : 0 ≤ (1 - Fτ) - (3 / 4 : ℝ) := by linarith
  have hdecay₂ : (9 * x ^ 2 / 16) ≤ (3 * x ^ 2 / 4) * (1 - Fτ) := by
    have hp := mul_nonneg (sq_nonneg x) htail_bound
    nlinarith
  have hT' : T ≤ 1 + (Fh₀ - F₀) + (ρ₀ - 1) * (Fτ - F₀) -
      (1 - ρτ) * (1 - Fτ) := by
    calc
      T ≤ Fh₀ + ρ₀ * (Fτ - F₀) + ρτ * (1 - Fτ) := hT
      _ = 1 + (Fh₀ - F₀) + (ρ₀ - 1) * (Fτ - F₀) -
          (1 - ρτ) * (1 - Fτ) := by ring
  linarith

/-- A tangent estimate with the displayed nonnegative gap is strictly below
one. Strictness comes from the tangent estimate itself, including at `x = 0`. -/
theorem uniform_tangent_lt_one {x T : ℝ}
    (hT : T < 1 - 19 * x ^ 2 / 64) : T < 1 := by
  nlinarith [sq_nonneg x]

/-- Changing from the centered reference to the physical odd reference.
This is the algebraic step using `F₁ ≥ ρ₁ * F₀`; its analytic origin is not
assumed implicitly. -/
theorem odd_reference_tangent_transfer {Fh F₀ F₁ ρh ρ₁ : ℝ}
    (hρh : 0 ≤ ρh) (hρ₁ : 0 < ρ₁) (hF₁ : ρ₁ * F₀ ≤ F₁) :
    Fh + (ρh / ρ₁) * (1 - F₁) ≤
      Fh + ρh * (1 - F₀) + ρh * (1 / ρ₁ - 1) := by
  have hdiv : 0 ≤ ρh / ρ₁ := div_nonneg hρh hρ₁.le
  have hm := mul_le_mul_of_nonneg_left hF₁ hdiv
  have hcancel : (ρh / ρ₁) * (ρ₁ * F₀) = ρh * F₀ := by
    rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hρ₁)]
  rw [hcancel] at hm
  calc
    Fh + (ρh / ρ₁) * (1 - F₁) ≤ Fh + ρh / ρ₁ - ρh * F₀ := by
      nlinarith
    _ = Fh + ρh * (1 - F₀) + ρh * (1 / ρ₁ - 1) := by ring

/-- The correction for changing the reference is bounded uniformly, including
the case `ρ₁ > 1`, where the correction is nonpositive. The large-dimension
application has `k ≥ 129`; the algebra only needs `k ≥ 3`. -/
theorem odd_tangent_correction_bound {k ρh ρ₁ : ℝ}
    (hk : 3 ≤ k) (hρh₀ : 0 ≤ ρh) (hρh₁ : ρh ≤ 1)
    (hρ₁ : 1 - 2 / k ^ 2 ≤ ρ₁) :
    ρh * (1 / ρ₁ - 1) ≤ 2 / (k ^ 2 - 2) := by
  have hk_sq : 9 ≤ k ^ 2 := by nlinarith
  have hkpos : 0 < k ^ 2 := by linarith
  have hd : 0 < k ^ 2 - 2 := by linarith
  have hfrac : 2 / k ^ 2 < (1 : ℝ) := (div_lt_iff₀ hkpos).2 (by linarith)
  have hρpos : 0 < ρ₁ := by linarith
  have hcross : k ^ 2 - 2 ≤ ρ₁ * k ^ 2 := by
    have hsmall : 1 - ρ₁ ≤ 2 / k ^ 2 := by linarith
    have hm := (le_div_iff₀ hkpos).1 hsmall
    nlinarith
  have hinv : 1 / ρ₁ ≤ k ^ 2 / (k ^ 2 - 2) :=
    (div_le_div_iff₀ hρpos hd).2 (by nlinarith)
  have hcorrection : 1 / ρ₁ - 1 ≤ 2 / (k ^ 2 - 2) := by
    have hm := (le_div_iff₀ hd).1 hinv
    apply (le_div_iff₀ hd).2
    nlinarith
  by_cases hc : 0 ≤ 1 / ρ₁ - 1
  · calc
      ρh * (1 / ρ₁ - 1) ≤ 1 * (1 / ρ₁ - 1) :=
        mul_le_mul_of_nonneg_right hρh₁ hc
      _ = 1 / ρ₁ - 1 := one_mul _
      _ ≤ 2 / (k ^ 2 - 2) := hcorrection
  · calc
      ρh * (1 / ρ₁ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρh₀ (le_of_lt (lt_of_not_ge hc))
      _ ≤ 2 / (k ^ 2 - 2) := div_nonneg (by norm_num) hd.le

/-- The centered gap dominates the odd-reference correction. This exact
rational inequality holds already for real `k ≥ 3` and `h ≥ 3`. -/
theorem odd_correction_gap {k h : ℝ} (hk : 3 ≤ k) (hh : 3 ≤ h) :
    1 - 19 * h ^ 2 / (64 * k ^ 2) + 2 / (k ^ 2 - 2) < 1 := by
  have hk_sq : 9 ≤ k ^ 2 := by nlinarith
  have hh_sq : 9 ≤ h ^ 2 := by nlinarith
  have hd : 0 < k ^ 2 - 2 := by linarith
  have hden : 0 < 64 * k ^ 2 := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hh_sq) hd.le
  have hless : 2 / (k ^ 2 - 2) < 19 * h ^ 2 / (64 * k ^ 2) := by
    apply (div_lt_div_iff₀ hd hden).2
    nlinarith
  linarith

/-- Conditional assembly of the final odd tangent conclusion. All slope,
reference-transfer, and centered-tangent estimates remain explicit premises. -/
theorem odd_tangent_lt_one {k h ρh ρ₁ T₀ T₁ : ℝ}
    (hk : 3 ≤ k) (hh : 3 ≤ h)
    (hρh₀ : 0 ≤ ρh) (hρh₁ : ρh ≤ 1)
    (hρ₁ : 1 - 2 / k ^ 2 ≤ ρ₁)
    (hT₀ : T₀ < 1 - 19 * h ^ 2 / (64 * k ^ 2))
    (hT₁ : T₁ ≤ T₀ + ρh * (1 / ρ₁ - 1)) : T₁ < 1 := by
  have hc := odd_tangent_correction_bound hk hρh₀ hρh₁ hρ₁
  have hg := odd_correction_gap hk hh
  linarith

end BLN
