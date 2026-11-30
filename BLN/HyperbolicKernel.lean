import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positivity of the hyperbolic kernel in the centered gamma estimate

This module proves an actual real-analytic inequality for `Real.sinh`. The
numerator `6 * w + (w ^ 2 - 6) * sinh w` and its first two derivatives vanish
at zero. Its third derivative is positive for positive `w`. Applying the
mean-value monotonicity theorem successively on `[0, w]` proves strict
positivity of the numerator and hence of the required Laplace kernel.

The identification of this kernel with a trigamma integral, differentiation
under that integral, and the resulting gamma-function convexity are not
asserted or formalized here.
-/

noncomputable section

namespace BLN

open Set

/-- The numerator obtained by clearing the positive hyperbolic denominator. -/
def hyperbolicKernelNumerator (w : ℝ) : ℝ :=
  6 * w + (w ^ 2 - 6) * Real.sinh w

def hyperbolicKernelFirst (w : ℝ) : ℝ :=
  6 + 2 * w * Real.sinh w + (w ^ 2 - 6) * Real.cosh w

def hyperbolicKernelSecond (w : ℝ) : ℝ :=
  4 * w * Real.cosh w + (w ^ 2 - 4) * Real.sinh w

def hyperbolicKernelThird (w : ℝ) : ℝ :=
  w ^ 2 * Real.cosh w + 6 * w * Real.sinh w

/-- First derivative, verified for the actual hyperbolic function. -/
theorem hasDerivAt_hyperbolicKernelNumerator (w : ℝ) :
    HasDerivAt hyperbolicKernelNumerator (hyperbolicKernelFirst w) w := by
  have hd := ((hasDerivAt_id w).const_mul (6 : ℝ)).add
    (((hasDerivAt_pow 2 w).sub_const 6).mul (Real.hasDerivAt_sinh w))
  convert hd using 1 <;>
    dsimp [hyperbolicKernelNumerator, hyperbolicKernelFirst] <;> norm_num <;> ring

/-- Second derivative, verified by the product and power rules. -/
theorem hasDerivAt_hyperbolicKernelFirst (w : ℝ) :
    HasDerivAt hyperbolicKernelFirst (hyperbolicKernelSecond w) w := by
  have hd := ((hasDerivAt_const w (6 : ℝ)).add
    (((hasDerivAt_id w).const_mul (2 : ℝ)).mul (Real.hasDerivAt_sinh w))).add
    (((hasDerivAt_pow 2 w).sub_const 6).mul (Real.hasDerivAt_cosh w))
  convert hd using 1 <;>
    dsimp [hyperbolicKernelFirst, hyperbolicKernelSecond] <;> norm_num <;> ring

/-- Third derivative; its displayed summands have positive signs for `w > 0`. -/
theorem hasDerivAt_hyperbolicKernelSecond (w : ℝ) :
    HasDerivAt hyperbolicKernelSecond (hyperbolicKernelThird w) w := by
  have hd := (((hasDerivAt_id w).const_mul (4 : ℝ)).mul
    (Real.hasDerivAt_cosh w)).add
    (((hasDerivAt_pow 2 w).sub_const 4).mul (Real.hasDerivAt_sinh w))
  convert hd using 1 <;>
    dsimp [hyperbolicKernelSecond, hyperbolicKernelThird] <;> norm_num <;> ring

private theorem strict_increase_from_zero {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x, 0 < x → 0 < f' x) {w : ℝ} (hw : 0 < w) :
    f 0 < f w := by
  have hmono : StrictMonoOn f (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
    · intro x _
      exact (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact hp x hx.1
  exact hmono ⟨le_rfl, hw.le⟩ ⟨hw.le, le_rfl⟩ hw

theorem hyperbolicKernelThird_pos {w : ℝ} (hw : 0 < w) :
    0 < hyperbolicKernelThird w := by
  unfold hyperbolicKernelThird
  exact add_pos (mul_pos (pow_pos hw 2) (Real.cosh_pos w))
    (mul_pos (mul_pos (by norm_num) hw) (Real.sinh_pos_iff.2 hw))

theorem hyperbolicKernelSecond_pos {w : ℝ} (hw : 0 < w) :
    0 < hyperbolicKernelSecond w := by
  have h := strict_increase_from_zero hasDerivAt_hyperbolicKernelSecond
    (fun _ hx => hyperbolicKernelThird_pos hx) hw
  have hzero : hyperbolicKernelSecond 0 = 0 := by
    norm_num [hyperbolicKernelSecond]
  rwa [hzero] at h

theorem hyperbolicKernelFirst_pos {w : ℝ} (hw : 0 < w) :
    0 < hyperbolicKernelFirst w := by
  have h := strict_increase_from_zero hasDerivAt_hyperbolicKernelFirst
    (fun _ hx => hyperbolicKernelSecond_pos hx) hw
  have hzero : hyperbolicKernelFirst 0 = 0 := by
    norm_num [hyperbolicKernelFirst]
  rwa [hzero] at h

/-- Strict positivity of the numerator, proved without a power-series argument. -/
theorem hyperbolicKernelNumerator_pos {w : ℝ} (hw : 0 < w) :
    0 < hyperbolicKernelNumerator w := by
  have h := strict_increase_from_zero hasDerivAt_hyperbolicKernelNumerator
    (fun _ hx => hyperbolicKernelFirst_pos hx) hw
  have hzero : hyperbolicKernelNumerator 0 = 0 := by
    norm_num [hyperbolicKernelNumerator]
  rwa [hzero] at h

/-- Nonnegativity including the zero endpoint. -/
theorem hyperbolicKernelNumerator_nonneg {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 6 * w + (w ^ 2 - 6) * Real.sinh w := by
  rcases eq_or_lt_of_le hw with hzero | hpos
  · rw [← hzero]
    norm_num
  · exact (hyperbolicKernelNumerator_pos hpos).le

/-- Strict form of the normalized hyperbolic inequality for positive arguments. -/
theorem hyperbolic_kernel_positive {w : ℝ} (hw : 0 < w) :
    0 < w / Real.sinh w - 1 + w ^ 2 / 6 := by
  have hs : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  have hden : 0 < 6 * Real.sinh w := mul_pos (by norm_num) hs
  have heq : w / Real.sinh w - 1 + w ^ 2 / 6 =
      hyperbolicKernelNumerator w / (6 * Real.sinh w) := by
    apply (eq_div_iff (ne_of_gt hden)).2
    calc
      (w / Real.sinh w - 1 + w ^ 2 / 6) * (6 * Real.sinh w) =
          6 * ((w / Real.sinh w) * Real.sinh w) +
            (w ^ 2 - 6) * Real.sinh w := by ring
      _ = hyperbolicKernelNumerator w := by
        rw [div_mul_cancel₀ _ (ne_of_gt hs)]
        rfl
  rw [heq]
  exact div_pos (hyperbolicKernelNumerator_pos hw) hden

theorem hyperbolic_kernel_nonnegative {w : ℝ} (hw : 0 < w) :
    0 ≤ w / Real.sinh w - 1 + w ^ 2 / 6 :=
  (hyperbolic_kernel_positive hw).le

/-- The positive Laplace kernel in the centered gamma correction, with `u=2w`.
This theorem establishes its sign; it does not identify any gamma derivative
with an integral containing this kernel. -/
theorem gamma_laplace_kernel_positive {u : ℝ} (hu : 0 < u) :
    0 < u / (2 * Real.sinh (u / 2)) - 1 + u ^ 2 / 24 := by
  have h := hyperbolic_kernel_positive (div_pos hu (by norm_num : (0 : ℝ) < 2))
  have hpow : (u / 2) ^ 2 / 6 = u ^ 2 / 24 := by ring
  simpa only [div_div, hpow] using h

theorem gamma_laplace_kernel_nonnegative {u : ℝ} (hu : 0 < u) :
    0 ≤ u / (2 * Real.sinh (u / 2)) - 1 + u ^ 2 / 24 :=
  (gamma_laplace_kernel_positive hu).le

end BLN
