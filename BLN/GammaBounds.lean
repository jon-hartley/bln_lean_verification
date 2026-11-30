import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corrected gamma convexity and the centered gamma remainder bound

This module proves the actual convexity statement for `Real.Gamma` used in the
right-angle slope bound. It does not assume a trigamma identity or a gamma
convexity estimate.

Write `G(y) = y log y - y - 1/(24y)`. The elementary step
`G(y+1) - G(y) - log(y+1/2)` has positive second derivative, as verified by an
exact rational identity. Finite sums of these convex steps are adjusted by an
affine term. They converge to `log(Gamma(y+1/2)) - G(y)` using mathlib's proved
Bohr--Mollerup limit and an explicit vanishing-tail estimate. Convexity passes
to the pointwise limit. The precise midpoint gamma-remainder bound follows.

This is a proof about the actual gamma function. The separate identification
of a geometric moment slope with its explicit gamma expression is outside this
module.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace BLN

/-- The elementary main term, including the correction with its negative sign. -/
def gammaMainTerm (y : ℝ) : ℝ :=
  y * Real.log y - y - 1 / (24 * y)

def gammaMainTermFirst (y : ℝ) : ℝ :=
  Real.log y + 1 / (24 * y ^ 2)

def gammaMainTermSecond (y : ℝ) : ℝ :=
  1 / y - 1 / (12 * y ^ 3)

theorem hasDerivAt_gammaMainTerm {y : ℝ} (hy : 0 < y) :
    HasDerivAt gammaMainTerm (gammaMainTermFirst y) y := by
  have hd := (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy.ne')).sub
    (hasDerivAt_id y)).sub
    ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).const_mul 24)
      (mul_ne_zero (by norm_num) hy.ne'))
  convert hd using 1
  dsimp [gammaMainTerm, gammaMainTermFirst]
  field_simp [hy.ne']
  ring

theorem hasDerivAt_gammaMainTermFirst {y : ℝ} (hy : 0 < y) :
    HasDerivAt gammaMainTermFirst (gammaMainTermSecond y) y := by
  have hd := (Real.hasDerivAt_log hy.ne').add
    ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_pow 2 y).const_mul 24)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy.ne')))
  convert hd using 1
  dsimp [gammaMainTermFirst, gammaMainTermSecond]
  field_simp [hy.ne']
  ring

def gammaStep (y : ℝ) : ℝ :=
  gammaMainTerm (y + 1) - gammaMainTerm y - Real.log (y + 1 / 2)

def gammaStepFirst (y : ℝ) : ℝ :=
  gammaMainTermFirst (y + 1) - gammaMainTermFirst y - 1 / (y + 1 / 2)

def gammaStepSecond (y : ℝ) : ℝ :=
  1 / (y + 1 / 2) ^ 2 - 1 / y + 1 / (y + 1) +
    (1 / 12) * (1 / y ^ 3 - 1 / (y + 1) ^ 3)

theorem hasDerivAt_gammaStep {y : ℝ} (hy : 0 < y) :
    HasDerivAt gammaStep (gammaStepFirst y) y := by
  have hd := (((hasDerivAt_gammaMainTerm (by linarith : 0 < y + 1)).comp y
    ((hasDerivAt_id y).add_const 1)).sub (hasDerivAt_gammaMainTerm hy)).sub
    (((hasDerivAt_id y).add_const (1 / 2 : ℝ)).log (by change y + 1 / 2 ≠ 0; linarith))
  convert hd using 1
  dsimp [gammaStepFirst]
  ring

theorem hasDerivAt_gammaStepFirst {y : ℝ} (hy : 0 < y) :
    HasDerivAt gammaStepFirst (gammaStepSecond y) y := by
  have hd := (((hasDerivAt_gammaMainTermFirst (by linarith : 0 < y + 1)).comp y
    ((hasDerivAt_id y).add_const 1)).sub (hasDerivAt_gammaMainTermFirst hy)).sub
    ((hasDerivAt_const y (1 : ℝ)).div
      ((hasDerivAt_id y).add_const (1 / 2 : ℝ)) (by change y + 1 / 2 ≠ 0; linarith))
  convert hd using 1
  dsimp [gammaStepFirst, gammaStepSecond, gammaMainTermSecond]
  have hy1 : y + 1 ≠ 0 := by linarith
  have hyhalf : y + 1 / 2 ≠ 0 := by linarith
  field_simp [hy.ne', hy1, hyhalf]
  ring

/-- Exact positive rational formula for the second derivative of the convex step. -/
theorem gammaStepSecond_eq {y : ℝ} (hy : 0 < y) :
    gammaStepSecond y =
      (7 * y ^ 2 + 7 * y + 1) /
        (12 * y ^ 3 * (y + 1) ^ 3 * (2 * y + 1) ^ 2) := by
  have hy1 : y + 1 ≠ 0 := by linarith
  have hy2 : 2 * y + 1 ≠ 0 := by linarith
  have hyhalf : y + 1 / 2 ≠ 0 := by linarith
  dsimp [gammaStepSecond]
  field_simp [hy.ne', hy1, hy2, hyhalf]
  ring

theorem gammaStepSecond_pos {y : ℝ} (hy : 0 < y) :
    0 < gammaStepSecond y := by
  rw [gammaStepSecond_eq hy]
  apply div_pos
  · nlinarith [sq_nonneg y]
  · positivity

theorem convexOn_gammaStep : ConvexOn ℝ (Ioi 0) gammaStep := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := gammaStepFirst) (f'' := gammaStepSecond)
  · intro y hy
    exact (hasDerivAt_gammaStep hy).continuousAt.continuousWithinAt
  · intro y hy
    exact (hasDerivAt_gammaStep (interior_subset hy)).hasDerivWithinAt
  · intro y hy
    exact (hasDerivAt_gammaStepFirst (interior_subset hy)).hasDerivWithinAt
  · intro y hy
    exact (gammaStepSecond_pos (interior_subset hy)).le

def gammaTail (t y : ℝ) : ℝ :=
  gammaMainTerm (t + y) - gammaMainTerm t - y * Real.log t

theorem gammaTail_eq {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    gammaTail t y = (t + y) * Real.log ((t + y) / t) - y +
      1 / (24 * t) - 1 / (24 * (t + y)) := by
  have hty : 0 < t + y := add_pos ht hy
  rw [Real.log_div hty.ne' ht.ne']
  dsimp [gammaTail, gammaMainTerm]
  ring

/-- A quantitative tail estimate that avoids any use of Stirling asymptotics. -/
theorem gammaTail_bounds {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    0 ≤ gammaTail t y ∧ gammaTail t y ≤ (y ^ 2 + 1 / 24) / t := by
  have hty : 0 < t + y := add_pos ht hy
  have hratio : 0 < (t + y) / t := div_pos hty ht
  have hlog_lower : 1 - t / (t + y) ≤ Real.log ((t + y) / t) := by
    simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos hratio
  have hl := mul_le_mul_of_nonneg_left hlog_lower hty.le
  have hloweq : (t + y) * (1 - t / (t + y)) = y := by
    field_simp [hty.ne']
  rw [hloweq] at hl
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio) hty.le
  have hupeq : (t + y) * ((t + y) / t - 1) = y + y ^ 2 / t := by
    field_simp [ht.ne']
    ring
  rw [hupeq] at hu
  have hr : 1 / (24 * (t + y)) ≤ (1 : ℝ) / (24 * t) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hty) (mul_pos (by norm_num) ht)).2
    linarith
  have hrnonneg : 0 ≤ 1 / (24 * (t + y)) :=
    div_nonneg (by norm_num) (mul_pos (by norm_num) hty).le
  have hrhseq : y ^ 2 / t + 1 / (24 * t) = (y ^ 2 + 1 / 24) / t := by
    field_simp [ht.ne']
    ring
  rw [gammaTail_eq ht hy]
  constructor
  · linarith
  · rw [← hrhseq]
    linarith

theorem tendsto_gammaTail {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => gammaTail ((n : ℝ) + 1) y) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (htop.const_div_atTop (y ^ 2 + 1 / 24))
  · intro n
    exact (gammaTail_bounds (by positivity : 0 < (n : ℝ) + 1) hy).1
  · intro n
    exact (gammaTail_bounds (by positivity : 0 < (n : ℝ) + 1) hy).2

/-- The finite telescoping identity behind the gamma approximants. -/
theorem gammaStep_sum (y : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range n, gammaStep (y + m)) =
      gammaMainTerm (y + n) - gammaMainTerm y -
        ∑ m ∈ Finset.range n, Real.log (y + 1 / 2 + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    dsimp [gammaStep]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show y + (n : ℝ) + 1 = y + ((n : ℝ) + 1) by ring,
      show y + (n : ℝ) + 1 / 2 = y + 1 / 2 + (n : ℝ) by ring]
    ring

theorem convexOn_gammaStep_shift (m : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun y : ℝ => gammaStep (y + m)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc := convexOn_gammaStep.2
    (show x + (m : ℝ) ∈ Ioi 0 by change 0 < x + m; exact add_pos_of_pos_of_nonneg hx hm)
    (show y + (m : ℝ) ∈ Ioi 0 by change 0 < y + m; exact add_pos_of_pos_of_nonneg hy hm)
    ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have heq : a * x + b * y + (m : ℝ) = a * (x + m) + b * (y + m) := by
    have h := congrArg (fun t : ℝ => t * (m : ℝ)) hab
    dsimp at h
    nlinarith only [h]
  rw [heq]
  exact hc

theorem convexOn_gammaStep_sum (n : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun y : ℝ => ∑ m ∈ Finset.range n, gammaStep (y + m)) := by
  induction n with
  | zero => simpa using convexOn_const (0 : ℝ) (convex_Ioi (0 : ℝ))
  | succ n ih =>
    simpa only [Finset.sum_range_succ, Pi.add_apply] using
      ih.add (convexOn_gammaStep_shift n)

private theorem convexOn_gammaAffine (A B : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun y : ℝ => y * A + B) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_eq
  calc
    (a * x + b * y) * A + B = (a * x + b * y) * A + (a + b) * B := by
      rw [hab]
      ring
    _ = a * (x * A + B) + b * (y * A + B) := by ring

def gammaApprox (n : ℕ) (y : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (n + 1), gammaStep (y + m)) +
    y * (Real.log (n : ℝ) - Real.log ((n : ℝ) + 1)) +
      ((1 / 2) * Real.log (n : ℝ) + Real.log (n.factorial : ℝ) -
        gammaMainTerm ((n : ℝ) + 1))

theorem convexOn_gammaApprox (n : ℕ) : ConvexOn ℝ (Ioi 0) (gammaApprox n) := by
  have h := (convexOn_gammaStep_sum (n + 1)).add
    (convexOn_gammaAffine (Real.log (n : ℝ) - Real.log ((n : ℝ) + 1))
      ((1 / 2) * Real.log (n : ℝ) + Real.log (n.factorial : ℝ) -
        gammaMainTerm ((n : ℝ) + 1)))
  convert h using 1
  funext y
  dsimp [gammaApprox]
  ring

theorem gammaApprox_eq (n : ℕ) (y : ℝ) :
    gammaApprox n y = Real.BohrMollerup.logGammaSeq (y + 1 / 2) n -
      gammaMainTerm y + gammaTail ((n : ℝ) + 1) y := by
  rw [gammaApprox, gammaStep_sum]
  dsimp [Real.BohrMollerup.logGammaSeq, gammaTail]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show y + ((n : ℝ) + 1) = ((n : ℝ) + 1) + y by ring]
  ring

/-- Convergence to the actual gamma function, using the proved Euler limit. -/
theorem tendsto_gammaApprox {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => gammaApprox n y) atTop
      (𝓝 (Real.log (Real.Gamma (y + 1 / 2)) - gammaMainTerm y)) := by
  have h := ((Real.BohrMollerup.tendsto_log_gamma (by linarith : 0 < y + 1 / 2)).sub_const
    (gammaMainTerm y)).add (tendsto_gammaTail hy)
  simpa only [← gammaApprox_eq, add_zero] using h

theorem convexOn_logGamma_sub_mainTerm :
    ConvexOn ℝ (Ioi 0)
      (fun y : ℝ => Real.log (Real.Gamma (y + 1 / 2)) - gammaMainTerm y) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Ioi (0 : ℝ) := (convex_Ioi 0) hx hy ha hb hab
  have hleft := tendsto_gammaApprox hz
  have hright := ((tendsto_gammaApprox hx).const_mul a).add
    ((tendsto_gammaApprox hy).const_mul b)
  simp only [smul_eq_mul] at hleft ⊢
  apply le_of_tendsto_of_tendsto' hleft hright
  intro n
  simpa only [smul_eq_mul] using (convexOn_gammaApprox n).2 hx hy ha hb hab

def gammaCorrection (y : ℝ) : ℝ :=
  Real.log (Real.Gamma (y + 1 / 2)) - y * Real.log y + y -
    (1 / 2) * Real.log (2 * Real.pi) + 1 / (24 * y)

/-- Corrected centered-gamma convexity on the entire positive real axis. -/
theorem convexOn_gammaCorrection : ConvexOn ℝ (Ioi 0) gammaCorrection := by
  have h := convexOn_logGamma_sub_mainTerm.add_const (-(1 / 2) * Real.log (2 * Real.pi))
  convert h using 1
  funext y
  dsimp [gammaCorrection, gammaMainTerm]
  ring

def gammaRemainder (y : ℝ) : ℝ :=
  Real.log (Real.Gamma (y + 1 / 2)) - y * Real.log y + y -
    (1 / 2) * Real.log (2 * Real.pi)

/-- The precise centered gamma remainder estimate used in the slope bound. -/
theorem gamma_remainder_midpoint_bound {b h : ℝ}
    (hb : 0 < b) (hh : 0 ≤ h) (hhb : h < b) :
    gammaRemainder b - (gammaRemainder (b - h) + gammaRemainder (b + h)) / 2 ≤
      h ^ 2 / (24 * b * (b ^ 2 - h ^ 2)) := by
  have hm : 0 < b - h := by linarith
  have hp : 0 < b + h := by linarith
  have hsq : 0 < b ^ 2 - h ^ 2 := by
    have ht := mul_pos hm hp
    nlinarith
  have hc : gammaCorrection ((1 / 2 : ℝ) * (b - h) + (1 / 2 : ℝ) * (b + h)) ≤
      (1 / 2) * gammaCorrection (b - h) + (1 / 2) * gammaCorrection (b + h) :=
    convexOn_gammaCorrection.2 (show b - h ∈ Ioi 0 from hm)
      (show b + h ∈ Ioi 0 from hp) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * (b - h) + (1 / 2 : ℝ) * (b + h) = b by ring] at hc
  change gammaRemainder b + 1 / (24 * b) ≤
    (1 / 2) * (gammaRemainder (b - h) + 1 / (24 * (b - h))) +
      (1 / 2) * (gammaRemainder (b + h) + 1 / (24 * (b + h))) at hc
  have heq : (1 / (24 * (b - h)) + 1 / (24 * (b + h))) / 2 - 1 / (24 * b) =
      h ^ 2 / (24 * b * (b ^ 2 - h ^ 2)) := by
    field_simp [hb.ne', hm.ne', hp.ne', hsq.ne']
    ring
  rw [← heq]
  linarith only [hc]

private theorem weighted_log_le_zero {A B U V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V)
    (hsum : A * U + B * V = A + B) :
    A * Real.log U + B * Real.log V ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hU) hA
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hV) hB
  nlinarith only [h₁, h₂, hsum]

/-- The exact Legendre bound for `h*t - b*log(cosh t)`. Its proof uses only
`log u ≤ u-1` and the defining exponential identity for `cosh`. -/
theorem log_cosh_legendre_bound {b h : ℝ}
    (hb : 0 < b) (hh : 0 ≤ h) (hhb : h < b) (t : ℝ) :
    h * t - b * Real.log (Real.cosh t) ≤
      ((b + h) * Real.log (b + h) + (b - h) * Real.log (b - h)) / 2 -
        b * Real.log b := by
  have hp : 0 < b + h := by linarith
  have hm : 0 < b - h := by linarith
  have hc := Real.cosh_pos t
  have hU : 0 < b * Real.exp t / ((b + h) * Real.cosh t) :=
    div_pos (mul_pos hb (Real.exp_pos t)) (mul_pos hp hc)
  have hV : 0 < b * Real.exp (-t) / ((b - h) * Real.cosh t) :=
    div_pos (mul_pos hb (Real.exp_pos (-t))) (mul_pos hm hc)
  have hsum : ((b + h) / 2) * (b * Real.exp t / ((b + h) * Real.cosh t)) +
      ((b - h) / 2) * (b * Real.exp (-t) / ((b - h) * Real.cosh t)) =
        (b + h) / 2 + (b - h) / 2 := by
    calc
      _ = b * (Real.exp t + Real.exp (-t)) / (2 * Real.cosh t) := by
        field_simp [hp.ne', hm.ne', hc.ne']
        ring
      _ = b := by
        rw [Real.cosh_eq]
        field_simp [(add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne']
      _ = (b + h) / 2 + (b - h) / 2 := by ring
  have hw := weighted_log_le_zero
    (div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 2))
    (div_nonneg hm.le (by norm_num : (0 : ℝ) ≤ 2)) hU hV hsum
  have hlogU : Real.log (b * Real.exp t / ((b + h) * Real.cosh t)) =
      Real.log b + t - Real.log (b + h) - Real.log (Real.cosh t) := by
    rw [Real.log_div (mul_ne_zero hb.ne' (Real.exp_pos t).ne')
      (mul_ne_zero hp.ne' hc.ne'), Real.log_mul hb.ne' (Real.exp_pos t).ne',
      Real.log_mul hp.ne' hc.ne', Real.log_exp]
    ring
  have hlogV : Real.log (b * Real.exp (-t) / ((b - h) * Real.cosh t)) =
      Real.log b - t - Real.log (b - h) - Real.log (Real.cosh t) := by
    rw [Real.log_div (mul_ne_zero hb.ne' (Real.exp_pos (-t)).ne')
      (mul_ne_zero hm.ne' hc.ne'), Real.log_mul hb.ne' (Real.exp_pos (-t)).ne',
      Real.log_mul hm.ne' hc.ne', Real.log_exp]
    ring
  rw [hlogU, hlogV] at hw
  nlinarith only [hw]

/-- The logarithmic gamma/cosh expression before specifying its argument `t`. -/
def gammaSlopeLog (k h t : ℝ) : ℝ :=
  Real.log (Real.Gamma k) -
    (Real.log (Real.Gamma (k - h)) + Real.log (Real.Gamma (k + h))) / 2 -
      (k - 1 / 2) * Real.log (Real.cosh t) + h * t

/-- The centered gamma estimate applies uniformly in the hyperbolic argument.
This is an unconditional inequality about the actual gamma function. -/
theorem gammaSlopeLog_bound {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k - 2) (t : ℝ) :
    gammaSlopeLog k h t ≤
      h ^ 2 / (24 * (k - 1 / 2) * ((k - 1 / 2) ^ 2 - h ^ 2)) := by
  have hb : 0 < k - 1 / 2 := by linarith
  have hhb : h < k - 1 / 2 := by linarith
  have hl := log_cosh_legendre_bound hb hh hhb t
  calc
    gammaSlopeLog k h t =
        (Real.log (Real.Gamma k) -
          (Real.log (Real.Gamma (k - h)) + Real.log (Real.Gamma (k + h))) / 2) +
            (h * t - (k - 1 / 2) * Real.log (Real.cosh t)) := by
      dsimp [gammaSlopeLog]
      ring
    _ ≤ (Real.log (Real.Gamma k) -
          (Real.log (Real.Gamma (k - h)) + Real.log (Real.Gamma (k + h))) / 2) +
          (((k - 1 / 2 + h) * Real.log (k - 1 / 2 + h) +
            (k - 1 / 2 - h) * Real.log (k - 1 / 2 - h)) / 2 -
              (k - 1 / 2) * Real.log (k - 1 / 2)) := add_le_add_left hl _
    _ = gammaRemainder (k - 1 / 2) -
        (gammaRemainder (k - 1 / 2 - h) + gammaRemainder (k - 1 / 2 + h)) / 2 := by
      dsimp [gammaRemainder]
      rw [show k - 1 / 2 + 1 / 2 = k by ring,
        show k - 1 / 2 - h + 1 / 2 = k - h by ring,
        show k - 1 / 2 + h + 1 / 2 = k + h by ring]
      ring
    _ ≤ h ^ 2 / (24 * (k - 1 / 2) * ((k - 1 / 2) ^ 2 - h ^ 2)) :=
      gamma_remainder_midpoint_bound hb hh hhb

/-- The elementary denominator comparison behind the strict `x²/32` bound. -/
theorem gamma_denominator_gap {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k - 2) :
    32 * k ^ 2 < 24 * (k - 1 / 2) * ((k - 1 / 2) ^ 2 - h ^ 2) := by
  have hb : 0 < k - 1 / 2 := by linarith
  have hkm : 0 ≤ k - 2 := by linarith
  have hhsq : h ^ 2 ≤ (k - 2) ^ 2 := (sq_le_sq₀ hh hkm).2 hhk
  have hslack := mul_nonneg hb.le (sub_nonneg.mpr hhsq)
  have hpoly := mul_nonneg (show 0 ≤ k - 4 by linarith)
    (show 0 ≤ 40 * k + 34 by linarith)
  nlinarith only [hslack, hpoly]

/-- Strict logarithmic slope bound, valid for every real hyperbolic argument. -/
theorem gammaSlopeLog_lt_quadratic {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 < h) (hhk : h ≤ k - 2) (t : ℝ) :
    gammaSlopeLog k h t < (h / k) ^ 2 / 32 := by
  have hkpos : 0 < k := by linarith
  have h32 : 0 < 32 * k ^ 2 := mul_pos (by norm_num) (pow_pos hkpos 2)
  have hgap := gamma_denominator_gap hk hh.le hhk
  have hden := lt_trans h32 hgap
  have hfrac : h ^ 2 / (24 * (k - 1 / 2) * ((k - 1 / 2) ^ 2 - h ^ 2)) <
      h ^ 2 / (32 * k ^ 2) := by
    apply (div_lt_div_iff₀ hden h32).2
    exact mul_lt_mul_of_pos_left hgap (pow_pos hh 2)
  have heq : h ^ 2 / (32 * k ^ 2) = (h / k) ^ 2 / 32 := by
    field_simp [hkpos.ne']
    ring
  rw [heq] at hfrac
  exact lt_of_le_of_lt (gammaSlopeLog_bound hk hh.le hhk t) hfrac

/-- The explicit right-angle projective mean written purely with gamma values. -/
def rightAngleGammaMean (k h : ℝ) : ℝ :=
  (Real.Gamma ((k - h) / 2 + 1 / 2) * Real.Gamma ((k + h) / 2)) /
    (Real.Gamma ((k - h) / 2) * Real.Gamma ((k + h) / 2 + 1 / 2))

theorem rightAngleGammaMean_pos {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k - 2) :
    0 < rightAngleGammaMean k h := by
  have ha : 0 < (k - h) / 2 := by linarith
  have hb : 0 < (k + h) / 2 := by linarith
  unfold rightAngleGammaMean
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith : 0 < (k - h) / 2 + 1 / 2))
      (Real.Gamma_pos_of_pos hb))
    (mul_pos (Real.Gamma_pos_of_pos ha)
      (Real.Gamma_pos_of_pos (by linarith : 0 < (k + h) / 2 + 1 / 2)))

def rightAngleGammaLogSlope (k h : ℝ) : ℝ :=
  gammaSlopeLog k h (-Real.log (rightAngleGammaMean k h))

/-- Positive explicit gamma slope. Identifying it with a moment derivative
ratio is a separate analytic statement, not a premise hidden in this proof. -/
def rightAngleGammaSlope (k h : ℝ) : ℝ :=
  Real.exp (rightAngleGammaLogSlope k h)

theorem rightAngleGammaLogSlope_bound {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k - 2) :
    rightAngleGammaLogSlope k h ≤
      h ^ 2 / (24 * (k - 1 / 2) * ((k - 1 / 2) ^ 2 - h ^ 2)) :=
  gammaSlopeLog_bound hk hh hhk _

theorem log_rightAngleGammaSlope_lt {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 < h) (hhk : h ≤ k - 2) :
    Real.log (rightAngleGammaSlope k h) < (h / k) ^ 2 / 32 := by
  rw [rightAngleGammaSlope, Real.log_exp]
  exact gammaSlopeLog_lt_quadratic hk hh hhk _

private theorem exp_le_one_add_two_mul {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hd : 0 < 1 + 2 * u := by linarith
  have hp := mul_nonneg hu (show 0 ≤ 1 - 2 * u by linarith)
  have hrat : u ≤ 2 * u / (1 + 2 * u) := by
    apply (le_div_iff₀ hd).2
    nlinarith only [hp]
  have heq : 2 * u / (1 + 2 * u) = 1 - (1 + 2 * u)⁻¹ := by
    field_simp [hd.ne']
  rw [heq] at hrat
  exact (Real.le_log_iff_exp_le hd).1
    (hrat.trans (Real.one_sub_inv_le_log_of_pos hd))

/-- The actual explicit gamma slope satisfies the right-angle estimate used
by the uniform tangent proof. No mean or gamma inequality is assumed. -/
theorem rightAngleGammaSlope_bound {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 < h) (hhk : h ≤ k - 2) :
    rightAngleGammaSlope k h ≤ 1 + (h / k) ^ 2 / 16 := by
  have hkpos : 0 < k := by linarith
  have hx : 0 ≤ h / k := div_nonneg hh.le hkpos.le
  have hx' : h / k ≤ 1 := (div_le_iff₀ hkpos).2 (by linarith)
  have hxsq : (h / k) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1)).2 hx'
  have hu : 0 ≤ (h / k) ^ 2 / 32 := div_nonneg (sq_nonneg _) (by norm_num)
  have hu' : (h / k) ^ 2 / 32 ≤ 1 / 2 := by linarith
  calc
    rightAngleGammaSlope k h ≤ Real.exp ((h / k) ^ 2 / 32) :=
      Real.exp_le_exp.mpr (gammaSlopeLog_lt_quadratic hk hh hhk _).le
    _ ≤ 1 + 2 * ((h / k) ^ 2 / 32) := exp_le_one_add_two_mul hu hu'
    _ = 1 + (h / k) ^ 2 / 16 := by ring

/-- Gamma half-step upper bound from the proved log-convexity inequality and
the gamma functional equation; no probabilistic Jensen hypothesis is used. -/
theorem gamma_half_step_upper {s : ℝ} (hs : 0 < s) :
    Real.Gamma (s + 1 / 2) / Real.Gamma s ≤ Real.sqrt s := by
  have hs1 : 0 < s + 1 := by linarith
  have hΓ := Real.Gamma_pos_of_pos hs
  have hm : Real.Gamma (s + 1 / 2) ≤
      Real.Gamma s ^ (1 / 2 : ℝ) * Real.Gamma (s + 1) ^ (1 / 2 : ℝ) := by
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      hs hs1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    convert h using 1
    congr 1
    ring
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.Gamma_add_one hs.ne',
    Real.sqrt_mul hs.le] at hm
  have heq : Real.sqrt (Real.Gamma s) * (Real.sqrt s * Real.sqrt (Real.Gamma s)) =
      Real.sqrt s * Real.Gamma s := by
    calc
      _ = Real.sqrt s * (Real.sqrt (Real.Gamma s) * Real.sqrt (Real.Gamma s)) := by ring
      _ = Real.sqrt s * Real.Gamma s := by rw [Real.mul_self_sqrt hΓ.le]
  rw [heq] at hm
  exact (div_le_iff₀ hΓ).2 hm

/-- The companion gamma half-step lower bound obtained by shifting the upper
bound and using the gamma recurrence. -/
theorem gamma_half_step_lower {s : ℝ} (hs : 0 < s) :
    s / Real.sqrt (s + 1 / 2) ≤ Real.Gamma (s + 1 / 2) / Real.Gamma s := by
  have hsh : 0 < s + 1 / 2 := by linarith
  have hΓ := Real.Gamma_pos_of_pos hs
  have hΓh := Real.Gamma_pos_of_pos hsh
  have hroot := Real.sqrt_pos.2 hsh
  have hu := gamma_half_step_upper hsh
  rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring, Real.Gamma_add_one hs.ne'] at hu
  have hm := (div_le_iff₀ hΓh).1 hu
  apply (div_le_div_iff₀ hroot hΓ).2
  nlinarith only [hm]

/-- Lower bound for the explicit two-parameter gamma mean. -/
theorem gamma_mean_lower_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    α / Real.sqrt ((α + 1 / 2) * β) ≤
      (Real.Gamma (α + 1 / 2) * Real.Gamma β) /
        (Real.Gamma α * Real.Gamma (β + 1 / 2)) := by
  have hΓα := Real.Gamma_pos_of_pos hα
  have hΓβ := Real.Gamma_pos_of_pos hβ
  have hΓαh := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1 / 2)
  have hΓβh := Real.Gamma_pos_of_pos (by linarith : 0 < β + 1 / 2)
  have hratioα : 0 ≤ Real.Gamma (α + 1 / 2) / Real.Gamma α :=
    (div_pos hΓαh hΓα).le
  have hratioβ : 0 < Real.Gamma (β + 1 / 2) / Real.Gamma β := div_pos hΓβh hΓβ
  have hd := div_le_div₀ hratioα (gamma_half_step_lower hα) hratioβ (gamma_half_step_upper hβ)
  calc
    α / Real.sqrt ((α + 1 / 2) * β) =
        (α / Real.sqrt (α + 1 / 2)) / Real.sqrt β := by
      rw [Real.sqrt_mul (by linarith : 0 ≤ α + 1 / 2), div_div]
    _ ≤ (Real.Gamma (α + 1 / 2) / Real.Gamma α) /
        (Real.Gamma (β + 1 / 2) / Real.Gamma β) := hd
    _ = (Real.Gamma (α + 1 / 2) * Real.Gamma β) /
        (Real.Gamma α * Real.Gamma (β + 1 / 2)) := by
      field_simp [hΓα.ne', hΓβ.ne', hΓβh.ne']

/-- Algebraic minimum of the explicit mean lower bound at `α=1`. -/
theorem gamma_mean_numeric_floor {k α : ℝ}
    (hα : 1 ≤ α) (hβ : 0 < k - α) :
    Real.sqrt (2 / (3 * (k - 1))) ≤
      α / Real.sqrt ((α + 1 / 2) * (k - α)) := by
  have hαpos : 0 < α := by linarith
  have hkpos : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hD : 0 < (α + 1 / 2) * (k - α) := mul_pos (by linarith) hβ
  have hden : 0 < 3 * (k - 1) := mul_pos (by norm_num) hk1
  have hroot : 0 < Real.sqrt ((α + 1 / 2) * (k - α)) := Real.sqrt_pos.2 hD
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg hαpos.le hroot.le)).1
  rw [Real.sq_sqrt (div_nonneg (by norm_num) hden.le), div_pow, Real.sq_sqrt hD.le]
  apply (div_le_div_iff₀ hden hD).2
  have hfactor : 0 ≤ 3 * k * α + (k - α) :=
    add_nonneg (mul_nonneg (mul_pos (by norm_num) hkpos).le hαpos.le) hβ.le
  have hp := mul_nonneg (show 0 ≤ α - 1 by linarith) hfactor
  nlinarith only [hp]

/-- Uniform lower bound for the actual gamma mean with `β=k-α`. -/
theorem gamma_mean_uniform_lower {k α : ℝ}
    (hα : 1 ≤ α) (hβ : 0 < k - α) :
    Real.sqrt (2 / (3 * (k - 1))) ≤
      (Real.Gamma (α + 1 / 2) * Real.Gamma (k - α)) /
        (Real.Gamma α * Real.Gamma (k - α + 1 / 2)) :=
  (gamma_mean_numeric_floor hα hβ).trans
    (gamma_mean_lower_bound (by linarith : 0 < α) hβ)

/-- The explicit right-angle gamma mean satisfies the lower bound used in
the decay estimate, throughout the full admissible parameter range. -/
theorem rightAngleGammaMean_uniform_lower {k h : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k - 2) :
    Real.sqrt (2 / (3 * (k - 1))) ≤ rightAngleGammaMean k h := by
  have hα : 1 ≤ (k - h) / 2 := by linarith
  have hβ : 0 < k - (k - h) / 2 := by linarith
  have hm := gamma_mean_uniform_lower hα hβ
  rw [show k - (k - h) / 2 = (k + h) / 2 by ring] at hm
  exact hm

end BLN
