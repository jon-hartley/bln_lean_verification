import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Differential identities for the moment-polynomial recurrence

These are the actual recursively defined polynomials in the manuscript.
Their identification with the improper moment integrals is proved
separately in `BLN.MomentIdentities`. The derivative and Riccati results in
this file are proved for the recurrence itself, without assuming that bridge.
-/

namespace BLN.MomentPolynomials

noncomputable section

def D (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => k - r
  | h + 2, r => (k ^ 2 - ((h : ℝ) + 1) ^ 2) * D k h r -
      (2 * ((h : ℝ) + 1) + 1) * r * D k (h + 1) r

def DPrime (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => -1
  | h + 2, r => (k ^ 2 - ((h : ℝ) + 1) ^ 2) * DPrime k h r -
      (2 * ((h : ℝ) + 1) + 1) *
        (D k (h + 1) r + r * DPrime k (h + 1) r)

theorem D_hasDerivAt (k : ℝ) (h : ℕ) (r : ℝ) :
    HasDerivAt (D k h) (DPrime k h r) r := by
  induction h using Nat.twoStepInduction with
  | zero => simpa only [D, DPrime] using (hasDerivAt_const r (1 : ℝ))
  | one => simpa only [D, DPrime, id_eq, zero_sub] using
      (hasDerivAt_const r k).sub (hasDerivAt_id r)
  | more h ih ih1 =>
      have hx := ih.const_mul (k ^ 2 - ((h : ℝ) + 1) ^ 2)
      have hy := ((hasDerivAt_id r).mul ih1).const_mul (2 * ((h : ℝ) + 1) + 1)
      simpa only [D, DPrime, id_eq, one_mul, mul_assoc] using hx.sub hy

/-- Both first-order recurrence identities, with no division by `1-r^2`. -/
theorem D_differential_pair (k r : ℝ) (h : ℕ) :
    (1 - r ^ 2) * DPrime k h r =
      D k (h + 1) r + (((h : ℝ) + 1) * r - k) * D k h r ∧
    (1 - r ^ 2) * DPrime k (h + 1) r =
      (k ^ 2 - ((h : ℝ) + 1) ^ 2) * D k h r -
        (k + ((h : ℝ) + 1) * r) * D k (h + 1) r := by
  induction h with
  | zero =>
      simp only [D, DPrime, Nat.cast_zero]
      constructor <;> ring
  | succ h ih =>
      have ih0 := ih.1
      have ih1 := ih.2
      constructor
      · rw [show h + 1 + 1 = h + 2 by omega, D]
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith only [ih1]
      · rw [show h + 1 + 1 = h + 2 by omega, DPrime, D]
        simp only [Nat.cast_add, Nat.cast_one]
        linear_combination
          (k ^ 2 - ((h : ℝ) + 1) ^ 2) * ih0 -
          (2 * ((h : ℝ) + 1) + 1) * r * ih1

def polynomialMean (k : ℝ) (h : ℕ) (r : ℝ) : ℝ :=
  (k - ((h : ℝ) + 1)) * D k h r / D k (h + 1) r

/-- The moment mean's Riccati law, proved directly for the polynomial quotient. -/
theorem polynomialMean_hasDerivAt (k r : ℝ) (h : ℕ)
    (hc : 1 - r ^ 2 ≠ 0) (hD : D k (h + 1) r ≠ 0) :
    HasDerivAt (polynomialMean k h)
      ((k - ((h : ℝ) + 1) +
        2 * ((h : ℝ) + 1) * r * polynomialMean k h r -
        (k + ((h : ℝ) + 1)) * (polynomialMean k h r) ^ 2) /
          (1 - r ^ 2)) r := by
  have hd := ((D_hasDerivAt k h r).const_mul (k - ((h : ℝ) + 1))).div
    (D_hasDerivAt k (h + 1) r) hD
  have hp := D_differential_pair k r h
  have hm : polynomialMean k h r * D k (h + 1) r =
      (k - ((h : ℝ) + 1)) * D k h r := by
    exact div_mul_cancel₀ _ hD
  convert hd using 1
  apply (div_eq_div_iff hc (pow_ne_zero 2 hD)).2
  linear_combination
    -(k - ((h : ℝ) + 1)) * D k (h + 1) r * hp.1 +
      (k - ((h : ℝ) + 1)) * D k h r * hp.2 +
      (2 * ((h : ℝ) + 1) * r * D k (h + 1) r -
        (k + ((h : ℝ) + 1)) *
          (polynomialMean k h r * D k (h + 1) r +
            (k - ((h : ℝ) + 1)) * D k h r)) * hm

/-- Consecutive descending factors `(k-1) ... (k-h)`. -/
def fallingProduct (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => (k - ((h : ℝ) + 1)) * fallingProduct k h

/-- Consecutive ascending factors `(k+1) ... (k+h)`. -/
def ascendingProduct (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => (k + ((h : ℝ) + 1)) * ascendingProduct k h

/-- The rising product `k (k+1) ... (k+h-1)`. -/
def risingProduct (k : ℝ) (h : ℕ) : ℝ := ascendingProduct (k - 1) h

theorem risingProduct_succ (k : ℝ) (h : ℕ) :
    risingProduct k (h + 1) = (k + (h : ℝ)) * risingProduct k h := by
  unfold risingProduct
  rw [ascendingProduct]
  ring

theorem risingProduct_succ_shift (k : ℝ) (h : ℕ) :
    risingProduct k (h + 1) = k * ascendingProduct k h := by
  induction h with
  | zero => simp [risingProduct, ascendingProduct]
  | succ h ih =>
      rw [risingProduct_succ, ih, ascendingProduct]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

theorem risingProduct_pos {k : ℝ} (hk : 0 < k) (h : ℕ) : 0 < risingProduct k h := by
  induction h with
  | zero => norm_num [risingProduct, ascendingProduct]
  | succ h ih =>
      rw [risingProduct_succ]
      exact mul_pos (by positivity) ih

theorem D_at_one (k : ℝ) (h : ℕ) : D k h 1 = fallingProduct k h := by
  induction h using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [D, fallingProduct, Nat.cast_zero, zero_add, mul_one]
  | more h ih ih1 =>
      rw [D, ih, ih1]
      simp only [fallingProduct, Nat.cast_add, Nat.cast_one]
      ring

theorem D_at_neg_one (k : ℝ) (h : ℕ) : D k h (-1) = ascendingProduct k h := by
  induction h using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [D, ascendingProduct, Nat.cast_zero, zero_add, mul_one, sub_neg_eq_add]
  | more h ih ih1 =>
      rw [D, ih, ih1]
      simp only [ascendingProduct, Nat.cast_add, Nat.cast_one]
      ring

/-- The exact bilinear cancellation giving the outer normalization. -/
theorem D_outer_normalization (k r : ℝ) (h : ℕ) :
    D k (h + 1) r * D k h (-r) + D k h r * D k (h + 1) (-r) =
      2 * k * fallingProduct k h * ascendingProduct k h := by
  induction h with
  | zero => simp only [D, fallingProduct, ascendingProduct]; ring
  | succ h ih =>
      rw [show h + 1 + 1 = h + 2 by omega, D, D, fallingProduct, ascendingProduct]
      linear_combination (k ^ 2 - ((h : ℝ) + 1) ^ 2) * ih


end

end BLN.MomentPolynomials
