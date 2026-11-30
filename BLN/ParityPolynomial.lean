import BLN.MomentPolynomials
import BLN.MomentIdentities

/-!
# Polynomial identity for the finite-case antiderivative

The numerator polynomial is defined by a one-step recurrence. Its identity
follows from the moment-polynomial recurrence, so it covers all degrees
without a boundary-coefficient convention.
-/

namespace BLN.MomentPolynomials

noncomputable section

open BLN.Analytic

def meanNumerator (k : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | h + 1, r => (k - ((h : ℝ) + 1)) * D k h r

def S (k : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | h + 1, r, x => (-1 : ℝ) ^ h * D k h r + (k + (h : ℝ)) * x * S k h r x

def SPrime (k : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | h + 1, r, x => (k + (h : ℝ)) * (S k h r x + x * SPrime k h r x)

theorem S_hasDerivAt (k r x : ℝ) (h : ℕ) :
    HasDerivAt (S k h r) (SPrime k h r x) x := by
  induction h with
  | zero => simpa only [S, SPrime] using hasDerivAt_const x (0 : ℝ)
  | succ h ih =>
      have hd := (hasDerivAt_const x ((-1 : ℝ) ^ h * D k h r)).add
        ((((hasDerivAt_id x).const_mul (k + (h : ℝ))).mul ih))
      convert hd using 1
      dsimp only [SPrime, id_eq]
      ring

theorem D_succ_eq_meanNumerator (k r : ℝ) (h : ℕ) :
    D k (h + 1) r = (k + (h : ℝ)) * meanNumerator k h r -
      (2 * (h : ℝ) + 1) * r * D k h r := by
  cases h with
  | zero => simp [D, meanNumerator]
  | succ h =>
      rw [D, meanNumerator]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

/-- The exact polynomial identity behind the general parity primitive. -/
theorem S_identity (k r x : ℝ) (h : ℕ) :
    Q r x * ((k - (h : ℝ)) * S k h r x + x * SPrime k h r x) -
      (2 * k - 1) * x * (x - r) * S k h r x =
        (-1 : ℝ) ^ h * (D k h r * x - meanNumerator k h r) -
          risingProduct k h * x ^ h * (x - 1) := by
  induction h with
  | zero => simp [S, SPrime, D, meanNumerator, risingProduct, ascendingProduct]
  | succ h ih =>
      simp only [S, SPrime, Nat.cast_succ]
      calc
        _ = (-1 : ℝ) ^ h * D k h r *
              ((k - ((h : ℝ) + 1)) * Q r x - (2 * k - 1) * x * (x - r)) +
            (k + (h : ℝ)) * x *
              (Q r x * ((k - (h : ℝ)) * S k h r x + x * SPrime k h r x) -
                (2 * k - 1) * x * (x - r) * S k h r x) := by ring
        _ = _ := by
          rw [ih, risingProduct_succ, D_succ_eq_meanNumerator]
          simp only [meanNumerator, pow_succ]
          unfold Q
          ring

end

end BLN.MomentPolynomials

namespace BLN.Analytic

noncomputable section

open BLN.MomentPolynomials

theorem D_mul_mean_eq_numerator {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    D (k : ℝ) h r * mean k h r = meanNumerator (k : ℝ) h r := by
  cases h with
  | zero => rw [centered_mean_eq_one (by omega) hrlo hrhi]; simp [D, meanNumerator]
  | succ h =>
      rw [mean_eq_polynomialMean hk hh hrlo hrhi]
      unfold polynomialMean meanNumerator
      have hD := ne_of_gt (D_pos hk hh hrlo hrhi)
      field_simp

end

end BLN.Analytic
