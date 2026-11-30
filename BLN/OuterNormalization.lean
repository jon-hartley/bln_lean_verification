import BLN.BalancedReference

/-!
# Exact outer normalization for every admissible imbalance

The identities here concern the actual improper integrals in `Problem`.
They are obtained from the proved moment recurrence and its bilinear
polynomial identity, rather than assumed as analytic normalization data.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set
open BLN.MomentPolynomials

theorem outerMass_eq_moments {k h : ℕ} (hk : 0 < k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    outerMass k h r = mean k h r * moment k (k - 1 - h) (-r) + moment k (k - h) (-r) := by
  have hrlo' : -1 < -r := by linarith
  have hrhi' : -r < 1 := by linarith
  have hidx : k - 1 - h + 1 = k - h := by omega
  have h0 := (moment_integrable (by omega : k - 1 - h < 2 * k) hrlo' hrhi').integrableOn
    (s := Ioi (0 : ℝ))
  have h1 := (moment_integrable (by omega : k - h < 2 * k) hrlo' hrhi').integrableOn
    (s := Ioi (0 : ℝ))
  have heq : (fun x : ℝ => (mean k h r + x) *
      powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) (-r) x) =
      (fun x => mean k h r * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) (-r) x +
        powerWeight (k - h) ((k : ℝ) + 1 / 2) (-r) x) := by
    funext x
    rw [← hidx, ← powerWeight_mul_pow (k - 1 - h) 1]
    simp only [pow_one]
    ring
  unfold outerMass
  rw [heq, integral_add (h0.const_mul _) h1, integral_const_mul]
  rfl

theorem centered_outer_eq_twice_moment {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    outerMass k 0 r = 2 * moment k (k - 1) (-r) := by
  rw [outerMass_eq_moments hk (by omega) hrlo hrhi,
    centered_mean_eq_one hk hrlo hrhi]
  simp only [Nat.sub_zero, one_mul]
  rw [moment_inversion (j := k) (l := k - 1) (by omega) (by linarith) (by linarith)]
  ring

/-- Cross-multiplied normalization at a nonzero imbalance. -/
theorem outerMass_normalization_succ {k h : ℕ} (hk : 2 ≤ k) (hh : h + 1 ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    D (k : ℝ) (h + 1) r * outerMass k (h + 1) r =
      risingProduct (k : ℝ) (h + 1) * outerMass k 0 r := by
  have hrlo' : -1 < -r := by linarith
  have hrhi' : -r < 1 := by linarith
  have h0 := D_mul_centered_moment hk (by omega : h ≤ k - 1) hrlo' hrhi'
  have h1 := D_mul_centered_moment hk hh hrlo' hrhi'
  have hmu : mean k (h + 1) r * D (k : ℝ) (h + 1) r =
      ((k : ℝ) - ((h : ℝ) + 1)) * D (k : ℝ) h r := by
    rw [mean_eq_polynomialMean hk hh hrlo hrhi]
    exact div_mul_cancel₀ _ (ne_of_gt (D_pos hk hh hrlo hrhi))
  have hf : fallingProduct (k : ℝ) (h + 1) ≠ 0 :=
    ne_of_gt (fallingProduct_pos (by omega : h + 1 < k))
  have hidx : k - (h + 1) = k - 1 - h := by omega
  rw [outerMass_eq_moments (by omega) hh hrlo hrhi,
    centered_outer_eq_twice_moment (by omega) hrlo hrhi, hidx]
  apply mul_right_cancel₀ hf
  calc
    _ = (mean k (h + 1) r * D (k : ℝ) (h + 1) r) *
          (fallingProduct (k : ℝ) (h + 1) * moment k (k - 1 - (h + 1)) (-r)) +
        ((k : ℝ) - ((h : ℝ) + 1)) * D (k : ℝ) (h + 1) r *
          (fallingProduct (k : ℝ) h * moment k (k - 1 - h) (-r)) := by
      rw [fallingProduct]
      ring
    _ = ((k : ℝ) - ((h : ℝ) + 1)) *
        (D (k : ℝ) h r * D (k : ℝ) (h + 1) (-r) +
          D (k : ℝ) (h + 1) r * D (k : ℝ) h (-r)) * moment k (k - 1) (-r) := by
      rw [hmu, ← h0, ← h1]
      ring
    _ = ((k : ℝ) - ((h : ℝ) + 1)) *
        (2 * (k : ℝ) * fallingProduct (k : ℝ) h * ascendingProduct (k : ℝ) h) *
          moment k (k - 1) (-r) := by
      rw [add_comm (D (k : ℝ) h r * D (k : ℝ) (h + 1) (-r)), D_outer_normalization]
    _ = _ := by
      rw [risingProduct_succ_shift, fallingProduct]
      ring

/-- Exact all-index outer normalization for the actual obstruction. -/
theorem outerMass_normalization {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    D (k : ℝ) h r * outerMass k h r = risingProduct (k : ℝ) h * outerMass k 0 r := by
  cases h with
  | zero => simp [D, risingProduct, ascendingProduct]
  | succ h => exact outerMass_normalization_succ hk hh hrlo hrhi

/-- Closed formula for the actual outer integral. -/
theorem outerMass_eq_closed {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    outerMass k h r = risingProduct (k : ℝ) h * centeredBeta k /
      (D (k : ℝ) h r * centeredScale k r) := by
  have hd := D_pos hk hh hrlo hrhi
  have hs := centeredScale_pos (k := k) hrlo
  apply (eq_div_iff (mul_ne_zero (ne_of_gt hd) (ne_of_gt hs))).2
  calc
    _ = centeredScale k r * (D (k : ℝ) h r * outerMass k h r) := by ring
    _ = centeredScale k r * (risingProduct (k : ℝ) h * outerMass k 0 r) := by
      rw [outerMass_normalization hk hh hrlo hrhi]
    _ = risingProduct (k : ℝ) h * (centeredScale k r * outerMass k 0 r) := by ring
    _ = _ := by rw [centered_outer_normalization (by omega) hrlo hrhi]

end

end BLN.Analytic
