import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Int.Cast.Field

/-!
# The reference polynomial primitive

This file proves the elementary real polynomial primitive and beta
normalization identities used in the analytic proof.
-/

namespace BLN.Reference

noncomputable section

open Finset

/-- Elementary beta recurrence beginning with B(1/2,1)=2. -/
def betaValue (k : ℕ) : ℚ :=
  (List.range (k - 1)).foldl
    (fun a i => a * mkRat (2 * (i + 1) : ℕ) (2 * (i + 1) + 1)) 2

/-- The direct coefficient formula for the reference polynomial `P_k`. -/
def referenceP (k : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range k,
    (-1 : ℝ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℝ) /
      (2 * (j : ℝ) + 1) * y ^ j

/-- The odd primitive of `(z²-1)^(k-1)`. -/
def referencePrimitive (k : ℕ) (z : ℝ) : ℝ :=
  z * referenceP k (z ^ 2)

theorem referencePrimitive_eq_sum (k : ℕ) (z : ℝ) :
    referencePrimitive k z =
      ∑ j ∈ range k,
        (-1 : ℝ) ^ (k - 1 - j) * (Nat.choose (k - 1) j : ℝ) /
          (2 * (j : ℝ) + 1) * z ^ (2 * j + 1) := by
  unfold referencePrimitive referenceP
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hz : z ^ (2 * j + 1) = (z ^ 2) ^ j * z := by rw [pow_succ, pow_mul]
  rw [hz]
  ring

theorem referencePrimitive_zero (k : ℕ) : referencePrimitive k 0 = 0 := by
  simp [referencePrimitive]

theorem hasDerivAt_referencePrimitive_succ (n : ℕ) (z : ℝ) :
    HasDerivAt (referencePrimitive (n + 1)) ((z ^ 2 - 1) ^ n) z := by
  have hterm (j : ℕ) :
      HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) /
          (2 * (j : ℝ) + 1) * x ^ (2 * j + 1))
        ((-1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) * z ^ (2 * j)) z := by
    have hd : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    convert (hasDerivAt_pow (2 * j + 1) z).const_mul
      ((-1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) / (2 * (j : ℝ) + 1)) using 1
    norm_num
    field_simp
    ring
  have hs := HasDerivAt.sum (u := range (n + 1)) (fun j _ => hterm j)
  have hp : referencePrimitive (n + 1) =
      fun x : ℝ => ∑ j ∈ range (n + 1),
        (-1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) /
          (2 * (j : ℝ) + 1) * x ^ (2 * j + 1) := by
    funext x
    simpa only [Nat.add_sub_cancel] using referencePrimitive_eq_sum (n + 1) x
  rw [hp]
  convert hs using 1
  rw [sub_eq_add_neg, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_mul]
  ring

theorem hasDerivAt_referencePrimitive {k : ℕ} (hk : 0 < k) (z : ℝ) :
    HasDerivAt (referencePrimitive k) ((z ^ 2 - 1) ^ (k - 1)) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
  simpa only [Nat.succ_sub_one] using hasDerivAt_referencePrimitive_succ n z

/-- Integration by parts, expressed as an identity of explicit polynomials. -/
theorem referencePrimitive_recurrence (n : ℕ) (z : ℝ) :
    (2 * (n : ℝ) + 3) * referencePrimitive (n + 2) z +
      (2 * (n : ℝ) + 2) * referencePrimitive (n + 1) z =
      z * (z ^ 2 - 1) ^ (n + 1) := by
  let G : ℝ → ℝ := fun x =>
    (2 * (n : ℝ) + 3) * referencePrimitive (n + 2) x +
      (2 * (n : ℝ) + 2) * referencePrimitive (n + 1) x -
      x * (x ^ 2 - 1) ^ (n + 1)
  have hG (x : ℝ) : HasDerivAt G 0 x := by
    have h1 := hasDerivAt_referencePrimitive_succ (n + 1) x
    have h2 := hasDerivAt_referencePrimitive_succ n x
    have h3 := (hasDerivAt_id x).mul
      (((hasDerivAt_pow 2 x).sub_const 1).pow (n + 1))
    convert (((h1.const_mul (2 * (n : ℝ) + 3)).add
      (h2.const_mul (2 * (n : ℝ) + 2))).sub h3) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.add_sub_cancel, pow_one, id_eq]
    rw [pow_succ (x ^ 2 - 1) n]
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun x => (hG x).differentiableAt) (fun x => (hG x).deriv) z 0
  have hzero : G 0 = 0 := by simp [G, referencePrimitive_zero]
  rw [hzero] at hc
  exact sub_eq_zero.mp hc

theorem referenceP_one_recurrence (n : ℕ) :
    (2 * (n : ℝ) + 3) * referenceP (n + 2) 1 =
      -(2 * (n : ℝ) + 2) * referenceP (n + 1) 1 := by
  have h := referencePrimitive_recurrence n 1
  simp only [referencePrimitive, one_pow, one_mul, sub_self,
    zero_pow (Nat.succ_ne_zero n), mul_zero] at h
  linarith

/-- The explicit beta normalization obeys the
standard two-step integral recurrence. -/
theorem betaValue_succ (k : ℕ) (hk : 0 < k) :
    betaValue (k + 1) = betaValue k * (2 * (k : ℚ)) / (2 * (k : ℚ) + 1) := by
  have hrange : k = (k - 1) + 1 := by omega
  unfold betaValue
  rw [Nat.add_sub_cancel, hrange, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← hrange, Rat.mkRat_eq_divInt, Rat.divInt_eq_div]
  push_cast
  ring

theorem referenceP_one_succ (n : ℕ) :
    referenceP (n + 1) 1 = (-1 : ℝ) ^ n * (betaValue (n + 1) : ℝ) / 2 := by
  induction n with
  | zero => norm_num [referenceP, betaValue]
  | succ n ih =>
    have hd : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have hp : referenceP (n + 2) 1 =
        -(2 * (n : ℝ) + 2) * referenceP (n + 1) 1 / (2 * (n : ℝ) + 3) := by
      apply (eq_div_iff hd).mpr
      nlinarith [referenceP_one_recurrence n]
    have hb := betaValue_succ (n + 1) (by omega)
    change referenceP (n + 2) 1 =
      (-1 : ℝ) ^ (n + 1) * (betaValue (n + 1 + 1) : ℝ) / 2
    rw [hp, ih, hb, pow_succ]
    push_cast
    ring

/-- Exact normalization at the endpoint by the beta recurrence. -/
theorem referenceP_one {k : ℕ} (hk : 0 < k) :
    referenceP k 1 = (-1 : ℝ) ^ (k - 1) * (betaValue k : ℝ) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
  simpa only [Nat.succ_sub_one] using referenceP_one_succ n

end

end BLN.Reference
