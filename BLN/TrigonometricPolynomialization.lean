import BLN.CurveGeometry
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial coordinates for zero-constant raked polynomials

The real and imaginary parts of `(1 + iX)^n` are constructed by an
elementary real-polynomial recurrence. On a semicircle centered at `c`,
the tangent coordinate then represents a zero-constant raked polynomial
as a nonvanishing cosine factor times a polynomial of degree at most
`2k-1`. No trigonometric zero-counting statement is assumed.
-/

namespace BLN.Geometry

noncomputable section

open Real Polynomial
open scoped BigOperators

def tangentHarmonicPair : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | n + 1 =>
      let z := tangentHarmonicPair n
      (z.1 - X * z.2, z.2 + X * z.1)

def tangentCosPolynomial (n : ℕ) : Polynomial ℝ := (tangentHarmonicPair n).1

def tangentSinPolynomial (n : ℕ) : Polynomial ℝ := (tangentHarmonicPair n).2

@[simp] theorem tangentCosPolynomial_zero : tangentCosPolynomial 0 = 1 := rfl
@[simp] theorem tangentSinPolynomial_zero : tangentSinPolynomial 0 = 0 := rfl

@[simp] theorem tangentCosPolynomial_succ (n : ℕ) :
    tangentCosPolynomial (n + 1) = tangentCosPolynomial n - X * tangentSinPolynomial n := rfl

@[simp] theorem tangentSinPolynomial_succ (n : ℕ) :
    tangentSinPolynomial (n + 1) = tangentSinPolynomial n + X * tangentCosPolynomial n := rfl

theorem tangentHarmonic_natDegree (n : ℕ) :
    (tangentCosPolynomial n).natDegree ≤ n ∧
      (tangentSinPolynomial n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      constructor
      · rw [tangentCosPolynomial_succ]
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact ih.1.trans (Nat.le_succ n)
        · apply natDegree_mul_le.trans
          simpa [Nat.add_comm] using Nat.add_le_add_left ih.2 1
      · rw [tangentSinPolynomial_succ]
        apply (natDegree_add_le _ _).trans
        apply max_le
        · exact ih.2.trans (Nat.le_succ n)
        · apply natDegree_mul_le.trans
          simpa [Nat.add_comm] using Nat.add_le_add_left ih.1 1

theorem tangentHarmonic_eval (n : ℕ) {u : ℝ} (hu : cos u ≠ 0) :
    cos u ^ n * (tangentCosPolynomial n).eval (tan u) = cos ((n : ℝ) * u) ∧
      cos u ^ n * (tangentSinPolynomial n).eval (tan u) = sin ((n : ℝ) * u) := by
  have ht : cos u * tan u = sin u := by
    rw [tan_eq_sin_div_cos]
    field_simp
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [tangentCosPolynomial_succ, tangentSinPolynomial_succ,
        eval_sub, eval_add, eval_mul, eval_X, pow_succ, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, cos_add, sin_add]
      constructor
      · calc
          cos u ^ n * cos u *
              ((tangentCosPolynomial n).eval (tan u) -
                tan u * (tangentSinPolynomial n).eval (tan u)) =
              (cos u ^ n * (tangentCosPolynomial n).eval (tan u)) * cos u -
                (cos u ^ n * (tangentSinPolynomial n).eval (tan u)) *
                  (cos u * tan u) := by ring
          _ = _ := by rw [ih.1, ih.2, ht]
      · calc
          cos u ^ n * cos u *
              ((tangentSinPolynomial n).eval (tan u) +
                tan u * (tangentCosPolynomial n).eval (tan u)) =
              (cos u ^ n * (tangentSinPolynomial n).eval (tan u)) * cos u +
                (cos u ^ n * (tangentCosPolynomial n).eval (tan u)) *
                  (cos u * tan u) := by ring
          _ = _ := by rw [ih.1, ih.2, ht]

def tangentShiftedHarmonic (n : ℕ) (c a b : ℝ) : Polynomial ℝ :=
  C (a * cos ((n : ℝ) * c) + b * sin ((n : ℝ) * c)) * tangentCosPolynomial n +
    C (b * cos ((n : ℝ) * c) - a * sin ((n : ℝ) * c)) * tangentSinPolynomial n

theorem tangentShiftedHarmonic_natDegree (n : ℕ) (c a b : ℝ) :
    (tangentShiftedHarmonic n c a b).natDegree ≤ n := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (tangentHarmonic_natDegree n).1
  · exact (natDegree_C_mul_le _ _).trans (tangentHarmonic_natDegree n).2

theorem tangentShiftedHarmonic_eval (n : ℕ) (c a b t : ℝ)
    (ht : cos (t - c) ≠ 0) :
    cos (t - c) ^ n * (tangentShiftedHarmonic n c a b).eval (tan (t - c)) =
      a * cos ((n : ℝ) * t) + b * sin ((n : ℝ) * t) := by
  have hi := tangentHarmonic_eval n ht
  have hn : (n : ℝ) * t = (n : ℝ) * (t - c) + (n : ℝ) * c := by ring
  simp only [tangentShiftedHarmonic, eval_add, eval_mul, eval_C]
  calc
    cos (t - c) ^ n *
        ((a * cos ((n : ℝ) * c) + b * sin ((n : ℝ) * c)) *
          (tangentCosPolynomial n).eval (tan (t - c)) +
        (b * cos ((n : ℝ) * c) - a * sin ((n : ℝ) * c)) *
          (tangentSinPolynomial n).eval (tan (t - c))) =
      (a * cos ((n : ℝ) * c) + b * sin ((n : ℝ) * c)) *
        (cos (t - c) ^ n * (tangentCosPolynomial n).eval (tan (t - c))) +
      (b * cos ((n : ℝ) * c) - a * sin ((n : ℝ) * c)) *
        (cos (t - c) ^ n * (tangentSinPolynomial n).eval (tan (t - c))) := by ring
    _ = _ := by rw [hi.1, hi.2, hn, cos_add, sin_add]; ring

theorem cosine_tangent_denominator (u : ℝ) (hu : cos u ≠ 0) :
    cos u ^ 2 * (1 + tan u ^ 2) = 1 := by
  have ht : cos u * tan u = sin u := by
    rw [tan_eq_sin_div_cos]
    field_simp
  calc
    cos u ^ 2 * (1 + tan u ^ 2) = cos u ^ 2 + (cos u * tan u) ^ 2 := by ring
    _ = 1 := by rw [ht, add_comm, sin_sq_add_cos_sq]

theorem cosine_tangent_denominator_pow (m : ℕ) {u : ℝ} (hu : cos u ≠ 0) :
    cos u ^ (2 * m) * (1 + tan u ^ 2) ^ m = 1 := by
  rw [pow_mul, ← mul_pow, cosine_tangent_denominator u hu, one_pow]

theorem tangentShiftedHarmonic_padded_eval (n m : ℕ) (c a b t : ℝ)
    (ht : cos (t - c) ≠ 0) :
    cos (t - c) ^ (n + 2 * m) *
        (((1 + X ^ 2) ^ m * tangentShiftedHarmonic n c a b).eval (tan (t - c))) =
      a * cos ((n : ℝ) * t) + b * sin ((n : ℝ) * t) := by
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X, pow_add]
  calc
    cos (t - c) ^ n * cos (t - c) ^ (2 * m) *
        ((1 + tan (t - c) ^ 2) ^ m *
          (tangentShiftedHarmonic n c a b).eval (tan (t - c))) =
      (cos (t - c) ^ (2 * m) * (1 + tan (t - c) ^ 2) ^ m) *
        (cos (t - c) ^ n * (tangentShiftedHarmonic n c a b).eval (tan (t - c))) := by ring
    _ = _ := by
      rw [cosine_tangent_denominator_pow m ht, one_mul,
        tangentShiftedHarmonic_eval n c a b t ht]

def rakedTangentPolynomial {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) : Polynomial ℝ :=
  ∑ j, (1 + X ^ 2) ^ (k - j.val - 1) *
    tangentShiftedHarmonic (2 * j.val + 1) c (a j) (b j)

theorem rakedTangentPolynomial_natDegree {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) :
    (rakedTangentPolynomial c a b).natDegree ≤ 2 * k - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  have hbase : (1 + X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le <;> norm_num
  have hpow : ((1 + X ^ 2 : Polynomial ℝ) ^ (k - j.val - 1)).natDegree ≤
      (k - j.val - 1) * 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hbase)
  have hdeg := natDegree_mul_le.trans
    (Nat.add_le_add hpow (tangentShiftedHarmonic_natDegree
      (2 * j.val + 1) c (a j) (b j)))
  have hj := j.isLt
  have he : (k - j.val - 1) * 2 + (2 * j.val + 1) = 2 * k - 1 := by omega
  simpa only [he] using hdeg

theorem rakedTangentPolynomial_eval {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (t : ℝ) (ht : cos (t - c) ≠ 0) :
    rakedPolynomial 0 a b t = cos (t - c) ^ (2 * k - 1) *
      (rakedTangentPolynomial c a b).eval (tan (t - c)) := by
  classical
  simp only [rakedPolynomial, zero_add, rakedTangentPolynomial, eval_finset_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have he : (2 * j.val + 1) + 2 * (k - j.val - 1) = 2 * k - 1 := by omega
  rw [← he]
  exact (tangentShiftedHarmonic_padded_eval (2 * j.val + 1)
    (k - j.val - 1) c (a j) (b j) t ht).symm

/-- A concrete polynomial representation on every positive or negative cosine
coordinate chart, with the sharp degree bound needed for interpolation. -/
theorem rakedPolynomial_tangent_representation {k : ℕ} (c : ℝ)
    (a b : Fin k → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * k - 1 ∧
      ∀ t : ℝ, cos (t - c) ≠ 0 →
        rakedPolynomial 0 a b t = cos (t - c) ^ (2 * k - 1) * P.eval (tan (t - c)) :=
  ⟨rakedTangentPolynomial c a b, rakedTangentPolynomial_natDegree c a b,
    rakedTangentPolynomial_eval c a b⟩

end

end BLN.Geometry
