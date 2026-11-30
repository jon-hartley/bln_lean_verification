import BLN.CurveGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FunProp

/-!
# Uniqueness of the odd harmonic coefficients

Elementary full-period orthogonality integrals prove that the coefficient
map defining a zero-constant raked polynomial is injective.
-/

namespace BLN.Geometry

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators

private theorem integral_integer_cos (n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * π), cos ((n : ℝ) * t)) =
      if n = 0 then 2 * π else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, intervalIntegral.integral_comp_mul_left _ (by exact_mod_cast hn)]
    have hs : sin ((n : ℝ) * (2 * π)) = 0 := by
      simpa using sin_add_int_mul_two_pi (0 : ℝ) n
    simp [integral_cos, hs]

private theorem integral_integer_sin (n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * π), sin ((n : ℝ) * t)) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [intervalIntegral.integral_comp_mul_left _ (by exact_mod_cast hn)]
    simp [integral_sin, cos_int_mul_two_pi]

private theorem integrable_integer_cos (n : ℤ) :
    IntervalIntegrable (fun t : ℝ => cos ((n : ℝ) * t)) volume 0 (2 * π) := by
  apply Continuous.intervalIntegrable
  fun_prop

private theorem integrable_integer_sin (n : ℤ) :
    IntervalIntegrable (fun t : ℝ => sin ((n : ℝ) * t)) volume 0 (2 * π) := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem integral_integer_cos_cos (m n : ℤ) (hm : 0 < m) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..(2 * π), cos ((m : ℝ) * t) * cos ((n : ℝ) * t)) =
      if m = n then π else 0 := by
  have he : (fun t : ℝ => cos ((m : ℝ) * t) * cos ((n : ℝ) * t)) =
      fun t => (1 / 2 : ℝ) *
        (cos (((m + n : ℤ) : ℝ) * t) + cos (((m - n : ℤ) : ℝ) * t)) := by
    funext t
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (integrable_integer_cos _) (integrable_integer_cos _),
    integral_integer_cos, integral_integer_cos]
  have hsum : m + n ≠ 0 := by omega
  simp only [hsum, if_false, zero_add, sub_eq_zero]
  split_ifs <;> ring

theorem integral_integer_sin_sin (m n : ℤ) (hm : 0 < m) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..(2 * π), sin ((m : ℝ) * t) * sin ((n : ℝ) * t)) =
      if m = n then π else 0 := by
  have he : (fun t : ℝ => sin ((m : ℝ) * t) * sin ((n : ℝ) * t)) =
      fun t => (1 / 2 : ℝ) *
        (cos (((m - n : ℤ) : ℝ) * t) - cos (((m + n : ℤ) : ℝ) * t)) := by
    funext t
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (integrable_integer_cos _) (integrable_integer_cos _),
    integral_integer_cos, integral_integer_cos]
  have hsum : m + n ≠ 0 := by omega
  simp only [hsum, if_false, sub_zero, sub_eq_zero]
  split_ifs <;> ring

theorem integral_integer_sin_cos (m n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * π), sin ((m : ℝ) * t) * cos ((n : ℝ) * t)) = 0 := by
  have he : (fun t : ℝ => sin ((m : ℝ) * t) * cos ((n : ℝ) * t)) =
      fun t => (1 / 2 : ℝ) *
        (sin (((m + n : ℤ) : ℝ) * t) + sin (((m - n : ℤ) : ℝ) * t)) := by
    funext t
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, sin_add, sin_sub]
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (integrable_integer_sin _) (integrable_integer_sin _),
    integral_integer_sin, integral_integer_sin]
  ring

theorem integral_integer_cos_sin (m n : ℤ) :
    (∫ t in (0 : ℝ)..(2 * π), cos ((m : ℝ) * t) * sin ((n : ℝ) * t)) = 0 := by
  simpa only [mul_comm] using integral_integer_sin_cos n m

private theorem odd_frequencies_eq_iff {k : ℕ} (i j : Fin k) :
    (((2 * i.val + 1 : ℕ) : ℤ) = ((2 * j.val + 1 : ℕ) : ℤ)) ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    omega
  · rintro rfl
    rfl

theorem integral_odd_cos_cos {k : ℕ} (i j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π),
      cos (((2 * i.val + 1 : ℕ) : ℝ) * t) *
        cos (((2 * j.val + 1 : ℕ) : ℝ) * t)) = if i = j then π else 0 := by
  simpa only [Int.cast_natCast, odd_frequencies_eq_iff] using
    integral_integer_cos_cos ((2 * i.val + 1 : ℕ) : ℤ) ((2 * j.val + 1 : ℕ) : ℤ)
      (by positivity) (by positivity)

theorem integral_odd_sin_sin {k : ℕ} (i j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π),
      sin (((2 * i.val + 1 : ℕ) : ℝ) * t) *
        sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) = if i = j then π else 0 := by
  simpa only [Int.cast_natCast, odd_frequencies_eq_iff] using
    integral_integer_sin_sin ((2 * i.val + 1 : ℕ) : ℤ) ((2 * j.val + 1 : ℕ) : ℤ)
      (by positivity) (by positivity)

theorem integral_odd_sin_cos {k : ℕ} (i j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π),
      sin (((2 * i.val + 1 : ℕ) : ℝ) * t) *
        cos (((2 * j.val + 1 : ℕ) : ℝ) * t)) = 0 := by
  simpa only [Int.cast_natCast] using
    integral_integer_sin_cos ((2 * i.val + 1 : ℕ) : ℤ) ((2 * j.val + 1 : ℕ) : ℤ)

theorem integral_odd_cos_sin {k : ℕ} (i j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π),
      cos (((2 * i.val + 1 : ℕ) : ℝ) * t) *
        sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) = 0 := by
  simpa only [Int.cast_natCast] using
    integral_integer_cos_sin ((2 * i.val + 1 : ℕ) : ℤ) ((2 * j.val + 1 : ℕ) : ℤ)

theorem rakedPolynomial_cos_coefficient {k : ℕ} (a b : Fin k → ℝ) (j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π), rakedPolynomial 0 a b t *
      cos (((2 * j.val + 1 : ℕ) : ℝ) * t)) = a j * π := by
  classical
  simp only [rakedPolynomial, zero_add, Finset.sum_mul, add_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum (by
    intro i _
    apply Continuous.intervalIntegrable
    fun_prop)]
  have hterm (i : Fin k) :
      (∫ t in (0 : ℝ)..(2 * π),
        a i * (cos (((2 * i.val + 1 : ℕ) : ℝ) * t) *
          cos (((2 * j.val + 1 : ℕ) : ℝ) * t)) +
        b i * (sin (((2 * i.val + 1 : ℕ) : ℝ) * t) *
          cos (((2 * j.val + 1 : ℕ) : ℝ) * t))) =
        if i = j then a i * π else 0 := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_odd_cos_cos, integral_odd_sin_cos]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem rakedPolynomial_sin_coefficient {k : ℕ} (a b : Fin k → ℝ) (j : Fin k) :
    (∫ t in (0 : ℝ)..(2 * π), rakedPolynomial 0 a b t *
      sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) = b j * π := by
  classical
  simp only [rakedPolynomial, zero_add, Finset.sum_mul, add_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum (by
    intro i _
    apply Continuous.intervalIntegrable
    fun_prop)]
  have hterm (i : Fin k) :
      (∫ t in (0 : ℝ)..(2 * π),
        a i * (cos (((2 * i.val + 1 : ℕ) : ℝ) * t) *
          sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) +
        b i * (sin (((2 * i.val + 1 : ℕ) : ℝ) * t) *
          sin (((2 * j.val + 1 : ℕ) : ℝ) * t))) =
        if i = j then b i * π else 0 := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_odd_cos_sin, integral_odd_sin_sin]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Vanishing of a raked polynomial with zero constant term forces every
actual sine and cosine coefficient to vanish. -/
theorem rakedPolynomial_coefficients_eq_zero {k : ℕ} (a b : Fin k → ℝ)
    (h : rakedPolynomial 0 a b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · funext j
    have hj := rakedPolynomial_cos_coefficient a b j
    simp only [h, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_right pi_ne_zero
  · funext j
    have hj := rakedPolynomial_sin_coefficient a b j
    simp only [h, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_right pi_ne_zero

end

end BLN.Geometry
