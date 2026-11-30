import BLN.HarmonicIndependence
import Mathlib.Topology.Sequences

/-!
# Compactness of normalized nonnegative raked polynomials

The antipodal identity bounds a normalized nonnegative raked polynomial
between zero and two. Orthogonality on a full period then bounds each
actual harmonic coefficient by two. Finite-dimensional compactness gives
a coefficient-convergent subsequence whose limiting polynomial is still
globally nonnegative. No interpolation-limit or coalescence hypothesis
is used in the compactness proof.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter MeasureTheory
open scoped BigOperators Topology

theorem rakedPolynomial_le_two_of_nonneg {k : ℕ} (a b : Fin k → ℝ)
    (hn : ∀ t, 0 ≤ rakedPolynomial 1 a b t) (t : ℝ) :
    rakedPolynomial 1 a b t ≤ 2 := by
  have hp := hn (t + π)
  rw [rakedPolynomial_add_pi] at hp
  linarith

theorem abs_rakedPolynomial_zero_le_one_of_nonneg {k : ℕ} (a b : Fin k → ℝ)
    (hn : ∀ t, 0 ≤ rakedPolynomial 1 a b t) (t : ℝ) :
    |rakedPolynomial 0 a b t| ≤ 1 := by
  have he : rakedPolynomial 0 a b t = rakedPolynomial 1 a b t - 1 := by
    simp [rakedPolynomial]
  rw [he, abs_le]
  constructor
  · linarith [hn t]
  · linarith [rakedPolynomial_le_two_of_nonneg a b hn t]

theorem abs_integral_rakedPolynomial_mul_le_two_pi {k : ℕ}
    (a b : Fin k → ℝ) (hn : ∀ t, 0 ≤ rakedPolynomial 1 a b t)
    (g : ℝ → ℝ) (hg : ∀ t, |g t| ≤ 1) :
    |∫ t in (0 : ℝ)..(2 * π), rakedPolynomial 0 a b t * g t| ≤ 2 * π := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * π) (C := 1)
    (f := fun t => rakedPolynomial 0 a b t * g t) (by
      intro t _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_one₀ (abs_rakedPolynomial_zero_le_one_of_nonneg a b hn t)
        (abs_nonneg _) (hg t))
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    using h

/-- The true odd Fourier coefficients of a globally nonnegative
constant-one raked polynomial satisfy explicit uniform bounds. -/
theorem rakedPolynomial_coefficients_bounded {k : ℕ} (a b : Fin k → ℝ)
    (hn : ∀ t, 0 ≤ rakedPolynomial 1 a b t) :
    ∀ j, |a j| ≤ 2 ∧ |b j| ≤ 2 := by
  intro j
  constructor
  · have h := abs_integral_rakedPolynomial_mul_le_two_pi a b hn
      (fun t => cos (((2 * j.val + 1 : ℕ) : ℝ) * t)) (fun t => abs_cos_le_one _)
    rw [rakedPolynomial_cos_coefficient, abs_mul, abs_of_pos pi_pos] at h
    nlinarith [pi_pos]
  · have h := abs_integral_rakedPolynomial_mul_le_two_pi a b hn
      (fun t => sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) (fun t => abs_sin_le_one _)
    rw [rakedPolynomial_sin_coefficient, abs_mul, abs_of_pos pi_pos] at h
    nlinarith [pi_pos]

theorem norm_rakedCoefficients_le_two {k : ℕ} (v : CurveSpace k)
    (hn : ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v j).1) (fun j => (v j).2) t) :
    ‖v‖ ≤ 2 := by
  have h := rakedPolynomial_coefficients_bounded _ _ hn
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro j
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using h j

theorem continuous_rakedPolynomial_coefficients (k : ℕ) (constant t : ℝ) :
    Continuous (fun v : CurveSpace k =>
      rakedPolynomial constant (fun j => (v j).1) (fun j => (v j).2) t) := by
  unfold rakedPolynomial
  fun_prop

theorem nonnegative_rakedPolynomial_of_tendsto {k : ℕ}
    {v : ℕ → CurveSpace k} {w : CurveSpace k}
    (hv : Tendsto v atTop (𝓝 w))
    (hn : ∀ n t, 0 ≤ rakedPolynomial 1 (fun j => (v n j).1) (fun j => (v n j).2) t) :
    ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (w j).1) (fun j => (w j).2) t := by
  intro t
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((continuous_rakedPolynomial_coefficients k 1 t).tendsto w |>.comp hv) (fun n => hn n t)

/-- Bolzano--Weierstrass for the actual coefficient vectors of normalized
nonnegative raked polynomials, with preservation of global
nonnegativity at the coefficient limit. -/
theorem exists_subseq_tendsto_nonnegative_raked {k : ℕ}
    (v : ℕ → CurveSpace k)
    (hn : ∀ n t, 0 ≤ rakedPolynomial 1 (fun j => (v n j).1) (fun j => (v n j).2) t) :
    ∃ w : CurveSpace k, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 w) ∧
      ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (w j).1) (fun j => (w j).2) t := by
  have hball : ∀ n, v n ∈ Metric.closedBall (0 : CurveSpace k) 2 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_rakedCoefficients_le_two (v n) (hn n)
  obtain ⟨w, _, φ, hφ, hv⟩ := (isCompact_closedBall (0 : CurveSpace k) 2).tendsto_subseq hball
  exact ⟨w, φ, hφ, hv,
    nonnegative_rakedPolynomial_of_tendsto hv (fun n t => hn (φ n) t)⟩

end
end BLN.Geometry
