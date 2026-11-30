import BLN.Problem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The two projective coordinates on a semicircle

This file proves the actual trigonometric identities and Jacobians used
to turn the endpoint integrals into the concrete analytic obstructions.
The inner and outer arcs use different branches and different quadratics.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

def innerCoordinate (L u : ℝ) : ℝ := sin u / sin (L - u)

def outerCoordinate (L u : ℝ) : ℝ := sin u / sin (u - L)

theorem sin_length_pos {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    0 < sin L := sin_pos_of_pos_of_lt_pi hL0 hLpi

theorem sin_inner_difference_pos {L u : ℝ} (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) : 0 < sin (L - u) :=
  sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.2) (by linarith [hu.1])

theorem sin_outer_difference_pos {L u : ℝ} (hL0 : 0 < L)
    (hu : u ∈ Ioo L π) : 0 < sin (u - L) :=
  sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.1) (by linarith [hu.2])

theorem innerCoordinate_pos {L u : ℝ} (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) : 0 < innerCoordinate L u :=
  div_pos (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans hLpi))
    (sin_inner_difference_pos hLpi hu)

theorem outerCoordinate_pos {L u : ℝ} (hL0 : 0 < L)
    (hu : u ∈ Ioo L π) : 0 < outerCoordinate L u :=
  div_pos (sin_pos_of_pos_of_lt_pi (hL0.trans hu.1) hu.2)
    (sin_outer_difference_pos hL0 hu)

theorem projective_parameter_mem {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    -cos L ∈ Ioo (-1 : ℝ) 1 := by
  have hcos := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
    ⟨hL0.le, hLpi.le⟩ hL0
  have hcos' := strictAntiOn_cos ⟨hL0.le, hLpi.le⟩
    ⟨pi_pos.le, le_rfl⟩ hLpi
  simp only [cos_zero, cos_pi] at hcos hcos'
  constructor <;> linarith

theorem inner_quadratic_identity {L u : ℝ} (hden : sin (L - u) ≠ 0) :
    Analytic.Q (-cos L) (innerCoordinate L u) =
      (sin L / sin (L - u)) ^ 2 := by
  have htrig : sin u ^ 2 + 2 * cos L * sin u * sin (L - u) +
      sin (L - u) ^ 2 = sin L ^ 2 := by
    rw [sin_sub]
    linear_combination sin L ^ 2 * sin_sq_add_cos_sq u -
      sin u ^ 2 * sin_sq_add_cos_sq L
  unfold Analytic.Q innerCoordinate
  field_simp [hden]
  linear_combination sin (L - u) ^ 3 * htrig

theorem outer_quadratic_identity {L u : ℝ} (hden : sin (u - L) ≠ 0) :
    Analytic.Q (cos L) (outerCoordinate L u) =
      (sin L / sin (u - L)) ^ 2 := by
  have htrig : sin u ^ 2 - 2 * cos L * sin u * sin (u - L) +
      sin (u - L) ^ 2 = sin L ^ 2 := by
    rw [sin_sub]
    linear_combination sin L ^ 2 * sin_sq_add_cos_sq u -
      sin u ^ 2 * sin_sq_add_cos_sq L
  unfold Analytic.Q outerCoordinate
  field_simp [hden]
  linear_combination sin (u - L) ^ 3 * htrig

theorem inner_sqrt_identity {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) :
    sqrt (Analytic.Q (-cos L) (innerCoordinate L u)) = sin L / sin (L - u) := by
  rw [inner_quadratic_identity (sin_inner_difference_pos hLpi hu).ne',
    sqrt_sq (div_pos (sin_length_pos hL0 hLpi)
      (sin_inner_difference_pos hLpi hu)).le]

theorem outer_sqrt_identity {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo L π) :
    sqrt (Analytic.Q (cos L) (outerCoordinate L u)) = sin L / sin (u - L) := by
  rw [outer_quadratic_identity (sin_outer_difference_pos hL0 hu).ne',
    sqrt_sq (div_pos (sin_length_pos hL0 hLpi)
      (sin_outer_difference_pos hL0 hu)).le]

theorem inner_sine_identities {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) :
    sin (L - u) = sin L / sqrt (Analytic.Q (-cos L) (innerCoordinate L u)) ∧
    sin u = innerCoordinate L u * sin L /
      sqrt (Analytic.Q (-cos L) (innerCoordinate L u)) := by
  rw [inner_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hD := (sin_inner_difference_pos hLpi hu).ne'
  constructor
  · field_simp
  · simp only [innerCoordinate]
    field_simp

theorem outer_sine_identities {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo L π) :
    sin (u - L) = sin L / sqrt (Analytic.Q (cos L) (outerCoordinate L u)) ∧
    sin u = outerCoordinate L u * sin L /
      sqrt (Analytic.Q (cos L) (outerCoordinate L u)) := by
  rw [outer_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hD := (sin_outer_difference_pos hL0 hu).ne'
  constructor
  · field_simp
  · simp only [outerCoordinate]
    field_simp

theorem hasDerivAt_innerCoordinate {L u : ℝ} (hden : sin (L - u) ≠ 0) :
    HasDerivAt (innerCoordinate L) (sin L / sin (L - u) ^ 2) u := by
  have h := (hasDerivAt_sin u).div
    (((hasDerivAt_id u).const_sub L).sin) hden
  convert h using 1
  simp only [id_eq]
  congr 1
  rw [sin_sub, cos_sub]
  linear_combination -sin L * sin_sq_add_cos_sq u

theorem hasDerivAt_outerCoordinate {L u : ℝ} (hden : sin (u - L) ≠ 0) :
    HasDerivAt (outerCoordinate L) (-sin L / sin (u - L) ^ 2) u := by
  have h := (hasDerivAt_sin u).div
    (((hasDerivAt_id u).sub_const L).sin) hden
  convert h using 1
  simp only [id_eq]
  congr 1
  rw [sin_sub, cos_sub]
  linear_combination sin L * sin_sq_add_cos_sq u

theorem innerCoordinate_strictMonoOn {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    StrictMonoOn (innerCoordinate L) (Ioo 0 L) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 L)
  · intro u hu
    exact (hasDerivAt_innerCoordinate (sin_inner_difference_pos hLpi hu).ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_innerCoordinate (sin_inner_difference_pos hLpi hu).ne').deriv]
    exact div_pos (sin_length_pos hL0 hLpi)
      (sq_pos_of_pos (sin_inner_difference_pos hLpi hu))

theorem outerCoordinate_strictAntiOn {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    StrictAntiOn (outerCoordinate L) (Ioo L π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo L π)
  · intro u hu
    exact (hasDerivAt_outerCoordinate (sin_outer_difference_pos hL0 hu).ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_outerCoordinate (sin_outer_difference_pos hL0 hu).ne').deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sin_length_pos hL0 hLpi))
      (sq_pos_of_pos (sin_outer_difference_pos hL0 hu))

theorem innerCoordinate_image {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    innerCoordinate L '' Ioo 0 L = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact innerCoordinate_pos hLpi hu
  · intro hx
    let f : ℝ → ℝ := fun u => sin u - x * sin (L - u)
    have hcont : ContinuousOn f (Icc 0 L) :=
      (continuous_sin.sub
        (continuous_const.mul (continuous_sin.comp (continuous_const.sub continuous_id)))).continuousOn
    have hzero : f 0 < 0 := by
      dsimp [f]
      simpa using neg_neg_of_pos (mul_pos hx (sin_length_pos hL0 hLpi))
    have hlast : 0 < f L := by
      simpa [f] using sin_length_pos hL0 hLpi
    obtain ⟨u, hu, heq⟩ := intermediate_value_Ioo hL0.le hcont ⟨hzero, hlast⟩
    refine ⟨u, hu, ?_⟩
    apply (div_eq_iff (sin_inner_difference_pos hLpi hu).ne').2
    dsimp [f] at heq
    linarith

theorem outerCoordinate_image {L : ℝ} (hL0 : 0 < L) (hLpi : L < π) :
    outerCoordinate L '' Ioo L π = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact outerCoordinate_pos hL0 hu
  · intro hx
    let f : ℝ → ℝ := fun u => sin u - x * sin (u - L)
    have hcont : ContinuousOn f (Icc L π) :=
      (continuous_sin.sub
        (continuous_const.mul (continuous_sin.comp (continuous_id.sub continuous_const)))).continuousOn
    have hzero : f π < 0 := by
      dsimp [f]
      simpa [sin_pi_sub] using neg_neg_of_pos (mul_pos hx (sin_length_pos hL0 hLpi))
    have hlast : 0 < f L := by
      simpa [f] using sin_length_pos hL0 hLpi
    obtain ⟨u, hu, heq⟩ := intermediate_value_Ioo' hLpi.le hcont ⟨hzero, hlast⟩
    refine ⟨u, hu, ?_⟩
    apply (div_eq_iff (sin_outer_difference_pos hL0 hu).ne').2
    dsimp [f] at heq
    linarith

theorem innerCoordinate_image_initial {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) :
    innerCoordinate L '' Ioo 0 s = Ioo 0 (innerCoordinate L s) := by
  apply Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    exact ⟨innerCoordinate_pos hLpi ⟨hu.1, hu.2.trans hs.2⟩,
      innerCoordinate_strictMonoOn hL0 hLpi ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2⟩
  · have hcont : ContinuousOn (innerCoordinate L) (Icc 0 s) := by
      intro u hu
      apply (hasDerivAt_innerCoordinate ?_).continuousAt.continuousWithinAt
      exact (sin_pos_of_pos_of_lt_pi (by linarith [hs.2, hu.2])
        (by linarith [hu.1])).ne'
    simpa [innerCoordinate] using intermediate_value_Ioo hs.1.le hcont

theorem inner_sine_kernel {L s u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) (hu : u ∈ Ioo 0 L) :
    sin (s - u) = sin (L - s) * (innerCoordinate L s - innerCoordinate L u) /
      sqrt (Analytic.Q (-cos L) (innerCoordinate L u)) := by
  rw [inner_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hS := (sin_inner_difference_pos hLpi hs).ne'
  have hU := (sin_inner_difference_pos hLpi hu).ne'
  have htrig : sin (s - u) * sin L =
      sin s * sin (L - u) - sin u * sin (L - s) := by
    simp only [sin_sub]
    ring
  unfold innerCoordinate
  field_simp
  linear_combination sin (L - s) * sin (L - u) * htrig

theorem outer_sine_kernel {L s u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) (hu : u ∈ Ioo L π) :
    sin (u - s) = sin (L - s) * (innerCoordinate L s + outerCoordinate L u) /
      sqrt (Analytic.Q (cos L) (outerCoordinate L u)) := by
  rw [outer_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hS := (sin_inner_difference_pos hLpi hs).ne'
  have hU := (sin_outer_difference_pos hL0 hu).ne'
  have htrig : sin (u - s) * sin L =
      sin s * sin (u - L) + sin u * sin (L - s) := by
    simp only [sin_sub]
    ring
  unfold innerCoordinate outerCoordinate
  field_simp
  linear_combination sin (L - s) * sin (u - L) * htrig

theorem inner_cosine_identity {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) :
    cos u = (1 + innerCoordinate L u * cos L) /
      sqrt (Analytic.Q (-cos L) (innerCoordinate L u)) := by
  rw [inner_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hU := (sin_inner_difference_pos hLpi hu).ne'
  unfold innerCoordinate
  field_simp
  rw [sin_sub]
  ring

theorem outer_cosine_identity {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo L π) :
    cos u = (outerCoordinate L u * cos L - 1) /
      sqrt (Analytic.Q (cos L) (outerCoordinate L u)) := by
  rw [outer_sqrt_identity hL0 hLpi hu]
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hU := (sin_outer_difference_pos hL0 hu).ne'
  unfold outerCoordinate
  field_simp
  rw [sin_sub]
  ring

theorem inner_reciprocal_jacobian {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo 0 L) :
    (deriv (innerCoordinate L) u)⁻¹ =
      sin L / Analytic.Q (-cos L) (innerCoordinate L u) := by
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hU := (sin_inner_difference_pos hLpi hu).ne'
  rw [(hasDerivAt_innerCoordinate hU).deriv, inner_quadratic_identity hU]
  field_simp [hL, hU]
  ring

theorem outer_reciprocal_jacobian {L u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hu : u ∈ Ioo L π) :
    (deriv (outerCoordinate L) u)⁻¹ =
      -sin L / Analytic.Q (cos L) (outerCoordinate L u) := by
  have hL := (sin_length_pos hL0 hLpi).ne'
  have hU := (sin_outer_difference_pos hL0 hu).ne'
  rw [(hasDerivAt_outerCoordinate hU).deriv, outer_quadratic_identity hU]
  field_simp [hL, hU]
  ring

theorem integral_innerCoordinate_Ioi {L : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (g : ℝ → ℝ) :
    (∫ x in Ioi 0, g x) =
      ∫ u in Ioo 0 L, (sin L / sin (L - u) ^ 2) * g (innerCoordinate L u) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hasDerivAt_innerCoordinate
      (sin_inner_difference_pos hLpi hu).ne').hasDerivWithinAt)
    (innerCoordinate_strictMonoOn hL0 hLpi).injOn g
  rw [innerCoordinate_image hL0 hLpi] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [abs_of_pos (div_pos (sin_length_pos hL0 hLpi)
    (sq_pos_of_pos (sin_inner_difference_pos hLpi hu))), smul_eq_mul]

theorem integral_outerCoordinate_Ioi {L : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (g : ℝ → ℝ) :
    (∫ x in Ioi 0, g x) =
      ∫ u in Ioo L π, (sin L / sin (u - L) ^ 2) * g (outerCoordinate L u) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hasDerivAt_outerCoordinate
      (sin_outer_difference_pos hL0 hu).ne').hasDerivWithinAt)
    (outerCoordinate_strictAntiOn hL0 hLpi).injOn g
  rw [outerCoordinate_image hL0 hLpi] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (sin_length_pos hL0 hLpi))
    (sq_pos_of_pos (sin_outer_difference_pos hL0 hu))), smul_eq_mul]
  ring

theorem integral_innerCoordinate_initial {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..innerCoordinate L s, g x) =
      ∫ u in (0 : ℝ)..s, (sin L / sin (L - u) ^ 2) * g (innerCoordinate L u) := by
  rw [intervalIntegral.integral_of_le (innerCoordinate_pos hLpi hs).le,
    intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u (hu : u ∈ Ioo 0 s) => (hasDerivAt_innerCoordinate
      (sin_inner_difference_pos hLpi ⟨hu.1, hu.2.trans hs.2⟩).ne').hasDerivWithinAt)
    ((innerCoordinate_strictMonoOn hL0 hLpi).mono (Ioo_subset_Ioo_right hs.2.le)).injOn g
  rw [innerCoordinate_image_initial hL0 hLpi hs] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [abs_of_pos (div_pos (sin_length_pos hL0 hLpi)
    (sq_pos_of_pos (sin_inner_difference_pos hLpi ⟨hu.1, hu.2.trans hs.2⟩))), smul_eq_mul]

end

end BLN.Trigonometric
