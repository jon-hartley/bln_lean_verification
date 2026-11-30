import BLN.ProjectiveSubstitution
import BLN.PhaseMean
import BLN.PowerWeight
import BLN.EndpointConnection

/-!
# The trigonometric integrals are the analytic masses

Both substitutions are proved for the actual sine-product integrals.
The signed phase equation determines the moment ratio, rather than
assuming that identification as an external geometric contract.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set MeasureTheory

def projectiveFactor (k : ℕ) (L s : ℝ) : ℝ :=
  sin L ^ (2 * k - 1) * sin (L - s)

theorem projectiveFactor_pos {k : ℕ} {L s : ℝ}
    (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    0 < projectiveFactor k L s :=
  mul_pos (pow_pos (sin_length_pos hL0 hLpi) _) (sin_inner_difference_pos hLpi hs)

private theorem square_ratio_rpow {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (k : ℕ) :
    ((t / d) ^ 2) ^ (-((k : ℝ) + 1 / 2)) = (d / t) ^ (2 * k + 1) := by
  rw [← rpow_natCast (t / d) 2, ← rpow_mul (div_pos ht hd).le]
  norm_num only [Nat.cast_ofNat]
  have hexp : (2 : ℝ) * -((k : ℝ) + 1 / 2) = -((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, rpow_neg (div_pos ht hd).le, rpow_natCast]
  simp [div_pow]

private theorem transformed_weight_algebra (a b : ℕ) (y d t z v : ℝ)
    (hd : d ≠ 0) (ht : t ≠ 0) :
    y ^ a * d ^ b * (z * v / (t / d)) =
      (t ^ (a + b + 1) * z) * (t / d ^ 2) *
        (v * (y / d) ^ a * (d / t) ^ (a + b + 3)) := by
  simp only [div_pow, pow_add, pow_succ]
  field_simp
  ring

theorem inner_weight_identity {k a b : ℕ} (hab : a + b + 2 = 2 * k)
    {L s u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) (hu : u ∈ Ioo 0 L) :
    sin u ^ a * sin (L - u) ^ b * sin (s - u) =
      projectiveFactor k L s * (sin L / sin (L - u) ^ 2) *
        ((innerCoordinate L s - innerCoordinate L u) *
          Analytic.powerWeight a ((k : ℝ) + 1 / 2) (-cos L) (innerCoordinate L u)) := by
  rw [inner_sine_kernel hL0 hLpi hs hu, inner_sqrt_identity hL0 hLpi hu]
  unfold Analytic.powerWeight
  rw [inner_quadratic_identity (sin_inner_difference_pos hLpi hu).ne',
    square_ratio_rpow (sin_length_pos hL0 hLpi) (sin_inner_difference_pos hLpi hu)]
  have hexp : 2 * k + 1 = a + b + 3 := by omega
  have hfac : 2 * k - 1 = a + b + 1 := by omega
  rw [hexp]
  unfold projectiveFactor
  rw [hfac]
  simpa only [innerCoordinate, mul_assoc] using transformed_weight_algebra a b (sin u) (sin (L - u)) (sin L)
    (sin (L - s)) (innerCoordinate L s - innerCoordinate L u)
    (sin_inner_difference_pos hLpi hu).ne' (sin_length_pos hL0 hLpi).ne'

theorem outer_weight_identity {k a b : ℕ} (hab : a + b + 2 = 2 * k)
    {L s u : ℝ} (hL0 : 0 < L) (hLpi : L < π)
    (hs : s ∈ Ioo 0 L) (hu : u ∈ Ioo L π) :
    sin u ^ a * sin (u - L) ^ b * sin (u - s) =
      projectiveFactor k L s * (sin L / sin (u - L) ^ 2) *
        ((innerCoordinate L s + outerCoordinate L u) *
          Analytic.powerWeight a ((k : ℝ) + 1 / 2) (cos L) (outerCoordinate L u)) := by
  rw [outer_sine_kernel hL0 hLpi hs hu, outer_sqrt_identity hL0 hLpi hu]
  unfold Analytic.powerWeight
  rw [outer_quadratic_identity (sin_outer_difference_pos hL0 hu).ne',
    square_ratio_rpow (sin_length_pos hL0 hLpi) (sin_outer_difference_pos hL0 hu)]
  have hexp : 2 * k + 1 = a + b + 3 := by omega
  have hfac : 2 * k - 1 = a + b + 1 := by omega
  rw [hexp]
  unfold projectiveFactor
  rw [hfac]
  simpa only [outerCoordinate, mul_assoc] using transformed_weight_algebra a b (sin u) (sin (u - L)) (sin L)
    (sin (L - s)) (innerCoordinate L s + outerCoordinate L u)
    (sin_outer_difference_pos hL0 hu).ne' (sin_length_pos hL0 hLpi).ne'

theorem trigInner_eq_projective_integral {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    trigInner p q L s = projectiveFactor (p + q) L s *
      ∫ x in (0 : ℝ)..innerCoordinate L s,
        (innerCoordinate L s - x) *
          Analytic.powerWeight (2 * p - 1) (((p + q : ℕ) : ℝ) + 1 / 2) (-cos L) x := by
  rw [integral_innerCoordinate_initial hL0 hLpi hs]
  unfold trigInner trigWeight
  simp only [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  simpa only [mul_assoc] using inner_weight_identity
    (k := p + q) (a := 2 * p - 1) (b := 2 * q - 1) (by omega)
    hL0 hLpi hs ⟨hu.1, hu.2.trans hs.2⟩

theorem phaseIntegral_eq_projective_integral {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    phaseIntegral p q L s = projectiveFactor (p + q) L s *
      ∫ x in Ioi (0 : ℝ),
        (innerCoordinate L s - x) *
          Analytic.powerWeight (2 * p - 1) (((p + q : ℕ) : ℝ) + 1 / 2) (-cos L) x := by
  rw [integral_innerCoordinate_Ioi hL0 hLpi]
  unfold phaseIntegral trigWeight
  simp only [intervalIntegral.integral_of_le hL0.le, integral_Ioc_eq_integral_Ioo]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  simpa only [mul_assoc] using inner_weight_identity
    (k := p + q) (a := 2 * p - 1) (b := 2 * q - 1) (by omega) hL0 hLpi hs hu

theorem trigOuter_eq_projective_integral {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    trigOuter p q L s = projectiveFactor (p + q) L s *
      ∫ x in Ioi (0 : ℝ),
        (innerCoordinate L s + x) *
          Analytic.powerWeight (2 * p - 1) (((p + q : ℕ) : ℝ) + 1 / 2) (cos L) x := by
  rw [integral_outerCoordinate_Ioi hL0 hLpi]
  unfold trigOuter
  simp only [intervalIntegral.integral_of_le hLpi.le, integral_Ioc_eq_integral_Ioo]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  simpa only [mul_assoc] using outer_weight_identity
    (k := p + q) (a := 2 * p - 1) (b := 2 * q - 1) (by omega) hL0 hLpi hs hu

theorem phaseIntegral_eq_moments {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    phaseIntegral p q L s = projectiveFactor (p + q) L s *
      (innerCoordinate L s * Analytic.moment (p + q) (2 * p - 1) (-cos L) -
        Analytic.moment (p + q) (2 * p) (-cos L)) := by
  rw [phaseIntegral_eq_projective_integral hp hq hL0 hLpi hs]
  congr 1
  have hr := projective_parameter_mem hL0 hLpi
  have h0 := Analytic.moment_integrable (k := p + q) (j := 2 * p - 1) (by omega) hr.1 hr.2
  have h1 := Analytic.moment_integrable (k := p + q) (j := 2 * p) (by omega) hr.1 hr.2
  calc
    (∫ x in Ioi (0 : ℝ), (innerCoordinate L s - x) *
        Analytic.powerWeight (2 * p - 1) (((p + q : ℕ) : ℝ) + 1 / 2) (-cos L) x) =
      ∫ x in Ioi (0 : ℝ),
        innerCoordinate L s * Analytic.powerWeight (2 * p - 1) (((p + q : ℕ) : ℝ) + 1 / 2) (-cos L) x -
          Analytic.powerWeight (2 * p) (((p + q : ℕ) : ℝ) + 1 / 2) (-cos L) x := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            dsimp only [Analytic.powerWeight]
            have he : 2 * p = (2 * p - 1) + 1 := by omega
            have hepow : x ^ (2 * p) = x ^ (2 * p - 1) * x := by
              conv_lhs => rw [he, pow_succ]
            rw [hepow]
            ring
    _ = _ := by
      rw [integral_sub (h0.integrableOn.const_mul _) h1.integrableOn, integral_const_mul]
      rfl

theorem phaseCoordinate_eq_mean {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    innerCoordinate L s = Analytic.mean (p + q) (q - p) (-cos L) := by
  have hq : 1 ≤ q := hp.trans hpq
  rw [phaseIntegral_eq_moments hp hq hL0 hLpi hs] at hphase
  have hrel := (mul_eq_zero.mp hphase).resolve_left (projectiveFactor_pos hL0 hLpi hs).ne'
  have hr := projective_parameter_mem hL0 hLpi
  have hden := Analytic.moment_pos (k := p + q) (j := 2 * p - 1) (by omega) hr.1 hr.2
  unfold Analytic.mean
  have ha : p + q - 1 - (q - p) = 2 * p - 1 := by omega
  have hb : p + q - (q - p) = 2 * p := by omega
  rw [ha, hb]
  apply (eq_div_iff hden.ne').2
  linarith

theorem trigInner_eq_innerMass {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigInner p q L s = projectiveFactor (p + q) L s *
      Analytic.innerMass (p + q) (q - p) (-cos L) := by
  rw [trigInner_eq_projective_integral hp (hp.trans hpq) hL0 hLpi hs,
    phaseCoordinate_eq_mean hp hpq hL0 hLpi hs hphase]
  unfold Analytic.innerMass
  congr 2
  have ha : p + q - 1 - (q - p) = 2 * p - 1 := by omega
  rw [ha]

theorem trigOuter_eq_outerMass {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigOuter p q L s = projectiveFactor (p + q) L s *
      Analytic.outerMass (p + q) (q - p) (-cos L) := by
  rw [trigOuter_eq_projective_integral hp (hp.trans hpq) hL0 hLpi hs,
    phaseCoordinate_eq_mean hp hpq hL0 hLpi hs hphase]
  unfold Analytic.outerMass
  congr 2
  have ha : p + q - 1 - (q - p) = 2 * p - 1 := by omega
  rw [ha, neg_neg]

theorem trigOuter_pos_of_phase {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) : 0 < trigOuter p q L s := by
  rw [trigOuter_eq_outerMass hp hpq hL0 hLpi hs hphase]
  have hr := projective_parameter_mem hL0 hLpi
  exact mul_pos (projectiveFactor_pos hL0 hLpi hs)
    (Analytic.outerMass_pos (by omega) hr.1 hr.2)

theorem trigRatio_eq_obstruction {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigInner p q L s / trigOuter p q L s =
      Analytic.obstruction (p + q) (q - p) (-cos L) := by
  rw [trigInner_eq_innerMass hp hpq hL0 hLpi hs hphase,
    trigOuter_eq_outerMass hp hpq hL0 hLpi hs hphase]
  exact mul_div_mul_left _ _ (projectiveFactor_pos hL0 hLpi hs).ne'

theorem trigDifference_eq_obstruction {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigOuter p q L s - trigInner p q L s =
      projectiveFactor (p + q) L s * Analytic.outerMass (p + q) (q - p) (-cos L) *
        (1 - Analytic.obstruction (p + q) (q - p) (-cos L)) := by
  rw [trigInner_eq_innerMass hp hpq hL0 hLpi hs hphase,
    trigOuter_eq_outerMass hp hpq hL0 hLpi hs hphase]
  have hr := projective_parameter_mem hL0 hLpi
  have hN := (Analytic.outerMass_pos (k := p + q) (h := q - p) (by omega) hr.1 hr.2).ne'
  unfold Analytic.obstruction
  field_simp
  ring

theorem trigInner_le_trigOuter_iff {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigInner p q L s ≤ trigOuter p q L s ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) ≤ 1 := by
  rw [← trigRatio_eq_obstruction hp hpq hL0 hLpi hs hphase]
  exact (div_le_one (trigOuter_pos_of_phase hp hpq hL0 hLpi hs hphase)).symm

theorem trigInner_lt_trigOuter_iff {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigInner p q L s < trigOuter p q L s ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) < 1 := by
  rw [← trigRatio_eq_obstruction hp hpq hL0 hLpi hs hphase]
  exact (div_lt_one (trigOuter_pos_of_phase hp hpq hL0 hLpi hs hphase)).symm

theorem trigInner_eq_trigOuter_iff {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    trigInner p q L s = trigOuter p q L s ↔
      Analytic.obstruction (p + q) (q - p) (-cos L) = 1 := by
  rw [← trigRatio_eq_obstruction hp hpq hL0 hLpi hs hphase]
  exact (div_eq_one_iff_eq (trigOuter_pos_of_phase hp hpq hL0 hLpi hs hphase).ne').symm

end

end BLN.Trigonometric
