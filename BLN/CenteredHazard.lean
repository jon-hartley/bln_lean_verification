import BLN.ObstructionDerivative

/-!
# A centered hazard bound from an explicit polynomial barrier

The derivative dominates `(2k-1)` times the actual centered obstruction.
The proof uses a scalar primitive inequality, with no endpoint limit or
probabilistic hazard theorem assumed.
-/

namespace BLN.Analytic

noncomputable section

open Set

private theorem hazard_quadratic_pos {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    0 < (2 * (k : ℝ) + 1) * s ^ 2 - (8 * (k : ℝ) - 1) * s +
      8 * (k : ℝ) - 4 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hid : 4 * (2 * (k : ℝ) + 1) *
      ((2 * (k : ℝ) + 1) * s ^ 2 - (8 * (k : ℝ) - 1) * s + 8 * (k : ℝ) - 4) =
      (2 * (2 * (k : ℝ) + 1) * s - (8 * (k : ℝ) - 1)) ^ 2 + 16 * (k : ℝ) - 17 := by
    ring
  have hp : 0 < 4 * (2 * (k : ℝ) + 1) *
      ((2 * (k : ℝ) + 1) * s ^ 2 - (8 * (k : ℝ) - 1) * s + 8 * (k : ℝ) - 4) := by
    rw [hid]
    nlinarith [sq_nonneg (2 * (2 * (k : ℝ) + 1) * s - (8 * (k : ℝ) - 1))]
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * (2 * (k : ℝ) + 1))).mp hp

private def centeredHazardGap (k : ℕ) (z : ℝ) : ℝ :=
  z ^ 3 * (z ^ 2 - 1) ^ (k - 1) / 4 -
    (2 * (k : ℝ) - 1) * insidePrimitive k z

private theorem centeredHazardGap_hasDerivAt {k : ℕ} (hk : 2 ≤ k) (z : ℝ) :
    HasDerivAt (centeredHazardGap k)
      ((z ^ 2 - 1) ^ (k - 2) / 4 *
        ((2 * (k : ℝ) + 1) * (z ^ 2) ^ 2 -
          (8 * (k : ℝ) - 1) * z ^ 2 + 8 * (k : ℝ) - 4)) z := by
  have hp := ((hasDerivAt_pow 3 z).mul
    (((hasDerivAt_pow 2 z).sub_const 1).pow (k - 1))).div_const 4
  have hi := (insidePrimitive_hasDerivAt k z).const_mul (2 * (k : ℝ) - 1)
  convert hp.sub hi using 1
  simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,
    Nat.cast_ofNat, show k - 1 - 1 = k - 2 by omega, pow_one]
  have hpow : (z ^ 2 - 1) ^ (k - 1) =
      (z ^ 2 - 1) ^ (k - 2) * (z ^ 2 - 1) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  rw [hpow]
  ring

/-- An elementary upper bound for the actual centered primitive. -/
theorem centered_primitive_hazard_bound {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : 1 ≤ z) :
    (2 * (k : ℝ) - 1) * insidePrimitive k z ≤
      z ^ 3 * (z ^ 2 - 1) ^ (k - 1) / 4 := by
  have hmono : MonotoneOn (centeredHazardGap k) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (centeredHazardGap_hasDerivAt hk x).continuousAt.continuousWithinAt
    · intro x hx
      exact (centeredHazardGap_hasDerivAt hk x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : x ∈ Ici (1 : ℝ) := interior_subset hx
      change 1 ≤ x at hx1
      rw [(centeredHazardGap_hasDerivAt hk x).deriv]
      exact mul_nonneg (div_nonneg (pow_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1) _) (by norm_num))
        (hazard_quadratic_pos hk (x ^ 2)).le
  have hz1 : centeredHazardGap k 1 = 0 := by
    simp [centeredHazardGap, insidePrimitive, zero_pow (by omega : k - 1 ≠ 0)]
  have h := hmono (show (1 : ℝ) ∈ Ici 1 by simp) (show z ∈ Ici 1 from hz) hz
  rw [hz1] at h
  exact sub_nonneg.mp h

theorem centeredDerivative_eq_projective (k : ℕ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    centeredDerivative k r =
      (projectiveMap r 1 1) ^ 3 * ((projectiveMap r 1 1) ^ 2 - 1) ^ (k - 1) /
        (4 * centeredBeta k) := by
  have hv : 0 < 1 - r := by linarith
  have hq : Q r 1 = 2 * (1 - r) := by unfold Q; ring
  have hs : Real.sqrt (2 * (1 - r)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hb : centeredBeta k ≠ 0 := ne_of_gt (centeredBeta_pos k)
  have hsq : (Real.sqrt (2 * (1 - r))) ^ 2 = 2 * (1 - r) :=
    Real.sq_sqrt (by positivity)
  have hw : (projectiveMap r 1 1) ^ 2 - 1 = (1 + r) / (1 - r) := by
    rw [projectiveMap_inside_square hrlo hrhi, hq]
    field_simp
    ring
  have hs3 : (Real.sqrt (2 * (1 - r))) ^ 3 =
      2 * (1 - r) * Real.sqrt (2 * (1 - r)) := by
    rw [pow_succ, hsq]
  rw [hw]
  unfold centeredDerivative projectiveMap
  rw [hq]
  norm_num only [one_add_one_eq_two]
  simp only [div_pow]
  rw [hs3]
  field_simp
  ring

/-- The derivative of the actual centered obstruction dominates its value
throughout the admissible parameter interval. -/
theorem centered_obstruction_le_derivative_all {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (2 * (k : ℝ) - 1) * obstruction k 0 r ≤ obstructionDerivative k 0 r := by
  have hv : 0 < 1 - r := by linarith
  have hz0 : 0 ≤ projectiveMap r 1 1 := by
    unfold projectiveMap
    positivity
  have hzs : (projectiveMap r 1 1) ^ 2 = 2 / (1 - r) := by
    rw [centered_upper_eq_sqrt hrlo hrhi, Real.sq_sqrt (by positivity)]
  have hzs1 : 1 ≤ (projectiveMap r 1 1) ^ 2 := by
    rw [hzs]
    exact (le_div_iff₀ hv).mpr (by linarith)
  have hz1 : 1 ≤ projectiveMap r 1 1 := by nlinarith
  have hprim := centered_primitive_hazard_bound hk hz1
  have hder : obstructionDerivative k 0 r = centeredDerivative k r :=
    (obstruction_hasDerivAt hk (by omega : 0 ≤ k - 2) hrlo hrhi).unique
      (centered_obstruction_hasDerivAt (by omega : 0 < k) hrlo hrhi)
  rw [hder, centeredDerivative_eq_projective k hrlo hrhi,
    centered_obstruction_eq (by omega : 0 < k) hrlo hrhi]
  have hb : 0 < centeredBeta k := centeredBeta_pos k
  simpa only [div_div, mul_div_assoc] using div_le_div_of_nonneg_right hprim hb.le

theorem centered_obstruction_le_derivative {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hr0 : r ≤ 0) :
    (2 * (k : ℝ) - 1) * obstruction k 0 r ≤ obstructionDerivative k 0 r :=
  centered_obstruction_le_derivative_all hk hrlo (by linarith)

end

end BLN.Analytic
