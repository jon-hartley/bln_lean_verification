import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The weighted covariance identity behind coefficient-ratio monotonicity

The finite weighted inequality below is the algebraic ingredient in the
Biernacki--Krzyz coefficient-ratio argument. This file makes no claim to
identify the manuscript's moment integrals with their finite polynomials.
-/

namespace BLN.CoefficientRatio

open scoped BigOperators

theorem double_sum_covariance {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) =
      2 * ((∑ i ∈ s, w i * f i * g i) * (∑ i ∈ s, w i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((w i * f i * g i) * w j - (w i * f i) * (w j * g j) -
          (w i * g i) * (w j * f j) + w i * (w j * f j * g j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Weighted reverse Chebyshev inequality from pairwise opposite ordering.
Weights may vanish. No measure-theoretic assumptions are hidden here. -/
theorem weighted_covariance_nonpos {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hfg : ∀ i ∈ s, ∀ j ∈ s, (f i - f j) * (g i - g j) ≤ 0) :
    (∑ i ∈ s, w i * f i * g i) * (∑ i ∈ s, w i) ≤
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  have hsum : (∑ i ∈ s, ∑ j ∈ s,
      w i * w j * (f i - f j) * (g i - g j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    have h := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw i hi) (hw j hj)) (hfg i hi j hj)
    simpa only [mul_assoc] using h
  rw [double_sum_covariance] at hsum
  linarith

/-- Strict reverse Chebyshev inequality when one positively weighted pair
has strictly opposite order. -/
theorem weighted_covariance_neg {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hfg : ∀ i ∈ s, ∀ j ∈ s, (f i - f j) * (g i - g j) ≤ 0)
    (hstrict : ∃ i ∈ s, ∃ j ∈ s, (f i - f j) * (g i - g j) < 0) :
    (∑ i ∈ s, w i * f i * g i) * (∑ i ∈ s, w i) <
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      w i * w j * (f i - f j) * (g i - g j) ≤ 0 := by
    intro i hi j hj
    simpa only [mul_assoc] using mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw i hi).le (hw j hj).le) (hfg i hi j hj)
  obtain ⟨i, hi, j, hj, hlt⟩ := hstrict
  have hterm_lt : w i * w j * (f i - f j) * (g i - g j) < 0 := by
    simpa only [mul_assoc] using mul_neg_of_pos_of_neg
      (mul_pos (hw i hi) (hw j hj)) hlt
  have hrow : (∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) < 0 := by
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_lt_sum (hterm i hi) ⟨j, hj, hterm_lt⟩)
  have hsum : (∑ i ∈ s, ∑ j ∈ s,
      w i * w j * (f i - f j) * (g i - g j)) < 0 := by
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_lt_sum (fun i hi => Finset.sum_nonpos (hterm i hi)) ⟨i, hi, hrow⟩)
  rw [double_sum_covariance] at hsum
  linarith

noncomputable section

open Set

def powerTerm (a e x : ℝ) : ℝ := a * x ^ e

def powerSum {ι : Type*} (s : Finset ι) (a e : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, powerTerm (a i) (e i) x

def powerNumerator {ι : Type*} (s : Finset ι) (a e c : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, powerTerm (a i) (e i) x * c i

def powerRatio {ι : Type*} (s : Finset ι) (a e c : ι → ℝ) (x : ℝ) : ℝ :=
  powerNumerator s a e c x / powerSum s a e x

theorem powerTerm_hasDerivAt (a e : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerTerm a e) (e * powerTerm a e x / x) x := by
  have h := (Real.hasDerivAt_rpow_const
    (x := x) (p := e) (Or.inl (ne_of_gt hx))).const_mul a
  convert h using 1
  rw [Real.rpow_sub_one (ne_of_gt hx)]
  dsimp [powerTerm]
  ring

theorem powerSum_pos {ι : Type*} (s : Finset ι) (a e : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) {x : ℝ} (hx : 0 < x) :
    0 < powerSum s a e x := by
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (ha i hi) (Real.rpow_pos_of_pos hx (e i))
  · exact hs

theorem powerRatio_hasDerivAt {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    {x : ℝ} (hx : 0 < x) (hden : powerSum s a e x ≠ 0) :
    HasDerivAt (powerRatio s a e c)
      (((∑ i ∈ s, powerTerm (a i) (e i) x * e i * c i) * powerSum s a e x -
        powerNumerator s a e c x * (∑ i ∈ s, powerTerm (a i) (e i) x * e i)) /
        (x * (powerSum s a e x) ^ 2)) x := by
  have hd : HasDerivAt (powerSum s a e)
      ((∑ i ∈ s, powerTerm (a i) (e i) x * e i) / x) x := by
    have h := HasDerivAt.sum (u := s) (fun i _ => powerTerm_hasDerivAt (a i) (e i) hx)
    convert h using 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hn : HasDerivAt (powerNumerator s a e c)
      ((∑ i ∈ s, powerTerm (a i) (e i) x * e i * c i) / x) x := by
    have h := HasDerivAt.sum (u := s)
      (fun i _ => (powerTerm_hasDerivAt (a i) (e i) hx).mul_const (c i))
    convert h using 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  convert hn.div hd hden using 1
  field_simp

/-- The coefficient-ratio principle for finite positive sums of real powers.
Natural exponents give the polynomial version used in the manuscript. -/
theorem powerRatio_antitone {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0) :
    AntitoneOn (powerRatio s a e c) (Ioi 0) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < powerSum s a e x := by
    intro x hx
    exact powerSum_pos s a e hs ha hx
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (powerRatio s a e c)
        (((∑ i ∈ s, powerTerm (a i) (e i) x * e i * c i) * powerSum s a e x -
          powerNumerator s a e c x * (∑ i ∈ s, powerTerm (a i) (e i) x * e i)) /
          (x * (powerSum s a e x) ^ 2)) x := by
    intro x hx
    exact powerRatio_hasDerivAt s a e c hx (ne_of_gt (hpos x hx))
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hd x hx').deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hw : ∀ i ∈ s, 0 ≤ powerTerm (a i) (e i) x := by
        intro i hi
        exact (mul_pos (ha i hi) (Real.rpow_pos_of_pos hx' (e i))).le
      have h := weighted_covariance_nonpos s
        (fun i => powerTerm (a i) (e i) x) e c hw hec
      apply sub_nonpos.mpr
      simpa only [powerSum, powerNumerator, mul_comm] using h
    · exact mul_nonneg hx'.le (sq_nonneg _)

/-- The strict coefficient-ratio principle, with one strict coefficient pair. -/
theorem powerRatio_strictAnti {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0)
    (hstrict : ∃ i ∈ s, ∃ j ∈ s, (e i - e j) * (c i - c j) < 0) :
    StrictAntiOn (powerRatio s a e c) (Ioi 0) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < powerSum s a e x := by
    intro x hx
    exact powerSum_pos s a e hs ha hx
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (powerRatio s a e c)
        (((∑ i ∈ s, powerTerm (a i) (e i) x * e i * c i) * powerSum s a e x -
          powerNumerator s a e c x * (∑ i ∈ s, powerTerm (a i) (e i) x * e i)) /
          (x * (powerSum s a e x) ^ 2)) x := by
    intro x hx
    exact powerRatio_hasDerivAt s a e c hx (ne_of_gt (hpos x hx))
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hd x hx').deriv]
    apply div_neg_of_neg_of_pos
    · have hw : ∀ i ∈ s, 0 < powerTerm (a i) (e i) x := by
        intro i hi
        exact mul_pos (ha i hi) (Real.rpow_pos_of_pos hx' (e i))
      have h := weighted_covariance_neg s
        (fun i => powerTerm (a i) (e i) x) e c hw hec hstrict
      apply sub_neg.mpr
      simpa only [powerSum, powerNumerator, mul_comm] using h
    · exact mul_pos hx' (sq_pos_of_pos (hpos x hx'))

/-- Strict ordering of the first coefficient ratios appearing in the mean. -/
theorem mean_coefficient_ratio_lt {h i j : ℝ}
    (hh : 0 < h) (hi : 0 ≤ i) (hij : i < j) :
    (h - j) / (h + j) < (h - i) / (h + i) := by
  have hdi : 0 < h + i := by linarith
  have hdj : 0 < h + j := by linarith
  apply (div_lt_div_iff₀ hdj hdi).2
  nlinarith [mul_pos hh (sub_pos.mpr hij)]

/-- Strict ordering of the coefficient ratios in the normalized mean deficit. -/
theorem deficit_coefficient_ratio_lt {k h i j : ℝ}
    (hh : h < k - 1) (hij : i < j) (hj : j ≤ h) :
    (h - j) / (k - j - 1) < (h - i) / (k - i - 1) := by
  have hdi : 0 < k - i - 1 := by linarith
  have hdj : 0 < k - j - 1 := by linarith
  apply (div_lt_div_iff₀ hdj hdi).2
  nlinarith [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hij)]

end

end BLN.CoefficientRatio
