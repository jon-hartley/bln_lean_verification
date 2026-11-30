import BLN.CoefficientRatio

/-!
# Derivative signs from opposite coefficient ordering

Pointwise derivative corollaries of the already proved weighted covariance
identity, including differentiability needed for composition.
-/

namespace BLN.CoefficientRatio

noncomputable section

open scoped BigOperators

theorem powerRatio_hasDerivAt_deriv {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerRatio s a e c) (deriv (powerRatio s a e c) x) x := by
  have hd := powerRatio_hasDerivAt s a e c hx
    (ne_of_gt (powerSum_pos s a e hs ha hx))
  rw [hd.deriv]
  exact hd

theorem powerRatio_differentiableAt {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (powerRatio s a e c) x :=
  (powerRatio_hasDerivAt_deriv s a e c hs ha hx).differentiableAt

/-- Opposite ordering of powers and coefficient ratios makes the actual
derivative nonpositive at each positive argument. -/
theorem deriv_powerRatio_nonpos {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0)
    {x : ℝ} (hx : 0 < x) : deriv (powerRatio s a e c) x ≤ 0 := by
  have hp : 0 < powerSum s a e x := powerSum_pos s a e hs ha hx
  have hw : ∀ i ∈ s, 0 < powerTerm (a i) (e i) x := by
    intro i hi
    exact mul_pos (ha i hi) (Real.rpow_pos_of_pos hx (e i))
  have hv := weighted_covariance_nonpos s (fun i => powerTerm (a i) (e i) x) e c
    (fun i hi => (hw i hi).le) hec
  rw [(powerRatio_hasDerivAt s a e c hx hp.ne').deriv]
  apply div_nonpos_of_nonpos_of_nonneg
  · dsimp only [powerSum, powerNumerator]
    nlinarith only [hv]
  · exact (mul_pos hx (sq_pos_of_pos hp)).le

/-- A strict pair gives a strictly negative actual derivative. -/
theorem deriv_powerRatio_neg {ι : Type*} (s : Finset ι) (a e c : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0)
    (hstrict : ∃ i ∈ s, ∃ j ∈ s, (e i - e j) * (c i - c j) < 0)
    {x : ℝ} (hx : 0 < x) : deriv (powerRatio s a e c) x < 0 := by
  have hp : 0 < powerSum s a e x := powerSum_pos s a e hs ha hx
  have hw : ∀ i ∈ s, 0 < powerTerm (a i) (e i) x := by
    intro i hi
    exact mul_pos (ha i hi) (Real.rpow_pos_of_pos hx (e i))
  have hv := weighted_covariance_neg s (fun i => powerTerm (a i) (e i) x) e c
    hw hec hstrict
  rw [(powerRatio_hasDerivAt s a e c hx hp.ne').deriv]
  apply div_neg_of_neg_of_pos
  · dsimp only [powerSum, powerNumerator]
    nlinarith only [hv]
  · exact mul_pos hx (sq_pos_of_pos hp)

end

end BLN.CoefficientRatio
