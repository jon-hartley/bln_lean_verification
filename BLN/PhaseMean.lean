import BLN.Problem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The concrete trigonometric phase

The phase is characterized by the actual signed integral, and exists uniquely
inside an arc of length strictly between zero and pi. No projective integral
identity or geometric support criterion is assumed here.
-/

namespace BLN.Trigonometric

noncomputable section
open Real MeasureTheory Set

def trigWeight (p q : ℕ) (L u : ℝ) : ℝ :=
  Real.sin u ^ (2 * p - 1) * Real.sin (L - u) ^ (2 * q - 1)

def phaseIntegral (p q : ℕ) (L s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, trigWeight p q L u * Real.sin (s - u)

def trigInner (p q : ℕ) (L s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, trigWeight p q L u * Real.sin (s - u)

def trigOuter (p q : ℕ) (L s : ℝ) : ℝ :=
  ∫ u in L..Real.pi,
    Real.sin u ^ (2 * p - 1) * Real.sin (u - L) ^ (2 * q - 1) * Real.sin (u - s)

def trigDerivative (p q : ℕ) (L s t : ℝ) : ℝ :=
  Real.sin t ^ (2 * p - 1) * Real.sin (t - L) ^ (2 * q - 1) * Real.sin (t - s)

def trigPrimitive (p q : ℕ) (L s t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, trigDerivative p q L s u

def phaseCosMoment (p q : ℕ) (L : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, trigWeight p q L u * Real.cos u

def phaseSinMoment (p q : ℕ) (L : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, trigWeight p q L u * Real.sin u

theorem continuous_trigWeight (p q : ℕ) (L : ℝ) : Continuous (trigWeight p q L) := by
  exact (Real.continuous_sin.pow _).mul
    ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).pow _)

theorem continuous_trigDerivative (p q : ℕ) (L s : ℝ) :
    Continuous (trigDerivative p q L s) := by
  exact ((Real.continuous_sin.pow _).mul
    ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).pow _)).mul
      (Real.continuous_sin.comp (continuous_id.sub continuous_const))

theorem trigWeight_pos {p q : ℕ} {L u : ℝ}
    (_hL : 0 < L) (hLpi : L < Real.pi) (hu : u ∈ Ioo 0 L) :
    0 < trigWeight p q L u := by
  exact mul_pos
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_trans hu.2 hLpi)) _)
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.2) (by linarith [hu.1])) _)

theorem trigWeight_nonneg {p q : ℕ} {L u : ℝ}
    (_hL : 0 ≤ L) (hLpi : L ≤ Real.pi) (hu : u ∈ Icc 0 L) :
    0 ≤ trigWeight p q L u := by
  exact mul_nonneg
    (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hu.1, hu.2.trans hLpi⟩) _)
    (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.2], by linarith [hu.1]⟩) _)

theorem phaseIntegral_eq (p q : ℕ) (L s : ℝ) :
    phaseIntegral p q L s =
      phaseCosMoment p q L * Real.sin s - phaseSinMoment p q L * Real.cos s := by
  have hc := (continuous_trigWeight p q L).mul Real.continuous_cos
  have hs := (continuous_trigWeight p q L).mul Real.continuous_sin
  calc
    phaseIntegral p q L s = ∫ u in (0 : ℝ)..L,
      Real.sin s * (trigWeight p q L u * Real.cos u) -
        Real.cos s * (trigWeight p q L u * Real.sin u) := by
          apply intervalIntegral.integral_congr
          intro u hu
          simp only [Real.sin_sub]
          ring
    _ = Real.sin s * phaseCosMoment p q L - Real.cos s * phaseSinMoment p q L := by
      rw [intervalIntegral.integral_sub
        ((continuous_const.mul hc).intervalIntegrable 0 L)
        ((continuous_const.mul hs).intervalIntegrable 0 L)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    _ = _ := by ring

theorem continuous_phaseIntegral (p q : ℕ) (L : ℝ) :
    Continuous (phaseIntegral p q L) := by
  have he : phaseIntegral p q L = fun s =>
      phaseCosMoment p q L * Real.sin s - phaseSinMoment p q L * Real.cos s :=
    funext (phaseIntegral_eq p q L)
  rw [he]
  exact (continuous_const.mul Real.continuous_sin).sub
    (continuous_const.mul Real.continuous_cos)

theorem phaseSinMoment_pos {p q : ℕ} {L : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) : 0 < phaseSinMoment p q L := by
  apply intervalIntegral.integral_pos hL
    (((continuous_trigWeight p q L).mul Real.continuous_sin).continuousOn)
  · intro u hu
    exact mul_nonneg (trigWeight_nonneg hL.le hLpi.le ⟨hu.1.le, hu.2⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨hu.1.le, hu.2.trans hLpi.le⟩)
  · refine ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (trigWeight_pos hL hLpi ⟨by linarith, by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem phaseIntegral_zero_neg {p q : ℕ} {L : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) : phaseIntegral p q L 0 < 0 := by
  rw [phaseIntegral_eq]
  simpa using neg_neg_of_pos (phaseSinMoment_pos (p := p) (q := q) hL hLpi)

theorem phaseIntegral_length_pos {p q : ℕ} {L : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) : 0 < phaseIntegral p q L L := by
  apply intervalIntegral.integral_pos hL
    (((continuous_trigWeight p q L).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).continuousOn)
  · intro u hu
    exact mul_nonneg (trigWeight_nonneg hL.le hLpi.le ⟨hu.1.le, hu.2⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨by dsimp; linarith [hu.2], by dsimp; linarith [hu.1]⟩)
  · refine ⟨L / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (trigWeight_pos hL hLpi ⟨by linarith, by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp; linarith) (by dsimp; linarith))

theorem phaseIntegral_zero_unique {p q : ℕ} {L s t : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (ht : t ∈ Ioo 0 L)
    (hps : phaseIntegral p q L s = 0) (hpt : phaseIntegral p q L t = 0) : s = t := by
  have hcross : phaseIntegral p q L s * Real.sin t -
      phaseIntegral p q L t * Real.sin s =
      -(phaseSinMoment p q L) * Real.sin (t - s) := by
    rw [phaseIntegral_eq, phaseIntegral_eq, Real.sin_sub]
    ring
  rw [hps, hpt] at hcross
  have hzero : Real.sin (t - s) = 0 := by
    have hprod : -(phaseSinMoment p q L) * Real.sin (t - s) = 0 := by
      simpa using hcross.symm
    exact (mul_eq_zero.mp hprod).resolve_left
      (neg_ne_zero.mpr (ne_of_gt (phaseSinMoment_pos hL hLpi)))
  have he : t - s = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs.2, ht.1])
      (by linarith [ht.2, hs.1])).mp hzero
  linarith

theorem phase_exists_unique (p q : ℕ) {L : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) :
    ∃! s : ℝ, s ∈ Ioo 0 L ∧ phaseIntegral p q L s = 0 := by
  obtain ⟨s, hs, hz⟩ := intermediate_value_Ioo hL.le
    (continuous_phaseIntegral p q L).continuousOn
    ⟨phaseIntegral_zero_neg hL hLpi, phaseIntegral_length_pos hL hLpi⟩
  refine ⟨s, ⟨hs, hz⟩, ?_⟩
  intro t ht
  exact phaseIntegral_zero_unique hL hLpi ht.1 hs ht.2 hz

end
end BLN.Trigonometric
