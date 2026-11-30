import BLN.TangentBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# The elementary logarithmic decay comparison

The proof reduces the derivative sign to the previously certified cubic.
It has no hypotheses about moment functions or a geometric model.
-/

namespace BLN

noncomputable section

open Set

private def decayGap (z : ℝ) : ℝ :=
  Real.log ((1 + 3 * z ^ 2) / 4) - (1 - z ^ 2) / 16 +
    (37 / 20 : ℝ) * (1 - z)

private theorem decayGap_hasDerivAt (z : ℝ) :
    HasDerivAt decayGap
      (-(74 - 245 * z + 222 * z ^ 2 - 15 * z ^ 3) / (40 * (1 + 3 * z ^ 2))) z := by
  have hd : 0 < 1 + 3 * z ^ 2 := by positivity
  have hpoly := ((hasDerivAt_pow 2 z).const_mul 3).const_add 1
  have hlog := (hpoly.div_const 4).log (by positivity : (1 + 3 * z ^ 2) / 4 ≠ 0)
  have hquad := ((hasDerivAt_pow 2 z).const_sub 1).div_const 16
  have hlin := ((hasDerivAt_id z).const_sub 1).const_mul (37 / 20 : ℝ)
  convert (hlog.sub hquad).add hlin using 1
  simp only [pow_one, Nat.cast_ofNat, id_eq]
  field_simp
  ring

private theorem decayGap_antitone : AntitoneOn decayGap (Iic 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iic 1)
  · intro z hz
    exact (decayGap_hasDerivAt z).continuousAt.continuousWithinAt
  · intro z hz
    exact (decayGap_hasDerivAt z).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz1 : z ∈ Iic (1 : ℝ) := interior_subset hz
    rw [(decayGap_hasDerivAt z).deriv]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (slope_cubic_positive hz1))
      (by positivity : 0 < 40 * (1 + 3 * z ^ 2))).le

/-- The numerical comparison used after integrating the logarithmic slope
bound. Equality is permitted at `u=0`. -/
theorem sqrt_log_decay_comparison {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u / 16 - (37 / 20 : ℝ) * (1 - Real.sqrt (1 - u)) ≤
      Real.log (1 - 3 * u / 4) := by
  have hz : Real.sqrt (1 - u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq : (Real.sqrt (1 - u)) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hg := decayGap_antitone (show Real.sqrt (1 - u) ∈ Iic 1 from hz)
    (show (1 : ℝ) ∈ Iic 1 by simp) hz
  have hzero : decayGap 1 = 0 := by norm_num [decayGap]
  rw [hzero] at hg
  unfold decayGap at hg
  rw [hsq] at hg
  have harg : (1 + 3 * (1 - u)) / 4 = 1 - 3 * u / 4 := by ring
  rw [harg] at hg
  linarith

end

end BLN
