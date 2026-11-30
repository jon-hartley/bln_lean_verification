import BLN.CriticalBracket
import BLN.ObstructionDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Strict order of the actual critical parameters

The endpoint-increment theorem and strict monotonicity of the concrete
obstruction imply strict order whenever the indicated critical parameters
exist. The final theorem expresses the same order in arc-length coordinates.
It does not identify these analytic critical arcs with faces of the geometric
Barvinok--Lee--Novik orbitope; that geometric bridge is separate.
-/

namespace BLN.Analytic

noncomputable section

open Set

theorem endpoint_critical_parameter_order {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {r s : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (hslo : -1 < s) (hshi : s < 1)
    (hr : obstruction (p + q) (q - p) r = 1)
    (hs : obstruction (p + q + 1) (q - p + 1) s = 1) : s < r := by
  have hinc := endpoint_increment_target p q hp hpq r hrlo hrhi hr
  by_contra hn
  have hrs : r ≤ s := le_of_not_gt hn
  have hmono := (obstruction_strictMono (k := p + q + 1) (h := q - p + 1)
    (by omega) (by omega)).monotoneOn ⟨hrlo, hrhi⟩ ⟨hslo, hshi⟩ hrs
  rw [hs] at hmono
  linarith

def CriticalArc (p q : ℕ) (L : ℝ) : Prop :=
  0 < L ∧ L < Real.pi ∧ obstruction (p + q) (q - p) (-Real.cos L) = 1

theorem arc_parameter_mem {L : ℝ} (hL0 : 0 < L) (hLpi : L < Real.pi) :
    -Real.cos L ∈ Ioo (-1) 1 := by
  have hcos0 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := L)
    (by norm_num) hLpi.le hL0
  have hcosp := Real.cos_lt_cos_of_nonneg_of_le_pi (x := L) (y := Real.pi)
    hL0.le le_rfl hLpi
  simp only [Real.cos_zero, Real.cos_pi] at hcos0 hcosp
  constructor <;> linarith

/-- Every pair of analytic critical arcs satisfies the strict endpoint order.
Root existence and the geometric characterization are not hidden premises. -/
theorem endpoint_critical_arc_order {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L M : ℝ} (hL : CriticalArc p q L) (hM : CriticalArc p (q + 1) M) : M < L := by
  have hparL := arc_parameter_mem hL.1 hL.2.1
  have hparM := arc_parameter_mem hM.1 hM.2.1
  have hMroot : obstruction (p + q + 1) (q - p + 1) (-Real.cos M) = 1 := by
    have he1 : p + (q + 1) = p + q + 1 := by omega
    have he2 : q + 1 - p = q - p + 1 := by omega
    simpa only [he1, he2] using hM.2.2
  have horder := endpoint_critical_parameter_order hp hpq hparL.1 hparL.2
    hparM.1 hparM.2 hL.2.2 hMroot
  by_contra hn
  have hLM : L ≤ M := le_of_not_gt hn
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show L ∈ Icc 0 Real.pi from ⟨hL.1.le, hL.2.1.le⟩)
    (show M ∈ Icc 0 Real.pi from ⟨hM.1.le, hM.2.1.le⟩) hLM
  linarith

end

end BLN.Analytic
