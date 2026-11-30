import BLN.Problem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebra of the obstruction derivative

These explicit rational identities provide the algebraic part of the
fixed-interval differentiation argument. The analytic differentiation and
integration statements are supplied separately.
-/

namespace BLN.ObstructionAlgebra

noncomputable section

open BLN.Analytic

def delta (k h : ℕ) (r m : ℝ) : ℝ :=
  ((k : ℝ) - (h : ℝ) + 2 * (h : ℝ) * r * m -
    ((k : ℝ) + (h : ℝ)) * m ^ 2) / (1 - r ^ 2)

def omega (k h : ℕ) (r m : ℝ) : ℝ :=
  ((k : ℝ) + (h : ℝ)) * (m - r) / (1 - r ^ 2)

def T (k h : ℕ) (r m t : ℝ) : ℝ :=
  let x := m * t
  x * ((m - r) * x + 1 - r * m) / (1 - r ^ 2) +
    delta k h r m * t * (m - x)

def Tt (k h : ℕ) (r m t : ℝ) : ℝ :=
  let x := m * t
  m * (((m - r) * x + 1 - r * m) + x * (m - r)) / (1 - r ^ 2) +
    delta k h r m * (m - 2 * x)

def parameterBracket (k h : ℕ) (r m t : ℝ) : ℝ :=
  let x := m * t
  let K := (k : ℝ) + 1 / 2
  let a := (k : ℝ) - (h : ℝ) - 1
  let δ := delta k h r m
  2 * m * δ * (1 - t) * x + m ^ 2 * (1 - t) *
    (a * δ * t + x * (-K) / Q r x * (2 * (x - r) * δ * t - 2 * x)) +
    m ^ 2 * (1 - t) * x * omega k h r m

def spatialBracket (k h : ℕ) (r m t : ℝ) : ℝ :=
  let x := m * t
  let K := (k : ℝ) + 1 / 2
  let a := (k : ℝ) - (h : ℝ) - 1
  (a * m + x * (-K) / Q r x * 2 * (x - r) * m) * T k h r m t +
    x * Tt k h r m t

/-- Exact cancellation of the parameter and spatial derivative brackets. -/
theorem brackets_equal (k h : ℕ) (r m t : ℝ)
    (hc : 1 - r ^ 2 ≠ 0) (hq : Q r (m * t) ≠ 0) :
    parameterBracket k h r m t = spatialBracket k h r m t := by
  unfold parameterBracket spatialBracket T Tt delta omega
  dsimp
  field_simp
  unfold Q
  ring

/-- `Tt` is the actual derivative of the polynomial `T` in its interval variable. -/
theorem T_hasDerivAt (k h : ℕ) (r m t : ℝ) :
    HasDerivAt (T k h r m) (Tt k h r m t) t := by
  have hx := (hasDerivAt_id t).const_mul m
  have h1 := ((hx.const_mul (m - r)).add_const 1).sub_const (r * m)
  have h2 := (hx.mul h1).div_const (1 - r ^ 2)
  have h3 := ((hasDerivAt_id t).const_mul (delta k h r m)).mul
    ((hasDerivAt_const t m).sub hx)
  convert h2.add h3 using 1
  simp only [Tt, id_eq]
  ring

end

end BLN.ObstructionAlgebra
