import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Calculus and order implications used by the candidate proof

These are generic implications with explicit analytic hypotheses. This file
does not prove those hypotheses for the BLN moment integrals.
-/

namespace BLN

open Set

/-- A decreasing derivative ratio gives the tangent bound used at the
balanced critical parameter. The derivatives are assumed on the closed
interval, so continuity at its endpoints is included. -/
theorem tangent_of_antitone_ratio
    {F G rho Gprime : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (rho x * Gprime x) x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (Gprime x) x)
    (hGprime : ∀ x ∈ Icc a b, 0 ≤ Gprime x)
    (hrho : AntitoneOn rho (Icc a b)) :
    F b ≤ F a + rho a * (G b - G a) := by
  let H : ℝ → ℝ := fun x => F x - rho a * G x
  have hH : ∀ x ∈ Icc a b,
      HasDerivAt H (rho x * Gprime x - rho a * Gprime x) x := by
    intro x hx
    exact (hF x hx).sub ((hG x hx).const_mul (rho a))
  have hcont : ContinuousOn H (Icc a b) := by
    intro x hx
    exact (hH x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ interior (Icc a b),
      HasDerivWithinAt H (rho x * Gprime x - rho a * Gprime x)
        (interior (Icc a b)) x := by
    intro x hx
    exact (hH x (interior_subset hx)).hasDerivWithinAt
  have hsign : ∀ x ∈ interior (Icc a b),
      rho x * Gprime x - rho a * Gprime x ≤ 0 := by
    intro x hx
    have hx' : x ∈ Icc a b := interior_subset hx
    have hr : rho x ≤ rho a := hrho ⟨le_rfl, hab⟩ hx' hx'.1
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hr (hGprime x hx'))
  have hanti : AntitoneOn H (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hdiff hsign
  have hh := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [H] at hh
  nlinarith

/-- If a monotone obstruction is still below one at one parameter, its
parameter attaining one must be larger. -/
theorem critical_parameter_order
    {F : ℝ → ℝ} {D : Set ℝ} {rBalanced rOther : ℝ}
    (hmono : MonotoneOn F D)
    (hb : rBalanced ∈ D) (ho : rOther ∈ D)
    (hsafe : F rBalanced < 1) (hcritical : F rOther = 1) :
    rBalanced < rOther := by
  by_contra h
  have horder : rOther ≤ rBalanced := le_of_not_gt h
  have hvalue := hmono ho hb horder
  linarith

/-- The dimension-monotonicity conclusion from the geometric minimizer
property and the endpoint inequality, both explicitly supplied here. -/
theorem threshold_decreases_of_endpoint
    (L : ℕ → ℕ → ℝ) (phi : ℕ → ℝ) (k : ℕ)
    (hmin : ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ p + q = k ∧ phi k = L p q)
    (hupper : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q = k + 1 →
      phi (k + 1) ≤ L p q)
    (hend : ∀ p q : ℕ, 1 ≤ p → p ≤ q → L p (q + 1) < L p q) :
    phi (k + 1) < phi k := by
  obtain ⟨p, q, hp, hpq, hsum, hvalue⟩ := hmin
  have hq : 1 ≤ q + 1 := Nat.le_trans (Nat.le_trans hp hpq) (Nat.le_succ q)
  have hsum' : p + (q + 1) = k + 1 := by omega
  rw [hvalue]
  exact lt_of_le_of_lt (hupper p (q + 1) hp hq hsum') (hend p q hp hpq)

end BLN
