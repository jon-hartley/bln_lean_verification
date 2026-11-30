import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Analytic orders and finite derivative jets

The standard analytic order is equivalent to vanishing of the corresponding
ordinary iterated derivatives. These lemmas make the finite interpolation
conditions usable as a linear map without assuming an order/jet bridge.
-/

namespace BLN.AnalyticJets

noncomputable section

open Filter
open scoped Topology

theorem order_deriv_of_order_pos {f : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f z) (hn : 0 < n) (horder : hf.order = n) :
    hf.deriv.order = (n - 1 : ℕ) := by
  obtain ⟨g, hg, hgz, hfg⟩ := hf.order_eq_nat_iff.mp horder
  let H : ℝ → ℝ := fun t => (n : ℝ) * g t + (t - z) * deriv g t
  have hH : AnalyticAt ℝ H z :=
    (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
  have hHz : H z ≠ 0 := by
    dsimp [H]
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hgz
  apply hf.deriv.order_eq_nat_iff.mpr
  refine ⟨H, hH, hHz, ?_⟩
  have hgd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ g t :=
    hg.eventually_analyticAt.mono fun _ ht => ht.differentiableAt
  have heq : f =ᶠ[𝓝 z] fun t => (t - z) ^ n * g t := by
    simpa only [smul_eq_mul] using hfg
  filter_upwards [heq.deriv, hgd] with t ht hgt
  rw [ht]
  have hprod := ((((hasDerivAt_id t).sub_const z).pow n).mul hgt.hasDerivAt).deriv
  simp only [id_eq, mul_one, smul_eq_mul] at hprod ⊢
  rw [hprod]
  have hpow : (t - z) ^ n = (t - z) ^ (n - 1) * (t - z) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]
  dsimp [H]
  ring

theorem order_deriv_eq_top {f : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (h : hf.order = ⊤) : hf.deriv.order = ⊤ := by
  apply hf.deriv.order_eq_top_iff.mpr
  have heq : f =ᶠ[𝓝 z] fun _ => 0 := hf.order_eq_top_iff.mp h
  simpa only [deriv_const'] using heq.deriv

theorem succ_le_order_iff {f : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ hf.order ↔ f z = 0 ∧ (n : ℕ∞) ≤ hf.deriv.order := by
  by_cases htop : hf.order = ⊤
  · have hz : f z = 0 := (hf.order_eq_top_iff.mp htop).self_of_nhds
    rw [htop, order_deriv_eq_top hf htop]
    simp [hz]
  · let m := hf.order.toNat
    have hm : hf.order = (m : ℕ∞) := (ENat.coe_toNat htop).symm
    by_cases hm0 : m = 0
    · have hz : f z ≠ 0 := hf.order_eq_zero_iff.mp (by simpa [hm0] using hm)
      simp [hm, hm0, hz]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hz : f z = 0 := by
        by_contra hz
        have ho := hf.order_eq_zero_iff.mpr hz
        rw [hm] at ho
        have : m = 0 := by exact_mod_cast ho
        exact hm0 this
      rw [hm, order_deriv_of_order_pos hf hmpos hm]
      simp only [hz, true_and, ENat.coe_le_coe]
      omega

/-- Vanishing order at least `n` is exactly vanishing of derivatives
of orders strictly below `n`. The statement includes infinite order. -/
theorem nat_le_order_iff_iteratedDeriv_eq_zero {f : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (n : ℕ) :
    (n : ℕ∞) ≤ hf.order ↔ ∀ j < n, iteratedDeriv j f z = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [succ_le_order_iff hf n, ih hf.deriv]
    constructor
    · rintro ⟨hz, hd⟩ j hj
      cases j with
      | zero => simpa using hz
      | succ j => simpa only [iteratedDeriv_succ'] using hd j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa only [iteratedDeriv_succ'] using h (j + 1) (by omega)

end

end BLN.AnalyticJets
