import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Analytic multiplicity and polynomial root multiplicity

These generic lemmas identify the standard analytic order with the
algebraic root multiplicity, prove preservation under a regular analytic
coordinate change, and bound the sum at two distinct roots by degree.
-/

namespace BLN.PolynomialMultiplicity

noncomputable section

open Polynomial Set Filter
open scoped Topology

theorem analyticAt_eval (P : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun t => P.eval t) x :=
  (AnalyticOnNhd.eval_polynomial P) x (mem_univ x)

theorem analyticOrder_eq_rootMultiplicity {P : Polynomial ℝ} (hP : P ≠ 0) (x : ℝ) :
    (analyticAt_eval P x).order = (P.rootMultiplicity x : ℕ) := by
  rw [AnalyticAt.order_eq_nat_iff]
  let Q := P /ₘ (X - C x) ^ P.rootMultiplicity x
  refine ⟨fun t => Q.eval t, analyticAt_eval Q x, ?_, ?_⟩
  · exact eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  · exact Eventually.of_forall fun t => by
      have h := congrArg (fun R : Polynomial ℝ => R.eval t)
        (pow_mul_divByMonic_rootMultiplicity_eq P x)
      simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using h.symm

private theorem analyticAt_dslope {f : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dslope f z) z := by
  obtain ⟨p, hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

private theorem order_comp_of_finite_order {f φ : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f (φ z)) (hφ : AnalyticAt ℝ φ z)
    (hd : deriv φ z ≠ 0) (hn : hf.order = n) :
    (hf.comp hφ).order = n := by
  obtain ⟨g, hg, hgz, hfg⟩ := hf.order_eq_nat_iff.mp hn
  let H : ℝ → ℝ := fun t => (dslope φ z t) ^ n * g (φ t)
  have hH : AnalyticAt ℝ H z :=
    ((analyticAt_dslope hφ).pow n).mul (hg.comp' hφ)
  have hHz : H z ≠ 0 := by
    dsimp [H]
    rw [dslope_same]
    exact mul_ne_zero (pow_ne_zero n hd) hgz
  apply (hf.comp hφ).order_eq_nat_iff.mpr
  refine ⟨H, hH, hHz, ?_⟩
  have hpull := hφ.continuousAt.eventually hfg
  filter_upwards [hpull] with t ht
  dsimp only [Function.comp_apply]
  rw [ht]
  have hfactor : φ t - φ z = (t - z) * dslope φ z t := by
    simpa only [smul_eq_mul] using (sub_smul_dslope φ z t).symm
  rw [hfactor, mul_pow]
  dsimp [H]
  ring

/-- A nonzero coordinate derivative preserves the complete analytic order. -/
theorem order_comp_of_deriv_ne_zero {f φ : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f (φ z)) (hφ : AnalyticAt ℝ φ z) (hd : deriv φ z ≠ 0) :
    (hf.comp hφ).order = hf.order := by
  by_cases htop : hf.order = ⊤
  · rw [htop, AnalyticAt.order_eq_top_iff]
    exact hφ.continuousAt.eventually (hf.order_eq_top_iff.mp htop)
  · have hn : hf.order = (hf.order.toNat : ℕ∞) := (ENat.coe_toNat htop).symm
    rw [hn]
    exact order_comp_of_finite_order hf hφ hd hn

private theorem two_counts_le_card (S : Multiset ℝ) {x y : ℝ} (hxy : x ≠ y) :
    S.count x + S.count y ≤ S.card := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    by_cases hzx : z = x
    · subst z
      simp [hxy, Ne.symm hxy] at *
      omega
    · by_cases hzy : z = y
      · subst z
        simp [hxy, Ne.symm hxy] at *
        omega
      · simp [hzx, Ne.symm hzx, hzy, Ne.symm hzy] at *
        omega

theorem two_rootMultiplicities_le_natDegree (P : Polynomial ℝ) {x y : ℝ}
    (hxy : x ≠ y) : P.rootMultiplicity x + P.rootMultiplicity y ≤ P.natDegree := by
  classical
  rw [← count_roots, ← count_roots]
  exact (two_counts_le_card P.roots hxy).trans (card_roots' P)

theorem two_analyticOrders_le_natDegree {P : Polynomial ℝ} (hP : P ≠ 0)
    {x y : ℝ} (hxy : x ≠ y) :
    (analyticAt_eval P x).order + (analyticAt_eval P y).order ≤ (P.natDegree : ℕ) := by
  rw [analyticOrder_eq_rootMultiplicity hP, analyticOrder_eq_rootMultiplicity hP]
  exact_mod_cast two_rootMultiplicities_le_natDegree P hxy

/-- Local multiplication by a nonvanishing analytic carrier and a regular
analytic coordinate preserve a polynomial's exact root multiplicity. -/
theorem order_eq_rootMultiplicity_of_local_representation
    {P : Polynomial ℝ} (hP : P ≠ 0) {f c φ : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (hc : AnalyticAt ℝ c z) (hcz : c z ≠ 0)
    (hφ : AnalyticAt ℝ φ z) (hd : deriv φ z ≠ 0)
    (heq : f =ᶠ[𝓝 z] fun t => c t * P.eval (φ t)) :
    hf.order = (P.rootMultiplicity (φ z) : ℕ) := by
  have hg := hc.mul ((analyticAt_eval P (φ z)).comp' hφ)
  have hord : hg.order = (P.rootMultiplicity (φ z) : ℕ) := by
    rw [AnalyticAt.order_mul, hc.order_eq_zero_iff.mpr hcz, zero_add,
      order_comp_of_deriv_ne_zero (analyticAt_eval P (φ z)) hφ hd,
      analyticOrder_eq_rootMultiplicity hP]
  exact (hg.order_congr heq.symm).trans hord

/-- Common vanishing derivatives of two analytic functions are retained
by their difference, phrased using the equivalent analytic order. -/
theorem nat_le_order_sub {f g : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (hfn : (n : ℕ∞) ≤ hf.order) (hgn : (n : ℕ∞) ≤ hg.order) :
    (n : ℕ∞) ≤ (hf.sub hg).order := by
  obtain ⟨F, hF, hfF⟩ := hf.natCast_le_order_iff.mp hfn
  obtain ⟨G, hG, hgG⟩ := hg.natCast_le_order_iff.mp hgn
  apply (hf.sub hg).natCast_le_order_iff.mpr
  refine ⟨fun t => F t - G t, hF.sub hG, ?_⟩
  filter_upwards [hfF, hgG] with t htF htG
  simp only [Pi.sub_apply, htF, htG, smul_sub]

/-- Two local analytic zeros whose total multiplicity exceeds the degree
force the representing polynomial to vanish identically. -/
theorem polynomial_eq_zero_of_two_local_orders
    {P : Polynomial ℝ} {f c φ : ℝ → ℝ} {x y : ℝ} {m n : ℕ}
    (hfx : AnalyticAt ℝ f x) (hfy : AnalyticAt ℝ f y)
    (hcx : AnalyticAt ℝ c x) (hcy : AnalyticAt ℝ c y)
    (hcx0 : c x ≠ 0) (hcy0 : c y ≠ 0)
    (hφx : AnalyticAt ℝ φ x) (hφy : AnalyticAt ℝ φ y)
    (hdx : deriv φ x ≠ 0) (hdy : deriv φ y ≠ 0)
    (heqx : f =ᶠ[𝓝 x] fun t => c t * P.eval (φ t))
    (heqy : f =ᶠ[𝓝 y] fun t => c t * P.eval (φ t))
    (hxy : φ x ≠ φ y)
    (hm : (m : ℕ∞) ≤ hfx.order) (hn : (n : ℕ∞) ≤ hfy.order)
    (hdegree : P.natDegree < m + n) : P = 0 := by
  by_contra hP
  have hmx := order_eq_rootMultiplicity_of_local_representation hP hfx hcx hcx0 hφx hdx heqx
  have hny := order_eq_rootMultiplicity_of_local_representation hP hfy hcy hcy0 hφy hdy heqy
  rw [hmx] at hm
  rw [hny] at hn
  have hm' : m ≤ P.rootMultiplicity (φ x) := by exact_mod_cast hm
  have hn' : n ≤ P.rootMultiplicity (φ y) := by exact_mod_cast hn
  have hbound := two_rootMultiplicities_le_natDegree P hxy
  omega

end

end BLN.PolynomialMultiplicity
