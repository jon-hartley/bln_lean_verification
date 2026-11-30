import BLN.PolynomialMultiplicity
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Sort

/-!
# Rolle's theorem with prescribed analytic multiplicities

The witnesses are actual zeros of the derivative: at each old node the
multiplicity decreases by one, and an additional zero is chosen in every
gap.  Zero multiplicities at old nodes are retained, which makes the
finite indexing and the total multiplicity formula uniform.
-/

namespace BLN.GeneralizedRolle

noncomputable section

open Set Filter
open scoped BigOperators Topology

theorem order_deriv_ge {f : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f z) (hn : 0 < n) (ho : (n : ℕ∞) ≤ hf.order) :
    ((n - 1 : ℕ) : ℕ∞) ≤ hf.deriv.order := by
  obtain ⟨g, hg, hfg⟩ := hf.natCast_le_order_iff.mp ho
  let H : ℝ → ℝ := fun t => (n : ℝ) * g t + (t - z) * deriv g t
  have hH : AnalyticAt ℝ H z :=
    (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
  apply hf.deriv.natCast_le_order_iff.mpr
  refine ⟨H, hH, ?_⟩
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

theorem one_le_order_iff {f : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) :
    (1 : ℕ∞) ≤ hf.order ↔ f z = 0 := by
  constructor
  · intro ho
    by_contra hz
    have he := hf.order_eq_zero_iff.mpr hz
    rw [he] at ho
    exact (by norm_num : ¬ (1 : ℕ∞) ≤ 0) ho
  · intro hz
    apply hf.natCast_le_order_iff.mpr
    refine ⟨dslope f z, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hf
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    · exact Eventually.of_forall fun t => by
        simpa only [pow_one, hz, sub_zero] using (sub_smul_dslope f z t).symm

/-- The old nodes, with one fewer zero, together with one derivative zero
in each open gap, give total multiplicity one less than the original total. -/
theorem exists_derivative_configuration {n : ℕ} {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (m : Fin (n + 1) → ℕ) (hm : ∀ i, 0 < m i)
    (ho : ∀ i, (m i : ℕ∞) ≤ (hf (x i)).order) :
    ∃ y : (Fin (n + 1) ⊕ Fin n) → ℝ,
      Function.Injective y ∧
      (∀ i, y (Sum.inl i) = x i) ∧
      (∀ j, y (Sum.inr j) ∈ Ioo (x j.castSucc) (x j.succ)) ∧
      (∀ i, ((Sum.elim (fun j => m j - 1) (fun _ => 1) i : ℕ) : ℕ∞) ≤
        (hf (y i)).deriv.order) ∧
      (∑ i : Fin (n + 1) ⊕ Fin n,
        Sum.elim (fun j => m j - 1) (fun _ => 1) i) + 1 = ∑ i, m i := by
  classical
  have hz (i : Fin (n + 1)) : f (x i) = 0 := by
    have hmi : (1 : ℕ∞) ≤ (m i : ℕ) := by exact_mod_cast hm i
    exact (one_le_order_iff (hf (x i))).mp (hmi.trans (ho i))
  have hg (j : Fin n) : ∃ t ∈ Ioo (x j.castSucc) (x j.succ), deriv f t = 0 :=
    exists_deriv_eq_zero (hx (by simp))
      (fun t _ => (hf t).continuousAt.continuousWithinAt) ((hz _).trans (hz _).symm)
  choose g hgi hgz using hg
  let y : (Fin (n + 1) ⊕ Fin n) → ℝ := Sum.elim x g
  have hgmono : StrictMono g := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (hgi i).2.trans_le ((hx.monotone hle).trans (hgi j).1.le)
  have hcross (i : Fin (n + 1)) (j : Fin n) : x i ≠ g j := by
    rcases le_or_gt i.val j.val with hij | hij
    · exact ne_of_lt ((hx.monotone (show i ≤ j.castSucc from hij)).trans_lt (hgi j).1)
    · exact ne_of_gt ((hgi j).2.trans_le
        (hx.monotone (show j.succ ≤ i from hij)))
  refine ⟨y, ?_, (fun _ => rfl), hgi, ?_, ?_⟩
  · intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hx.injective he)
      | inr j => exact False.elim (hcross i j he)
    | inr i =>
      cases j with
      | inl j => exact False.elim (hcross j i he.symm)
      | inr j => exact congrArg Sum.inr (hgmono.injective he)
  · intro i
    cases i with
    | inl i => exact order_deriv_ge (hf (x i)) (hm i) (ho i)
    | inr i => exact (one_le_order_iff (hf (g i)).deriv).mpr (hgz i)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum : (∑ i, ((m i - 1) + 1)) = ∑ i, m i := by
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (hm i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_assoc] using hsum

/-- Every derivative witness remains in an enclosing open interval. -/
theorem derivative_configuration_mem_Ioo {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y : (Fin (n + 1) ⊕ Fin n) → ℝ)
    {a b : ℝ} (hx : ∀ i, x i ∈ Ioo a b)
    (hleft : ∀ i, y (Sum.inl i) = x i)
    (hgap : ∀ j, y (Sum.inr j) ∈ Ioo (x j.castSucc) (x j.succ)) :
    ∀ i, y i ∈ Ioo a b := by
  intro i
  cases i with
  | inl i => simpa only [hleft] using hx i
  | inr i => exact ⟨(hx i.castSucc).1.trans (hgap i).1,
      (hgap i).2.trans (hx i.succ).2⟩

end

end BLN.GeneralizedRolle
