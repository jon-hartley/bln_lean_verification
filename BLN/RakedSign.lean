import BLN.NormalizedZeroCount
import Mathlib.Topology.Connected.Clopen

/-!
# Sign propagation across even analytic zeros

Local analytic factorization at an even-order zero preserves weak sign.
Connectedness then propagates the sign globally. Applied to normalized
raked interpolation, the antipodal value two fixes the positive sign.
-/

namespace BLN.AnalyticSign

noncomputable section

open Set Filter
open scoped Topology

theorem nonneg_of_even_zero_orders {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (heven : ∀ t, f t = 0 → ∃ n : ℕ, Even n ∧ (hf t).order = n)
    (hpositive : ∃ t, 0 < f t) : ∀ t, 0 ≤ f t := by
  have hall (t : ℝ) : ∃ n : ℕ, Even n ∧ (hf t).order = n := by
    by_cases ht : f t = 0
    · exact heven t ht
    · exact ⟨0, Even.zero, (hf t).order_eq_zero_iff.mpr ht⟩
  let A : Set ℝ := {t | ∀ᶠ u in 𝓝 t, 0 ≤ f u}
  let B : Set ℝ := {t | ∀ᶠ u in 𝓝 t, f u ≤ 0}
  have hA : IsOpen A := isOpen_setOf_eventually_nhds
  have hB : IsOpen B := isOpen_setOf_eventually_nhds
  have hcover : (univ : Set ℝ) ⊆ A ∪ B := by
    intro t _
    obtain ⟨n, hn, ho⟩ := hall t
    obtain ⟨g, hg, hgt, heq⟩ := (hf t).order_eq_nat_iff.mp ho
    rcases lt_or_gt_of_ne hgt with hneg | hpos
    · right
      have hnear : ∀ᶠ u in 𝓝 t, g u < 0 :=
        hg.continuousAt.eventually_lt continuousAt_const hneg
      filter_upwards [heq, hnear] with u hu hgu
      rw [hu, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hn.pow_nonneg _) hgu.le
    · left
      have hnear : ∀ᶠ u in 𝓝 t, 0 < g u :=
        continuousAt_const.eventually_lt hg.continuousAt hpos
      filter_upwards [heq, hnear] with u hu hgu
      rw [hu, smul_eq_mul]
      exact mul_nonneg (hn.pow_nonneg _) hgu.le
  have hdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro t hta htb
    have hz : ∀ᶠ u in 𝓝 t, f u = 0 := by
      filter_upwards [hta, htb] with u hu hv
      exact le_antisymm hv hu
    have htop := (hf t).order_eq_top_iff.mpr hz
    obtain ⟨n, _, hn⟩ := hall t
    rw [hn] at htop
    exact ENat.coe_ne_top n htop
  have hAnonempty : ((univ : Set ℝ) ∩ A).Nonempty := by
    obtain ⟨t, ht⟩ := hpositive
    refine ⟨t, mem_univ t, ?_⟩
    exact (continuousAt_const.eventually_lt (hf t).continuousAt ht).mono fun _ h => h.le
  have hsub := IsPreconnected.subset_left_of_subset_union
    hA hB hdisj hcover hAnonempty isPreconnected_univ
  intro t
  exact (hsub (mem_univ t)).self_of_nhds

/-- Translation by a genuine period preserves standard analytic order. -/
theorem analytic_order_periodic {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    {p : ℝ} (hp : Function.Periodic f p) :
    Function.Periodic (fun t => (hf t).order) p := by
  intro t
  have hφ : AnalyticAt ℝ (fun u : ℝ => u + p) t := analyticAt_id.add analyticAt_const
  have hd : deriv (fun u : ℝ => u + p) t ≠ 0 := by
    have he : deriv (fun u : ℝ => u + p) t = 1 := by
      simpa only [id_eq] using ((hasDerivAt_id t).add_const p).deriv
    rw [he]
    exact one_ne_zero
  have hc := PolynomialMultiplicity.order_comp_of_deriv_ne_zero
    (φ := fun u : ℝ => u + p) (z := t) (hf (t + p)) hφ hd
  have hcomp : AnalyticAt ℝ (fun u : ℝ => f (u + p)) t :=
    (hf (t + p)).comp' (f := fun u : ℝ => u + p) hφ
  have he := hcomp.order_congr
    (Eventually.of_forall fun u => hp u)
  exact hc.symm.trans he.symm

/-- It suffices to know even zero orders on one actual fundamental period. -/
theorem nonneg_of_periodic_even_zero_orders {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) {p : ℝ} (hp : 0 < p)
    (hperiod : Function.Periodic f p) (start : ℝ)
    (heven : ∀ t ∈ Ico start (start + p), f t = 0 →
      ∃ n : ℕ, Even n ∧ (hf t).order = n)
    (hpositive : ∃ t, 0 < f t) : ∀ t, 0 ≤ f t := by
  apply nonneg_of_even_zero_orders hf ?_ hpositive
  intro t ht
  have hpair : Function.Periodic (fun u => (f u, (hf u).order)) p := by
    intro u
    exact Prod.ext (hperiod u) (analytic_order_periodic hf hperiod u)
  obtain ⟨u, hu, heu⟩ := hpair.exists_mem_Ico hp t start
  have hval := congrArg Prod.fst heu
  have hord := congrArg Prod.snd heu
  dsimp only at hval hord
  obtain ⟨n, hn, ho⟩ := heven u hu (hval.symm.trans ht)
  exact ⟨n, hn, hord.trans ho⟩

end

end BLN.AnalyticSign

namespace BLN.Geometry

noncomputable section

open Real Set Trigonometric GeneralizedRolle
open scoped BigOperators

/-- A normalized even-multiplicity interpolant with no additional zeros
in one period is globally nonnegative. -/
theorem normalized_interpolant_nonneg_of_no_extra_zeros
    {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c start : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i) (heven : ∀ i, Even (m i))
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    (hnoextra : ∀ t ∈ Ico start (start + 2 * π), rakedPolynomial 1 a b t = 0 →
      ∃ i, t = x i) :
    ∀ t, 0 ≤ rakedPolynomial 1 a b t := by
  have hf (t : ℝ) := rakedPolynomial_analyticAt 1 a b t
  apply AnalyticSign.nonneg_of_periodic_even_zero_orders hf
    (by positivity : 0 < 2 * π) (rakedPolynomial_periodic 1 a b) start
  · intro t ht hz
    obtain ⟨i, rfl⟩ := hnoextra t ht hz
    exact ⟨m i, heven i,
      normalized_interpolant_exact_orders hk a b x m c hx hm hchart htotal horder i⟩
  · have hi : Nonempty ι := by
      by_contra hi
      haveI : IsEmpty ι := not_nonempty_iff.mp hi
      simp at htotal
      omega
    obtain ⟨i⟩ := hi
    have hz : rakedPolynomial 1 a b (x i) = 0 :=
      (one_le_order_iff (hf (x i))).mp
        ((by exact_mod_cast hm i : (1 : ℕ∞) ≤ (m i : ℕ)).trans (horder i))
    refine ⟨x i + π, ?_⟩
    rw [rakedPolynomial_add_pi, hz]
    norm_num

/-- In the fundamental period, the same polynomial is strictly positive
at every point distinct from the prescribed nodes. -/
theorem normalized_interpolant_pos_of_no_extra_zeros
    {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c start : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i) (heven : ∀ i, Even (m i))
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    (hnoextra : ∀ t ∈ Ico start (start + 2 * π), rakedPolynomial 1 a b t = 0 →
      ∃ i, t = x i)
    {t : ℝ} (ht : t ∈ Ico start (start + 2 * π)) (hnot : ∀ i, t ≠ x i) :
    0 < rakedPolynomial 1 a b t := by
  have hn := normalized_interpolant_nonneg_of_no_extra_zeros hk a b x m c start
    hx hm heven hchart htotal horder hnoextra t
  apply lt_of_le_of_ne hn
  intro he
  obtain ⟨i, hi⟩ := hnoextra t ht he.symm
  exact hnot i hi

end

end BLN.Geometry
