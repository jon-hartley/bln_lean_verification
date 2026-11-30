import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Differentiating a finite-interval integral on an open parameter interval

Joint continuity of the derivative on a compact rectangle supplies the
dominating constant. Thus callers need not postulate a domination estimate.
-/

namespace BLN

open MeasureTheory Set Filter Metric
open scoped Topology Interval

theorem parameter_integral_hasDerivAt
    {F F' : ℝ → ℝ → ℝ} {l u r a b : ℝ}
    (hrlo : l < r) (hrhi : r < u)
    (hF : ∀ t ∈ Ioo l u, Continuous (F t))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) ((Ioo l u) ×ˢ univ))
    (hd : ∀ t ∈ Ioo l u, ∀ x : ℝ, HasDerivAt (fun t => F t x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' r x) r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds hrlo hrhi)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hclosed : closedBall r ε ⊆ Ioo l u := by
    intro t ht
    apply hball
    apply mem_ball.2
    have ht' := mem_closedBall.1 ht
    dsimp [ε] at ht'
    linarith
  have hrectangle : (closedBall r ε ×ˢ uIcc a b) ⊆ ((Ioo l u) ×ˢ univ) := by
    intro p hp
    exact ⟨hclosed hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r ε).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF'.mono hrectangle)
  have hF'cont : Continuous (F' r) := by
    have ht : ContinuousOn (fun x : ℝ => (r, x)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hm : MapsTo (fun x : ℝ => (r, x)) univ ((Ioo l u) ×ˢ univ) := by
      intro x _
      exact ⟨⟨hrlo, hrhi⟩, mem_univ x⟩
    exact continuous_iff_continuousOn_univ.2 (hF'.comp ht hm)
  have hmeas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) (volume.restrict (Ι a b)) := by
    filter_upwards [Ioo_mem_nhds hrlo hrhi] with t ht
    exact (hF t ht).aestronglyMeasurable
  have hbound : ∀ᵐ x : ℝ, x ∈ Ι a b → ∀ t ∈ ball r ε, ‖F' t x‖ ≤ C := by
    exact ae_of_all _ (fun x hx t ht => hC (t, x) ⟨ball_subset_closedBall ht, uIoc_subset_uIcc hx⟩)
  have hdiff : ∀ᵐ x : ℝ, x ∈ Ι a b → ∀ t ∈ ball r ε,
      HasDerivAt (fun t => F t x) (F' t x) t := by
    exact ae_of_all _ (fun x _ t ht => hd t (hclosed (ball_subset_closedBall ht)) x)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) hε hmeas
    ((hF r ⟨hrlo, hrhi⟩).intervalIntegrable a b) hF'cont.aestronglyMeasurable
    hbound intervalIntegrable_const hdiff).2

end BLN
