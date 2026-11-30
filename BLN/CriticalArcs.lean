import BLN.AnalyticRoots
import BLN.EndpointOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Existence and uniqueness of the actual analytic critical arc

The unique actual obstruction root in `(-1,1)` has the arc coordinate
`arccos (-r)`, strictly between zero and pi. This proves existence for
the `CriticalArc` predicate used by the endpoint-order theorem. The
separate identification with the geometric face threshold is not part
of this coordinate-change result.
-/

namespace BLN.Analytic

noncomputable section

open Set

/-- Every physical pair has a unique analytic critical arc, strictly
shorter than pi. -/
theorem analytic_critical_arc_exists_unique {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) : ∃! L : ℝ, CriticalArc p q L := by
  obtain ⟨r, hr, huniq⟩ := analytic_critical_root_exists_unique
    (k := p + q) (h := q - p) (by omega) (by omega)
  have hcos : Real.cos (Real.arccos (-r)) = -r :=
    Real.cos_arccos (by have := hr.1.2; linarith) (by have := hr.1.1; linarith)
  have hL0 : 0 < Real.arccos (-r) :=
    Real.arccos_pos.2 (by have := hr.1.1; linarith)
  have hLpi : Real.arccos (-r) < Real.pi := by
    have h := Real.arccos_lt_arccos (x := -1) (y := -r)
      (by norm_num) (by have := hr.1.2; linarith) (by have := hr.1.1; linarith)
    simpa only [Real.arccos_neg_one] using h
  have hL : CriticalArc p q (Real.arccos (-r)) := by
    refine ⟨hL0, hLpi, ?_⟩
    rw [hcos, neg_neg]
    exact hr.2
  refine ⟨Real.arccos (-r), hL, ?_⟩
  intro M hM
  have hMr : -Real.cos M = r :=
    huniq (-Real.cos M) ⟨arc_parameter_mem hM.1 hM.2.1, hM.2.2⟩
  apply Real.injOn_cos ⟨hM.1.le, hM.2.1.le⟩ ⟨hL0.le, hLpi.le⟩
  rw [hcos]
  linarith only [hMr]

end

end BLN.Analytic
