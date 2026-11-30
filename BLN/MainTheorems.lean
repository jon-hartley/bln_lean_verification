import BLN.UniformRefinement.Assembly
import BLN.EndpointOrder

/-!
# Certificate-free analytic assembly

This module connects the uniform estimates and elementary base
calculations to the concrete geometric reduction. No finite dimension
certificate is invoked. Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
-/

namespace BLN.Analytic

noncomputable section

/-- The complete balanced-endpoint comparison for the concrete projective
moment integrals, in every admissible dimension and physical imbalance. -/
theorem balanced_endpoint_target : BalancedEndpointTarget :=
  balanced_endpoint_target_uniform_draft

/-- Both principal analytic conclusions, with no supplied analytic or
finite-certificate premise. -/
theorem both_analytic_targets : BalancedEndpointTarget ∧ EndpointIncrementTarget :=
  ⟨balanced_endpoint_target, endpoint_increment_target⟩

/-- Every unbalanced physical critical parameter strictly exceeds the
balanced one, whenever the two actual roots are specified. -/
theorem balanced_critical_parameter_order {k h : ℕ} (hphys : PhysicalUnbalanced k h)
    {r s : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (hslo : -1 < s) (hshi : s < 1)
    (hr : obstruction k (k % 2) r = 1) (hs : obstruction k h s = 1) : r < s := by
  have hsafe := balanced_endpoint_target k h hphys r hrlo hrhi hr
  exact BLN.critical_parameter_order
    (obstruction_strictMono hphys.1 hphys.2.2.1).monotoneOn
    ⟨hrlo, hrhi⟩ ⟨hslo, hshi⟩ hsafe hs

end

end BLN.Analytic
