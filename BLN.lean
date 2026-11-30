import BLN.MainTheorems
import BLN.AnalyticConclusions
import BLN.HyperbolicKernel
import BLN.EndpointFaces
import BLN.EndpointMultiplicity
import BLN.GeometricEndpointConclusions
import BLN.GeometricBridge
import BLN.GlobalNeighborliness

/-!
# Certificate-free BLN proof

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). The complete geometric proof is
combined with the uniform analytic balanced comparison. No finite
dimension certificate is used. `AuditUniform.lean` checks the final
statement types and their axiom dependencies.
-/
