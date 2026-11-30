import BLN.SlopeMonotonicity
import BLN.LeftEndpoint

/-! # An integrated lower bound from the decreasing actual slope -/

namespace BLN.Analytic

noncomputable section

open Set Filter
open scoped Topology

theorem obstruction_ge_slope_mul_centered {k h : ℕ} (hk : 4 ≤ k)
    (hh0 : 1 ≤ h) (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    slope k h r * obstruction k 0 r ≤ obstruction k h r := by
  let H : ℝ → ℝ := fun t => obstruction k h t - slope k h r * obstruction k 0 t
  have hmem : ∀ t ∈ Ioc (-1) r, t ∈ Ioo (-1) 1 := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt hrhi⟩
  have hd : ∀ t ∈ Ioc (-1) r,
      HasDerivAt H (slope k h t * obstructionDerivative k 0 t -
        slope k h r * obstructionDerivative k 0 t) t := by
    intro t ht
    exact (obstruction_hasDerivAt_slope (by omega) hh (hmem t ht).1 (hmem t ht).2).sub
      ((obstruction_hasDerivAt (k := k) (h := 0) (by omega) (by omega)
        (hmem t ht).1 (hmem t ht).2).const_mul (slope k h r))
  have hmono : MonotoneOn H (Ioc (-1) r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (-1) r)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioc (-1) r := interior_subset ht
      have hs := (slope_strictAnti hk hh0 hh).antitoneOn (hmem t ht') ⟨hrlo, hrhi⟩ ht'.2
      have hp := (obstructionDerivative_pos (k := k) (h := 0) (by omega) (by omega)
        (hmem t ht').1 (hmem t ht').2).le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hp]
  have hleft : Tendsto H (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (obstruction_tendsto_zero_at_left (k := k) (h := h) (by omega) (by omega)).sub
        ((obstruction_tendsto_zero_at_left (k := k) (h := 0) (by omega) (by omega)).const_mul
          (slope k h r))
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (-1 : ℝ), t < r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hrlo)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (-1 : ℝ), H t ≤ H r := by
    filter_upwards [self_mem_nhdsWithin, hnear] with t htlo hthi
    exact hmono ⟨htlo, hthi.le⟩ ⟨hrlo, le_rfl⟩ hthi.le
  have h := le_of_tendsto hleft hle
  dsimp only [H] at h
  linarith

end

end BLN.Analytic
