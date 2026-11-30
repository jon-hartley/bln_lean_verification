import BLN.CenteredThird
import BLN.LeftEndpoint
import BLN.SlopeDerivative
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and uniqueness of the actual analytic critical parameter

The actual slope has a positive uniform lower bound. Integrating from the
proved vanishing left endpoint compares every admissible obstruction with
the unbounded centered obstruction. Continuity and strict monotonicity
then give a unique crossing of one inside `(-1,1)`.
-/

namespace BLN.Analytic

noncomputable section

open Set Filter
open scoped Topology
open BLN.MomentPolynomials

theorem D_ge_fallingProduct {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrhi : r < 1) : fallingProduct (k : ℝ) h ≤ D (k : ℝ) h r := by
  have hhk : (h : ℝ) < (k : ℝ) := by exact_mod_cast (show h < k by omega)
  have hv : 0 ≤ 1 - r := by linarith
  have hPhi : 1 ≤ BLN.PositiveCoefficients.Phi (k : ℝ) h (1 - r) := by
    have hsum := Finset.single_le_sum
      (f := fun j : ℕ => BLN.PositiveCoefficients.coeff (k : ℝ) (h : ℝ) j * (1 - r) ^ j)
      (s := Finset.range (h + 1))
      (fun j hj => mul_nonneg
        (BLN.PositiveCoefficients.coeff_pos h hhk j (by have := Finset.mem_range.mp hj; omega)).le
        (pow_nonneg hv j)) (show 0 ∈ Finset.range (h + 1) by simp)
    simpa only [BLN.PositiveCoefficients.coeff, pow_zero, one_mul,
      BLN.PositiveCoefficients.Phi, BLN.PositiveCoefficients.series] using hsum
  have hD := BLN.PositiveCoefficients.D_eq_fallingProduct_mul_Phi (k : ℝ) (1 - r) h hhk
  rw [show 1 - (1 - r) = r by ring] at hD
  rw [hD]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hPhi
    (fallingProduct_pos (by omega : h < k)).le

/-- The coefficientwise deficit estimate implies that the actual mean is
at least the parameter itself, including the centered case. -/
theorem parameter_le_mean {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : r ≤ mean k h r := by
  by_cases hh0 : h = 0
  · subst h
    rw [centered_mean_eq_one (by omega) hrlo hrhi]
    exact hrhi.le
  · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hhR : (h : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show h + 2 ≤ k by omega)
    have hfrac : (h : ℝ) / ((k : ℝ) - 1) ≤ 1 :=
      (div_le_one (by linarith : 0 < (k : ℝ) - 1)).2 (by linarith)
    have hd := (BLN.PositiveCoefficients.mean_deficit_upper hk (by omega)
      (by omega : h < k - 1) hrlo hrhi).trans hfrac
    have hmul := (div_le_iff₀ (by linarith : 0 < 1 - r)).1 hd
    linarith

theorem mean_uniform_lower {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 1 / ((k : ℝ) - 1) ≤ mean k h r := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply (div_le_iff₀ (by linarith : 0 < (k : ℝ) - 1)).2
  by_cases hh0 : h = 0
  · subst h
    rw [centered_mean_eq_one (by omega) hrlo hrhi]
    linarith
  · have h := BLN.PositiveCoefficients.one_le_k_sub_one_mul_mean hk (by omega)
      (by omega : h < k - 1) hrlo hrhi
    nlinarith only [h]

theorem Q_mean_le_centered {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : Q r (mean k h r) ≤ 2 * (1 - r) := by
  have hm1 := mean_le_one (k := k) (h := h) (by omega) (by omega) hrlo hrhi
  have hmr := parameter_le_mean hk hh hrlo hrhi
  have hp := mul_nonneg (sub_nonneg.mpr hm1)
    (show 0 ≤ 1 + mean k h r - 2 * r by linarith)
  unfold Q
  nlinarith only [hp]

def rootSlopeLower (k h : ℕ) : ℝ :=
  (fallingProduct (k : ℝ) h / risingProduct (k : ℝ) h) *
    (1 / ((k : ℝ) - 1)) ^ (k - h)

theorem rootSlopeLower_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) :
    0 < rootSlopeLower k h := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_pos (div_pos (fallingProduct_pos (by omega))
    (risingProduct_pos (by linarith) h)) (pow_pos (one_div_pos.2 (by linarith)) _)

/-- The actual derivative ratio is uniformly bounded away from zero on
the entire parameter interval. -/
theorem slope_uniform_lower {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : rootSlopeLower k h ≤ slope k h r := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hbase : 0 ≤ 1 / ((k : ℝ) - 1) := (one_div_pos.2 (by linarith)).le
  have hm := mean_pos (k := k) (h := h) (by omega) hrlo hrhi
  have hQ := Q_pos (x := mean k h r) hrlo hrhi
  have hB : 0 < 2 * (1 - r) := by linarith
  have hrise := risingProduct_pos hkpos h
  have hnorm := div_pos (D_pos (k := k) (h := h) hk (by omega) hrlo hrhi) hrise
  have hfall := div_pos (fallingProduct_pos (by omega : h < k)) hrise
  have hpow := pow_le_pow_left₀ hbase (mean_uniform_lower hk hh hrlo hrhi) (k - h)
  have hnormle := div_le_div_of_nonneg_right
    (D_ge_fallingProduct (k := k) (h := h) hk (by omega) hrhi) hrise.le
  have hratio : 1 ≤ 2 * (1 - r) / Q r (mean k h r) :=
    (one_le_div hQ).2 (Q_mean_le_centered hk hh hrlo hrhi)
  have hpower : 1 ≤ (2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) *
      (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2)) := by
    have h := Real.one_le_rpow hratio (show 0 ≤ (k : ℝ) - 1 / 2 by linarith)
    rw [Real.div_rpow hB.le hQ.le, div_eq_mul_inv] at h
    rw [Real.rpow_neg hQ.le]
    exact h
  unfold rootSlopeLower slope
  calc
    _ ≤ (D (k : ℝ) h r / risingProduct (k : ℝ) h) * (mean k h r) ^ (k - h) :=
      mul_le_mul hnormle hpow (pow_nonneg hbase _) hnorm.le
    _ ≤ ((D (k : ℝ) h r / risingProduct (k : ℝ) h) * (mean k h r) ^ (k - h)) *
        ((2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) *
          (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2))) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower
        (mul_pos hnorm (pow_pos hm _)).le
    _ = _ := by ring

/-- A fixed positive multiple of the centered obstruction is a global
lower bound for every admissible actual obstruction. -/
theorem obstruction_ge_rootSlopeLower_mul_centered {k h : ℕ}
    (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    rootSlopeLower k h * obstruction k 0 r ≤ obstruction k h r := by
  let H : ℝ → ℝ := fun x => obstruction k h x - rootSlopeLower k h * obstruction k 0 x
  have hd (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) r) : HasDerivAt H
      ((slope k h x - rootSlopeLower k h) * obstructionDerivative k 0 x) x := by
    have hxhi : x < 1 := lt_of_le_of_lt hx.2 hrhi
    apply ((obstruction_hasDerivAt_slope hk hh hx.1 hxhi).sub
      ((obstruction_hasDerivAt (k := k) (h := 0) hk (by omega) hx.1 hxhi).const_mul
        (rootSlopeLower k h))).congr_deriv
    ring
  have hmono : MonotoneOn H (Ioc (-1 : ℝ) r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (-1) r)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Ioc (-1 : ℝ) r := interior_subset hx
      have hxhi : x < 1 := lt_of_le_of_lt hx'.2 hrhi
      exact mul_nonneg (sub_nonneg.mpr (slope_uniform_lower hk hh hx'.1 hxhi))
        (obstructionDerivative_pos hk (by omega) hx'.1 hxhi).le
  have hleft : Tendsto H (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (obstruction_tendsto_zero_at_left (k := k) (h := h) hk (by omega)).sub
        ((obstruction_tendsto_zero_at_left (k := k) (h := 0) hk (by omega)).const_mul
          (rootSlopeLower k h))
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] (-1 : ℝ), x < r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hrlo)
  have hle : ∀ᶠ x : ℝ in 𝓝[>] (-1 : ℝ), H x ≤ H r := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hxlo hxhi
    exact hmono ⟨hxlo, hxhi.le⟩ ⟨hrlo, le_rfl⟩ hxhi.le
  have h := le_of_tendsto hleft hle
  dsimp only [H] at h
  linarith

/-- The centered primitive grows at least linearly once its argument is
at least two. This elementary bound suffices for the endpoint crossing. -/
theorem insidePrimitive_ge_linear {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : 2 ≤ z) :
    z / (2 * (k : ℝ)) ≤ insidePrimitive k z := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hzpos : 0 < z := by linarith
  have hbase : z ≤ z ^ 2 - 1 := by nlinarith [sq_nonneg (z - 2)]
  have hbase1 : 1 ≤ z ^ 2 - 1 := by linarith
  have hsq : z ^ 2 ≤ (z ^ 2 - 1) ^ 2 := by
    exact (sq_le_sq₀ hzpos.le (by linarith)).2 hbase
  have hpow : z ^ 2 ≤ (z ^ 2 - 1) ^ k :=
    hsq.trans (pow_le_pow_right₀ hbase1 hk)
  calc
    z / (2 * (k : ℝ)) = z ^ 2 / (2 * (k : ℝ) * z) := by
      field_simp
      ring
    _ ≤ (z ^ 2 - 1) ^ k / (2 * (k : ℝ) * z) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ insidePrimitive k z := insidePrimitive_lower (by omega) (by linarith)

/-- The actual centered obstruction exceeds every prescribed real level
at a parameter strictly between zero and one. -/
theorem centered_obstruction_exists_above {k : ℕ} (hk : 2 ≤ k) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M < obstruction k 0 r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hB := centeredBeta_pos k
  let z : ℝ := 2 * (k : ℝ) * centeredBeta k * (|M| + 1) + 2
  have hz : 2 < z := by
    dsimp only [z]
    have := mul_pos (show 0 < 2 * (k : ℝ) * centeredBeta k by positivity)
      (show 0 < |M| + 1 by positivity)
    linarith
  have hzpos : 0 < z := by linarith
  have hzsq : 0 < z ^ 2 := sq_pos_of_pos hzpos
  let r : ℝ := 1 - 2 / z ^ 2
  have hr0 : 0 < r := by
    have hquot : (2 : ℝ) / z ^ 2 < 1 :=
      (div_lt_one hzsq).2 (by nlinarith [sq_nonneg (z - 2)])
    dsimp only [r]
    linarith
  have hr1 : r < 1 := by
    have hquot : (0 : ℝ) < 2 / z ^ 2 := div_pos (by norm_num) hzsq
    dsimp only [r]
    linarith
  have hzid : 2 / (1 - r) = z ^ 2 := by
    dsimp only [r]
    field_simp
  have hsqrt : Real.sqrt (2 / (1 - r)) = z := by
    rw [hzid, Real.sqrt_sq hzpos.le]
  have hF : obstruction k 0 r = insidePrimitive k z / centeredBeta k := by
    rw [centered_obstruction_eq (by omega) (by linarith) hr1,
      centered_upper_eq_sqrt (by linarith) hr1, hsqrt]
  have hlinear := div_le_div_of_nonneg_right
    (insidePrimitive_ge_linear hk hz.le) hB.le
  have hM : M < z / (2 * (k : ℝ) * centeredBeta k) := by
    apply (lt_div_iff₀ (by positivity)).2
    have hm := mul_le_mul_of_nonneg_right (le_abs_self M)
      (show 0 ≤ 2 * (k : ℝ) * centeredBeta k by positivity)
    dsimp only [z]
    nlinarith only [hm, show 0 < 2 * (k : ℝ) * centeredBeta k by positivity]
  refine ⟨r, hr0, hr1, ?_⟩
  rw [hF]
  rw [div_div] at hlinear
  exact hM.trans_le hlinear

/-- Every admissible actual obstruction exceeds every real level before
the right endpoint. -/
theorem obstruction_exists_above {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M < obstruction k h r := by
  have hC := rootSlopeLower_pos hk hh
  obtain ⟨r, hr0, hr1, hM⟩ :=
    centered_obstruction_exists_above hk (M / rootSlopeLower k h)
  refine ⟨r, hr0, hr1, ?_⟩
  have hM' : M < rootSlopeLower k h * obstruction k 0 r := by
    have := (div_lt_iff₀ hC).1 hM
    simpa only [mul_comm] using this
  exact hM'.trans_le (obstruction_ge_rootSlopeLower_mul_centered hk hh (by linarith) hr1)

/-- The actual obstruction diverges at the right endpoint. -/
theorem obstruction_tendsto_atTop_at_right {k h : ℕ} (hk : 2 ≤ k)
    (hh : h ≤ k - 2) :
    Tendsto (obstruction k h) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_atTop.2 (fun M => ?_)
  obtain ⟨b, hb0, hb1, hMb⟩ := obstruction_exists_above hk hh M
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), b < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hb1)
  filter_upwards [self_mem_nhdsWithin, hnear] with r hr1 hbr
  have hbdom : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hrdom : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  exact (hMb.trans ((obstruction_strictMono hk hh) hbdom hrdom hbr)).le

/-- Every admissible actual obstruction has exactly one crossing of one
in the open parameter interval. The result includes dimensions two and
three, so no endpoint fallback is necessary for the analytic threshold. -/
theorem analytic_critical_root_exists_unique {k h : ℕ} (hk : 2 ≤ k)
    (hh : h ≤ k - 2) :
    ∃! r : ℝ, r ∈ Ioo (-1 : ℝ) 1 ∧ obstruction k h r = 1 := by
  have hleft := obstruction_tendsto_zero_at_left (k := k) (h := h) hk (by omega)
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (-1 : ℝ), obstruction k h a < 1 :=
    hleft.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] (-1 : ℝ), a < 0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hevent : ∀ᶠ a : ℝ in 𝓝[>] (-1 : ℝ),
      -1 < a ∧ a < 0 ∧ obstruction k h a < 1 := by
    filter_upwards [self_mem_nhdsWithin, hnear, hsmall] with a ha1 ha0 haF
    exact ⟨ha1, ha0, haF⟩
  obtain ⟨a, ha1, ha0, haF⟩ := hevent.exists
  obtain ⟨b, hb0, hb1, hbF⟩ := obstruction_exists_above hk hh 1
  have hab : a ≤ b := by linarith
  have hc : ContinuousOn (obstruction k h) (Icc a b) := by
    intro x hx
    exact (obstruction_hasDerivAt hk hh
      (by have := hx.1; linarith) (by have := hx.2; linarith)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hrF⟩ := intermediate_value_Icc hab hc ⟨haF.le, hbF.le⟩
  have hrdom : r ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ha1 hr.1, lt_of_le_of_lt hr.2 hb1⟩
  refine ⟨r, ⟨hrdom, hrF⟩, ?_⟩
  intro s hs
  exact (obstruction_strictMono hk hh).injOn hs.1 hrdom (hs.2.trans hrF.symm)

end

end BLN.Analytic
