import BLN.ParityPolynomial
import BLN.ObstructionDerivative
import BLN.ReferenceConnection

/-! # The general finite-case formula derived from the actual integrals -/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set
open BLN.MomentPolynomials

def parityBoundary (k h : ℕ) (r x : ℝ) : ℝ :=
  powerWeight (k - h) ((k : ℝ) - 1 / 2) r x * S (k : ℝ) h r x / D (k : ℝ) h r

theorem parityBoundary_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (parityBoundary k h r)
      ((-1 : ℝ) ^ h * (x - mean k h r) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x -
        (risingProduct (k : ℝ) h / D (k : ℝ) h r) * (x - 1) *
          powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x) x := by
  have hD := ne_of_gt (D_pos hk (by omega : h ≤ k - 1) hrlo hrhi)
  have hQ := Q_pos (x := x) hrlo hrhi
  have hn : k - h ≠ 0 := by omega
  have hpred : k - h - 1 = k - 1 - h := by omega
  have hcast : ((k - h : ℕ) : ℝ) = (k : ℝ) - (h : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hpow : x ^ (k - h) = x ^ (k - 1 - h) * x := by
    rw [← pow_succ]
    congr 1
    omega
  have hcenter : x ^ (k - 1) = x ^ (k - 1 - h) * x ^ h := by
    rw [← pow_add]
    congr 1
    omega
  have he : -((k : ℝ) - 1 / 2) - 1 = -((k : ℝ) + 1 / 2) := by ring
  have hrpow : (Q r x) ^ (-((k : ℝ) - 1 / 2)) =
      (Q r x) ^ (-((k : ℝ) + 1 / 2)) * Q r x := by
    rw [← Real.rpow_add_one hQ.ne']
    congr 1
    ring
  have hd := ((powerWeight_hasDerivAt_raw (k - h) ((k : ℝ) - 1 / 2) hrlo hrhi x).mul
    (S_hasDerivAt (k : ℝ) r x h)).div_const (D (k : ℝ) h r)
  apply hd.congr_deriv
  have hid := S_identity (k : ℝ) r x h
  rw [← D_mul_mean_eq_numerator hk (by omega : h ≤ k - 1) hrlo hrhi] at hid
  unfold powerWeight
  simp only [hpred, hcast, he, hrpow, hpow, hcenter]
  calc
    _ = (x ^ (k - 1 - h) * (Q r x) ^ (-((k : ℝ) + 1 / 2)) / D (k : ℝ) h r) *
        (Q r x * (((k : ℝ) - (h : ℝ)) * S (k : ℝ) h r x + x * SPrime (k : ℝ) h r x) -
          (2 * (k : ℝ) - 1) * x * (x - r) * S (k : ℝ) h r x) := by ring
    _ = _ := by rw [hid]; field_simp [hD]; ring

def parityPrimitive (k h : ℕ) (r x : ℝ) : ℝ :=
  (-1 : ℝ) ^ h *
    (risingProduct (k : ℝ) h / D (k : ℝ) h r / centeredScale k r *
      insidePrimitive k (projectiveMap r 1 x) - parityBoundary k h r x)

theorem parityPrimitive_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (parityPrimitive k h r)
      ((mean k h r - x) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x) x := by
  have hscale := ne_of_gt (centeredScale_pos (k := k) hrlo)
  have hD := ne_of_gt (D_pos hk (by omega : h ≤ k - 1) hrlo hrhi)
  have hd := (((insidePrimitive_projective_hasDerivAt (k := k) (by omega) hrlo hrhi x).const_mul
    (risingProduct (k : ℝ) h / D (k : ℝ) h r / centeredScale k r)).sub
      (parityBoundary_hasDerivAt hk hh hrlo hrhi x)).const_mul ((-1 : ℝ) ^ h)
  apply hd.congr_deriv
  have hs : (-1 : ℝ) ^ h * (-1 : ℝ) ^ h = 1 := by rw [← mul_pow]; norm_num
  have hc : risingProduct (k : ℝ) h / D (k : ℝ) h r / centeredScale k r *
      (centeredScale k r * ((1 - x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x)) =
        risingProduct (k : ℝ) h / D (k : ℝ) h r *
          ((1 - x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x) := by
    field_simp [hscale, hD]
    ring
  rw [hc]
  linear_combination
    -((x - mean k h r) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x) * hs

theorem parityPrimitive_zero {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) (r : ℝ) :
    parityPrimitive k h r 0 = 0 := by
  simp [parityPrimitive, parityBoundary, projectiveMap_zero, insidePrimitive, powerWeight,
    Nat.ne_of_gt (show 0 < k - h by omega)]

theorem innerMass_eq_parityPrimitive {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    innerMass k h r = parityPrimitive k h r (mean k h r) := by
  have hc : Continuous (fun x => (mean k h r - x) *
      powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x) :=
    (continuous_const.sub continuous_id).mul
      (powerWeight_continuous _ _ hrlo hrhi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => parityPrimitive_hasDerivAt hk hh hrlo hrhi x)
    (hc.intervalIntegrable 0 (mean k h r))
  simpa only [parityPrimitive_zero hk hh r, sub_zero] using hftc

/-- Exact finite-case obstruction formula, obtained directly from the
primitive and the proved outer normalization. It holds for both parities. -/
theorem obstruction_eq_parityPrimitive {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k h r = (-1 : ℝ) ^ h *
      (insidePrimitive k (projectiveMap r 1 (mean k h r)) / centeredBeta k -
        centeredScale k r * powerWeight (k - h) ((k : ℝ) - 1 / 2) r (mean k h r) *
          S (k : ℝ) h r (mean k h r) / (risingProduct (k : ℝ) h * centeredBeta k)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hD := ne_of_gt (D_pos hk (by omega : h ≤ k - 1) hrlo hrhi)
  have hscale := ne_of_gt (centeredScale_pos (k := k) hrlo)
  have hrise := ne_of_gt (risingProduct_pos hkpos h)
  have hB := ne_of_gt (centeredBeta_pos k)
  unfold obstruction
  rw [innerMass_eq_parityPrimitive hk hh hrlo hrhi,
    outerMass_eq_closed hk (by omega) hrlo hrhi]
  unfold parityPrimitive parityBoundary
  field_simp [hD, hscale, hrise, hB]
  ring

end

end BLN.Analytic
