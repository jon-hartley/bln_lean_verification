import BLN.ParityPrimitive
import BLN.SlopeDerivative

/-!
# Elementary radical formulas for the actual obstruction and slope

The formulas are derived from the proved parity primitive and actual
positive derivative ratio. They are valid throughout the parameter interval.
-/

namespace BLN.Analytic

noncomputable section

open BLN.MomentPolynomials BLN.Reference

def radicalB (k h : ℕ) (r : ℝ) : ℝ :=
  (2 * (1 - r) / Q r (mean k h r)) ^ (k - 1) *
    (mean k h r) ^ (k - h) * D (k : ℝ) h r / risingProduct (k : ℝ) h

def radicalC (k h : ℕ) (r : ℝ) : ℝ :=
  (1 + mean k h r) * referenceP k ((1 + mean k h r) ^ 2 / Q r (mean k h r)) -
    centeredScale k r * (mean k h r) ^ (k - h) * S (k : ℝ) h r (mean k h r) /
      (risingProduct (k : ℝ) h * (Q r (mean k h r)) ^ (k - 1))

theorem rpow_nat_sub_half {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    x ^ ((k : ℝ) - 1 / 2) = x ^ (k - 1) * Real.sqrt x := by
  have he : (k : ℝ) - 1 / 2 = ((k - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hk]
    norm_num
    ring
  rw [he, Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

theorem powerWeight_sub_half_integer {k : ℕ} (hk : 1 ≤ k) (a : ℕ)
    {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    powerWeight a ((k : ℝ) - 1 / 2) r x =
      x ^ a / ((Q r x) ^ (k - 1) * Real.sqrt (Q r x)) := by
  unfold powerWeight
  rw [Real.rpow_neg (Q_pos hrlo hrhi).le, rpow_nat_sub_half hk (Q_pos hrlo hrhi)]
  rfl

theorem projectiveMap_one_square {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    projectiveMap r 1 x ^ 2 = (1 + x) ^ 2 / Q r x := by
  unfold projectiveMap
  rw [div_pow, Real.sq_sqrt (Q_pos hrlo hrhi).le]
  congr 1
  ring

theorem insidePrimitive_eq_radical {k : ℕ} (hk : 0 < k) {r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    insidePrimitive k (projectiveMap r 1 x) =
      (1 + x) / Real.sqrt (Q r x) * referenceP k ((1 + x) ^ 2 / Q r x) -
        (-1 : ℝ) ^ (k - 1) * centeredBeta k / 2 := by
  rw [insidePrimitive_eq_referencePrimitive hk]
  simp only [referencePrimitive, one_pow, one_mul]
  rw [projectiveMap_one_square hrlo hrhi, referenceP_one hk,
    ← centeredBeta_eq_betaValue hk]
  unfold projectiveMap
  ring

/-- The exact half-integer radical formula, including its parity-dependent
constant before imposing the physical parity relation. -/
theorem obstruction_eq_radical_general {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k h r = -((-1 : ℝ) ^ h * (-1 : ℝ) ^ (k - 1)) / 2 +
      (-1 : ℝ) ^ h * radicalC k h r / (centeredBeta k * Real.sqrt (Q r (mean k h r))) := by
  have hB : centeredBeta k ≠ 0 := (centeredBeta_pos k).ne'
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hR : risingProduct (k : ℝ) h ≠ 0 := (risingProduct_pos hkpos h).ne'
  have hQ : Q r (mean k h r) ≠ 0 := (Q_pos hrlo hrhi).ne'
  have hsq : Real.sqrt (Q r (mean k h r)) ≠ 0 := (Real.sqrt_pos.2 (Q_pos hrlo hrhi)).ne'
  rw [obstruction_eq_parityPrimitive hk hh hrlo hrhi,
    insidePrimitive_eq_radical (by omega : 0 < k) hrlo hrhi,
    powerWeight_sub_half_integer (by omega : 1 ≤ k) (k - h) hrlo hrhi]
  unfold radicalC
  field_simp [hB, hR, hQ, hsq]
  ring

/-- Physical parity makes the radical formula's constant exactly one half. -/
theorem obstruction_eq_radical {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    (hpar : h % 2 = k % 2) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k h r = 1 / 2 + (-1 : ℝ) ^ h * radicalC k h r /
      (centeredBeta k * Real.sqrt (Q r (mean k h r))) := by
  have hsign : (-1 : ℝ) ^ h * (-1 : ℝ) ^ (k - 1) = -1 := by
    rw [← pow_add]
    exact (Nat.odd_iff.mpr (by omega : (h + (k - 1)) % 2 = 1)).neg_one_pow
  rw [obstruction_eq_radical_general hk hh hrlo hrhi, hsign]
  ring

theorem slope_eq_radical {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    slope k h r = radicalB k h r * Real.sqrt (2 * (1 - r)) /
      Real.sqrt (Q r (mean k h r)) := by
  have hbase : 0 < 2 * (1 - r) := by linarith
  have hQ : 0 < Q r (mean k h r) := Q_pos hrlo hrhi
  have hR : risingProduct (k : ℝ) h ≠ 0 :=
    (risingProduct_pos (by exact_mod_cast (show 0 < k by omega)) h).ne'
  have hs : Real.sqrt (Q r (mean k h r)) ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  unfold slope radicalB
  rw [rpow_nat_sub_half (by omega : 1 ≤ k) hbase,
    Real.rpow_neg hQ.le, rpow_nat_sub_half (by omega : 1 ≤ k) hQ, div_pow]
  field_simp [hR, hs, hQ.ne']
  ring

theorem radicalB_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 0 < radicalB k h r := by
  unfold radicalB
  exact div_pos
    (mul_pos (mul_pos (pow_pos (div_pos (by linarith) (Q_pos hrlo hrhi)) _)
      (pow_pos (mean_pos (by omega) hrlo hrhi) _)) (D_pos hk hh hrlo hrhi))
    (risingProduct_pos (by exact_mod_cast (show 0 < k by omega)) h)

theorem slope_centered_eq_one {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : slope k 0 r = 1 := by
  have hd := obstructionDerivative_pos (h := 0) hk (by omega) hrlo hrhi
  apply mul_right_cancel₀ hd.ne'
  simpa only [one_mul] using
    (obstructionDerivative_eq_slope_mul_centered (h := 0) hk (by omega) hrlo hrhi).symm


end

end BLN.Analytic
