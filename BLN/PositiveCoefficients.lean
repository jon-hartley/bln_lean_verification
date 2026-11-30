import BLN.MomentIdentities
import BLN.CoefficientDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Positive terminating moment-polynomial coefficients

The coefficients are defined by the exact hypergeometric coefficient
recurrence, avoiding any truncation convention for factorial quotients.
At an integral nonnegative degree they vanish beyond that degree.
-/

namespace BLN.PositiveCoefficients

noncomputable section

open Set Filter
open scoped BigOperators Topology

def coeff (k h : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => coeff k h j * (h - (j : ℝ)) * (h + (j : ℝ) + 1) /
      (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1))

def series (k h v : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, coeff k h j * v ^ j

def Phi (k : ℝ) (h : ℕ) (v : ℝ) : ℝ := series k (h : ℝ) v (h + 1)

theorem series_succ (k h v : ℝ) (n : ℕ) :
    series k h v (n + 1) = series k h v n + coeff k h n * v ^ n := by
  exact Finset.sum_range_succ _ n

theorem coeff_prev_cross (k h : ℝ) (j : ℕ) :
    (h + (j : ℝ)) * coeff k (h - 1) j =
      (h - (j : ℝ)) * coeff k h j := by
  induction j with
  | zero => simp only [coeff, Nat.cast_zero]; ring
  | succ j ih =>
      rw [coeff, coeff]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination
        ((h - (j : ℝ) - 1) * (h + (j : ℝ) + 1) /
          (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1))) * ih

theorem coeff_next_cross (k h : ℝ) (j : ℕ) :
    (h - (j : ℝ) + 1) * coeff k (h + 1) j =
      (h + (j : ℝ) + 1) * coeff k h j := by
  have hcross := coeff_prev_cross k (h + 1) j
  rw [show h + 1 - 1 = h by ring] at hcross
  linear_combination -hcross

theorem coeff_pos {k : ℝ} (h : ℕ) (hk : (h : ℝ) < k) :
    ∀ j : ℕ, j ≤ h → 0 < coeff k (h : ℝ) j := by
  intro j
  induction j with
  | zero => intro _; norm_num [coeff]
  | succ j ih =>
      intro hj
      have hjr : (j : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hj
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have hprev : 0 < coeff k (h : ℝ) j := ih (by omega)
      rw [coeff]
      exact div_pos
        (mul_pos (mul_pos hprev (by linarith)) (by linarith))
        (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

theorem coeff_zero_of_lt (k : ℝ) (h : ℕ) :
    ∀ j : ℕ, h < j → coeff k (h : ℝ) j = 0 := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
      intro hj
      by_cases heq : h = j
      · subst h
        simp only [coeff, sub_self, mul_zero, zero_mul, zero_div]
      · rw [coeff, ih (by omega)]
        simp only [zero_mul, zero_div]

theorem coeff_prev_ratio (k h : ℝ) (j : ℕ) (hden : h + (j : ℝ) ≠ 0) :
    coeff k (h - 1) j = coeff k h j * (h - (j : ℝ)) / (h + (j : ℝ)) := by
  apply (eq_div_iff hden).2
  have h := coeff_prev_cross k h j
  nlinarith

/-- The coefficient identity behind the normalized mean deficit. -/
theorem coeff_deficit (k h : ℝ) (j : ℕ) (hk : k - (j : ℝ) - 1 ≠ 0) :
    coeff k h (j + 1) - coeff k (h - 1) (j + 1) =
      coeff k h j * (h - (j : ℝ)) / (k - (j : ℝ) - 1) := by
  have hcross := coeff_prev_cross k h j
  have hnum : coeff k h j * (h - (j : ℝ)) * (h + (j : ℝ) + 1) -
      coeff k (h - 1) j * (h - 1 - (j : ℝ)) * (h - 1 + (j : ℝ) + 1) =
      2 * ((j : ℝ) + 1) * coeff k h j * (h - (j : ℝ)) := by
    linear_combination -(h - (j : ℝ) - 1) * hcross
  rw [coeff, coeff, ← sub_div, hnum]
  have hj : (j : ℝ) + 1 ≠ 0 := by
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  field_simp [hk, hj]
  ring

/-- The exact contiguous relation for every positive-degree coefficient.
Its proof uses cross-multiplication identities and has no exceptional
cases at the terminating top coefficient. -/
theorem coeff_contiguous (k h : ℝ) (j : ℕ) (hk : k - (j : ℝ) - 1 ≠ 0) :
    (k - h - 1) * coeff k (h + 1) (j + 1) =
      (k + h) * coeff k (h - 1) (j + 1) -
        (2 * h + 1) * coeff k h (j + 1) + (2 * h + 1) * coeff k h j := by
  have hp := coeff_prev_cross k h j
  have hn := coeff_next_cross k h j
  have hnum : (k - h - 1) * coeff k (h + 1) j *
      (h + 1 - (j : ℝ)) * (h + 1 + (j : ℝ) + 1) =
      (k + h) * coeff k (h - 1) j * (h - 1 - (j : ℝ)) *
        (h - 1 + (j : ℝ) + 1) -
      (2 * h + 1) * coeff k h j * (h - (j : ℝ)) * (h + (j : ℝ) + 1) +
      (2 * h + 1) * coeff k h j * (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1)) := by
    linear_combination
      (k - h - 1) * (h + (j : ℝ) + 2) * hn -
        (k + h) * (h - (j : ℝ) - 1) * hp
  have hj : (j : ℝ) + 1 ≠ 0 := by
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  calc
    (k - h - 1) * coeff k (h + 1) (j + 1) =
        ((k - h - 1) * coeff k (h + 1) j *
          (h + 1 - (j : ℝ)) * (h + 1 + (j : ℝ) + 1)) /
          (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1)) := by rw [coeff]; ring
    _ = ((k + h) * coeff k (h - 1) j * (h - 1 - (j : ℝ)) *
          (h - 1 + (j : ℝ) + 1) -
        (2 * h + 1) * coeff k h j * (h - (j : ℝ)) * (h + (j : ℝ) + 1) +
        (2 * h + 1) * coeff k h j *
          (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1))) /
          (2 * ((j : ℝ) + 1) * (k - (j : ℝ) - 1)) := by rw [hnum]
    _ = _ := by
      rw [coeff, coeff]
      field_simp [hk, hj]
      ring

theorem series_stable (k v : ℝ) (h : ℕ) :
    ∀ n : ℕ, h + 1 ≤ n → series k (h : ℝ) v n = Phi k h v := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      by_cases heq : n = h
      · subst n
        rfl
      · have hlt : h < n := by omega
        rw [series_succ, ih (by omega), coeff_zero_of_lt k h n hlt]
        simp only [zero_mul, add_zero]

/-- Finite contiguous relation before using termination of the series. -/
theorem series_contiguous (k h v : ℝ) : ∀ n : ℕ,
    (∀ j < n, k - (j : ℝ) - 1 ≠ 0) →
    (k - h - 1) * series k (h + 1) v (n + 1) =
      (k + h) * series k (h - 1) v (n + 1) -
        (2 * h + 1) * series k h v (n + 1) +
          (2 * h + 1) * v * series k h v n := by
  intro n
  induction n with
  | zero =>
      intro _
      norm_num [series, coeff]
      ring
  | succ n ih =>
      intro hk
      have hi := ih (fun j hj => hk j (by omega))
      have hc := coeff_contiguous k h n (hk n (by omega))
      have s0 := series_succ k (h + 1) v (n + 1)
      have s1 := series_succ k (h - 1) v (n + 1)
      have s2 := series_succ k h v (n + 1)
      have s3 := series_succ k h v n
      simp only [pow_succ] at s0 s1 s2
      linear_combination hi + (v ^ n * v) * hc +
        (k - h - 1) * s0 - (k + h) * s1 +
        (2 * h + 1) * s2 - (2 * h + 1) * v * s3

/-- The finite positive polynomial satisfies exactly the moment-polynomial
three-term recurrence after normalization. -/
theorem Phi_recurrence (k v : ℝ) {h : ℕ}
    (hh : 1 ≤ h) (hk : (h : ℝ) + 1 < k) :
    (k - (h : ℝ) - 1) * Phi k (h + 1) v =
      (k + (h : ℝ)) * Phi k (h - 1) v -
        (2 * (h : ℝ) + 1) * (1 - v) * Phi k h v := by
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub hh]
    norm_num
  have hs := series_contiguous k (h : ℝ) v (h + 1) (by
    intro j hj
    have hjr : (j : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show j ≤ h by omega)
    linarith)
  have hnew : series k ((h : ℝ) + 1) v (h + 1 + 1) = Phi k (h + 1) v := by
    simp only [Phi, Nat.cast_add, Nat.cast_one]
  have hprev : series k ((h : ℝ) - 1) v (h + 1 + 1) = Phi k (h - 1) v := by
    rw [← hcast]
    exact series_stable k v (h - 1) (h + 1 + 1) (by omega)
  have hcur : series k (h : ℝ) v (h + 1 + 1) = Phi k h v :=
    series_stable k v h (h + 1 + 1) (by omega)
  rw [hnew, hprev, hcur] at hs
  change (k - (h : ℝ) - 1) * Phi k (h + 1) v =
      (k + (h : ℝ)) * Phi k (h - 1) v -
        (2 * (h : ℝ) + 1) * Phi k h v + (2 * (h : ℝ) + 1) * v * Phi k h v at hs
  nlinarith only [hs]

theorem Phi_zero (k v : ℝ) : Phi k 0 v = 1 := by
  norm_num [Phi, series, coeff]

theorem Phi_one_mul (k v : ℝ) (hk : 1 < k) :
    (k - 1) * Phi k 1 v = k - 1 + v := by
  norm_num [Phi, series, Finset.sum_range_succ, coeff]
  field_simp [ne_of_gt (sub_pos.mpr hk)]
  ring

open MomentPolynomials

/-- Exact positive-coefficient representation of the recursively defined
moment polynomial. The restriction on `k` keeps the terminating coefficients
away from their denominator poles. -/
theorem D_eq_fallingProduct_mul_Phi (k v : ℝ) : ∀ h : ℕ, (h : ℝ) < k →
    D k h (1 - v) = fallingProduct k h * Phi k h v := by
  intro h
  induction h using Nat.twoStepInduction with
  | zero =>
      intro _
      rw [D, fallingProduct, Phi_zero, mul_one]
  | one =>
      intro hk
      norm_num only [Nat.cast_one] at hk
      rw [D, fallingProduct, fallingProduct]
      norm_num only [Nat.cast_zero, zero_add, mul_one]
      rw [Phi_one_mul k v hk]
      ring
  | more h ih ih1 =>
      intro hk
      have hhk : (h : ℝ) + 2 < k := by simpa only [Nat.cast_add, Nat.cast_ofNat] using hk
      have hp := Phi_recurrence k v (h := h + 1) (by omega) (by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith)
      have hd0 := ih (by linarith)
      have hd1 := ih1 (by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith)
      rw [show h + 1 - 1 = h by omega] at hp
      rw [D, hd0, hd1]
      simp only [fallingProduct, Nat.cast_add, Nat.cast_one] at hp ⊢
      linear_combination -((k - ((h : ℝ) + 1)) * fallingProduct k h) * hp

theorem Phi_pos {k v : ℝ} {h : ℕ} (hk : (h : ℝ) < k) (hv : 0 < v) :
    0 < Phi k h v := by
  unfold Phi series
  apply Finset.sum_pos
  · intro j hj
    exact mul_pos (coeff_pos h hk j (by have := Finset.mem_range.mp hj; omega))
      (pow_pos hv j)
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

theorem Phi_eq_powerSum (k v : ℝ) (h : ℕ) :
    Phi k h v = CoefficientRatio.powerSum (Finset.range (h + 1))
      (coeff k (h : ℝ)) (fun j => (j : ℝ)) v := by
  simp only [Phi, series, CoefficientRatio.powerSum, CoefficientRatio.powerTerm,
    Real.rpow_natCast]

def meanCoefficient (h : ℝ) (j : ℕ) : ℝ :=
  (h - (j : ℝ)) / (h + (j : ℝ))

def deficitCoefficient (k h : ℝ) (j : ℕ) : ℝ :=
  (h - (j : ℝ)) / (k - (j : ℝ) - 1)

theorem Phi_prev_eq_powerNumerator (k v : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    Phi k (h - 1) v = CoefficientRatio.powerNumerator (Finset.range (h + 1))
      (coeff k (h : ℝ)) (fun j => (j : ℝ)) (meanCoefficient (h : ℝ)) v := by
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub hh]
    norm_num
  rw [← series_stable k v (h - 1) (h + 1) (by omega)]
  unfold series CoefficientRatio.powerNumerator CoefficientRatio.powerTerm meanCoefficient
  simp only [Real.rpow_natCast, hcast]
  apply Finset.sum_congr rfl
  intro j _
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [coeff_prev_ratio k (h : ℝ) j (by linarith)]
  ring

theorem Phi_mean_ratio_eq_powerRatio (k v : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    Phi k (h - 1) v / Phi k h v =
      CoefficientRatio.powerRatio (Finset.range (h + 1)) (coeff k (h : ℝ))
        (fun j => (j : ℝ)) (meanCoefficient (h : ℝ)) v := by
  rw [Phi_prev_eq_powerNumerator k v hh, Phi_eq_powerSum]
  rfl

/-- The actual improper-integral mean is the quotient of two finite
positive-coefficient polynomials. -/
theorem mean_eq_Phi_ratio {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    Analytic.mean k h r = Phi (k : ℝ) (h - 1) (1 - r) / Phi (k : ℝ) h (1 - r) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [Analytic.mean_eq_polynomialMean hk hh hrlo hrhi]
  unfold polynomialMean
  have hsmall : (n : ℝ) < (k : ℝ) := by exact_mod_cast (show n < k by omega)
  have hbig : ((n + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show n + 1 < k by omega)
  have hd0 := D_eq_fallingProduct_mul_Phi (k : ℝ) (1 - r) n hsmall
  have hd1 := D_eq_fallingProduct_mul_Phi (k : ℝ) (1 - r) (n + 1) hbig
  rw [show 1 - (1 - r) = r by ring] at hd0 hd1
  rw [hd0, hd1, fallingProduct]
  have hf : fallingProduct (k : ℝ) n ≠ 0 :=
    ne_of_gt (Analytic.fallingProduct_pos (by omega : n < k))
  have hkne : (k : ℝ) - ((n : ℝ) + 1) ≠ 0 := by
    have hn : (n : ℝ) + 1 < (k : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hbig
    linarith
  have hp : Phi (k : ℝ) (n + 1) (1 - r) ≠ 0 :=
    ne_of_gt (Phi_pos hbig (by linarith))
  field_simp [hf, hkne, hp]
  ring

theorem series_deficit (k h v : ℝ) : ∀ n : ℕ,
    (∀ j < n, k - (j : ℝ) - 1 ≠ 0) →
    series k h v (n + 1) - series k (h - 1) v (n + 1) =
      v * ∑ j ∈ Finset.range n,
        coeff k h j * v ^ j * deficitCoefficient k h j := by
  intro n
  induction n with
  | zero => intro _; norm_num [series, coeff]
  | succ n ih =>
      intro hk
      have hi := ih (fun j hj => hk j (by omega))
      have hc := coeff_deficit k h n (hk n (by omega))
      have s0 := series_succ k h v (n + 1)
      have s1 := series_succ k (h - 1) v (n + 1)
      have s2 := Finset.sum_range_succ
        (fun j => coeff k h j * v ^ j * deficitCoefficient k h j) n
      simp only [pow_succ] at s0 s1
      dsimp only [deficitCoefficient] at hi s2 ⊢
      linear_combination hi + (v ^ n * v) * hc + s0 - s1 - v * s2

theorem Phi_deficit_eq_powerNumerator {k v : ℝ} {h : ℕ}
    (hh : 1 ≤ h) (hk : (h : ℝ) < k - 1) :
    Phi k h v - Phi k (h - 1) v =
      v * CoefficientRatio.powerNumerator (Finset.range (h + 1))
        (coeff k (h : ℝ)) (fun j => (j : ℝ)) (deficitCoefficient k (h : ℝ)) v := by
  have hs := series_deficit k (h : ℝ) v (h + 1) (by
    intro j hj
    have hjr : (j : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show j ≤ h by omega)
    linarith)
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub hh]
    norm_num
  have hprev : series k ((h : ℝ) - 1) v (h + 1 + 1) = Phi k (h - 1) v := by
    rw [← hcast]
    exact series_stable k v (h - 1) (h + 1 + 1) (by omega)
  rw [series_stable k v h (h + 1 + 1) (by omega), hprev] at hs
  simpa only [CoefficientRatio.powerNumerator, CoefficientRatio.powerTerm,
    Real.rpow_natCast] using hs

theorem Phi_deficit_ratio_eq_powerRatio {k v : ℝ} {h : ℕ}
    (hh : 1 ≤ h) (hk : (h : ℝ) < k - 1) (hv : 0 < v) :
    (1 - Phi k (h - 1) v / Phi k h v) / v =
      CoefficientRatio.powerRatio (Finset.range (h + 1)) (coeff k (h : ℝ))
        (fun j => (j : ℝ)) (deficitCoefficient k (h : ℝ)) v := by
  have hp := Phi_pos (by linarith : (h : ℝ) < k) hv
  have hs := Phi_deficit_eq_powerNumerator (v := v) hh hk
  unfold CoefficientRatio.powerRatio
  rw [← Phi_eq_powerSum]
  field_simp [ne_of_gt hp, ne_of_gt hv]
  linear_combination (Phi k h v) * hs

theorem meanCoefficient_order {h : ℝ} (hh : 0 < h) (i j : ℕ) :
    ((i : ℝ) - (j : ℝ)) * (meanCoefficient h i - meanCoefficient h j) ≤ 0 := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hc := CoefficientRatio.mean_coefficient_ratio_lt hh (Nat.cast_nonneg i)
      (by exact_mod_cast hij : (i : ℝ) < (j : ℝ))
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hij.le)) (sub_nonneg.mpr hc.le)
  · subst j; simp
  · have hc := CoefficientRatio.mean_coefficient_ratio_lt hh (Nat.cast_nonneg j)
      (by exact_mod_cast hij : (j : ℝ) < (i : ℝ))
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (by exact_mod_cast hij.le)) (sub_nonpos.mpr hc.le)

theorem deficitCoefficient_order {k h : ℝ} (hk : h < k - 1)
    {i j : ℕ} (hi : (i : ℝ) ≤ h) (hj : (j : ℝ) ≤ h) :
    ((i : ℝ) - (j : ℝ)) *
      (deficitCoefficient k h i - deficitCoefficient k h j) ≤ 0 := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hc := CoefficientRatio.deficit_coefficient_ratio_lt hk
      (by exact_mod_cast hij : (i : ℝ) < (j : ℝ)) hj
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hij.le)) (sub_nonneg.mpr hc.le)
  · subst j; simp
  · have hc := CoefficientRatio.deficit_coefficient_ratio_lt hk
      (by exact_mod_cast hij : (j : ℝ) < (i : ℝ)) hi
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (by exact_mod_cast hij.le)) (sub_nonpos.mpr hc.le)

theorem deficitCoefficient_le_first {k h : ℝ} (hk : h < k - 1)
    {j : ℕ} (hj : (j : ℝ) ≤ h) : deficitCoefficient k h j ≤ h / (k - 1) := by
  by_cases hj0 : j = 0
  · subst j; simp [deficitCoefficient]
  · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj0)
    have hc := CoefficientRatio.deficit_coefficient_ratio_lt hk hjpos hj
    simpa only [sub_zero] using hc.le

theorem mean_eq_powerRatio {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    Analytic.mean k h r = CoefficientRatio.powerRatio (Finset.range (h + 1))
      (coeff (k : ℝ) (h : ℝ)) (fun j => (j : ℝ)) (meanCoefficient (h : ℝ)) (1 - r) := by
  rw [mean_eq_Phi_ratio hk hh0 hh hrlo hrhi, Phi_mean_ratio_eq_powerRatio _ _ hh0]

theorem mean_deficit_eq_powerRatio {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h < k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - Analytic.mean k h r) / (1 - r) =
      CoefficientRatio.powerRatio (Finset.range (h + 1)) (coeff (k : ℝ) (h : ℝ))
        (fun j => (j : ℝ)) (deficitCoefficient (k : ℝ) (h : ℝ)) (1 - r) := by
  have hkr : (h : ℝ) < (k : ℝ) - 1 := by
    have hh' : h + 1 < k := by omega
    have hhR : (h : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hh'
    linarith
  rw [mean_eq_Phi_ratio hk hh0 hh.le hrlo hrhi]
  exact Phi_deficit_ratio_eq_powerRatio hh0 hkr (by linarith)

/-- Strict positivity of the derivative of the actual moment mean. -/
theorem mean_deriv_pos {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    0 < deriv (Analytic.mean k h) r := by
  let s := Finset.range (h + 1)
  let a := coeff (k : ℝ) (h : ℝ)
  let e := fun j : ℕ => (j : ℝ)
  let c := meanCoefficient (h : ℝ)
  let R := CoefficientRatio.powerRatio s a e c
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hhr : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hkr : (h : ℝ) < (k : ℝ) := by exact_mod_cast (show h < k by omega)
  have ha : ∀ j ∈ s, 0 < a j := by
    intro j hj
    exact coeff_pos h hkr j (by have := Finset.mem_range.mp hj; omega)
  have hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0 := by
    intro i _ j _
    exact meanCoefficient_order hhr i j
  have hstrict : ∃ i ∈ s, ∃ j ∈ s, (e i - e j) * (c i - c j) < 0 := by
    refine ⟨0, Finset.mem_range.mpr (by omega), 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hc := CoefficientRatio.mean_coefficient_ratio_lt hhr (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1)
    dsimp only [e, c, meanCoefficient]
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_sub, neg_mul, one_mul]
    linarith
  have hv : 0 < 1 - r := by linarith
  have hneg : deriv R (1 - r) < 0 :=
    CoefficientRatio.deriv_powerRatio_neg s a e c hs ha hec hstrict hv
  have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
  have hd := (CoefficientRatio.powerRatio_hasDerivAt_deriv s a e c hs ha hv).comp r hlin
  have heq : Analytic.mean k h =ᶠ[𝓝 r] (fun t => R (1 - t)) := by
    filter_upwards [Ioo_mem_nhds hrlo hrhi] with t ht
    exact mean_eq_powerRatio hk hh0 hh ht.1 ht.2
  have hm := hd.congr_of_eventuallyEq heq
  have hdval : deriv (Analytic.mean k h) r = -deriv R (1 - r) := by
    simpa only [mul_neg_one] using hm.deriv
  rw [hdval]
  linarith

/-- The mean deficit has the coefficientwise upper bound from its
constant coefficient, for every parameter in the full open interval. -/
theorem mean_deficit_upper {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h < k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - Analytic.mean k h r) / (1 - r) ≤ (h : ℝ) / ((k : ℝ) - 1) := by
  let s := Finset.range (h + 1)
  let a := coeff (k : ℝ) (h : ℝ)
  let e := fun j : ℕ => (j : ℝ)
  let c := deficitCoefficient (k : ℝ) (h : ℝ)
  have hkr : (h : ℝ) < (k : ℝ) - 1 := by
    have h : (h : ℝ) + 1 < (k : ℝ) := by exact_mod_cast (show h + 1 < k by omega)
    linarith
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have ha : ∀ j ∈ s, 0 < a j := by
    intro j hj
    exact coeff_pos h (by linarith) j (by have := Finset.mem_range.mp hj; omega)
  have hv : 0 < 1 - r := by linarith
  have hp := CoefficientRatio.powerSum_pos s a e hs ha hv
  rw [mean_deficit_eq_powerRatio hk hh0 hh hrlo hrhi]
  change CoefficientRatio.powerNumerator s a e c (1 - r) /
      CoefficientRatio.powerSum s a e (1 - r) ≤ (h : ℝ) / ((k : ℝ) - 1)
  apply (div_le_iff₀ hp).2
  unfold CoefficientRatio.powerNumerator CoefficientRatio.powerSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjr : (j : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (show j ≤ h by have := Finset.mem_range.mp hj; omega)
  have hw : 0 ≤ CoefficientRatio.powerTerm (a j) (e j) (1 - r) :=
    (mul_pos (ha j hj) (Real.rpow_pos_of_pos hv _)).le
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (deficitCoefficient_le_first hkr hjr) hw

/-- The differential bound on the actual mean follows from the decreasing
coefficient ratios of the normalized deficit. -/
theorem mean_deficit_deriv_bound {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h < k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    (1 - r) * deriv (Analytic.mean k h) r ≤ 1 - Analytic.mean k h r := by
  let s := Finset.range (h + 1)
  let a := coeff (k : ℝ) (h : ℝ)
  let e := fun j : ℕ => (j : ℝ)
  let c := deficitCoefficient (k : ℝ) (h : ℝ)
  let R := CoefficientRatio.powerRatio s a e c
  let F := fun t : ℝ => (1 - Analytic.mean k h t) / (1 - t)
  have hkr : (h : ℝ) < (k : ℝ) - 1 := by
    have h : (h : ℝ) + 1 < (k : ℝ) := by exact_mod_cast (show h + 1 < k by omega)
    linarith
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have ha : ∀ j ∈ s, 0 < a j := by
    intro j hj
    exact coeff_pos h (by linarith) j (by have := Finset.mem_range.mp hj; omega)
  have hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0 := by
    intro i hi j hj
    exact deficitCoefficient_order hkr
      (by exact_mod_cast (show i ≤ h by have := Finset.mem_range.mp hi; omega))
      (by exact_mod_cast (show j ≤ h by have := Finset.mem_range.mp hj; omega))
  have hv : 0 < 1 - r := by linarith
  have hnonpos : deriv R (1 - r) ≤ 0 :=
    CoefficientRatio.deriv_powerRatio_nonpos s a e c hs ha hec hv
  have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
  have hd := (CoefficientRatio.powerRatio_hasDerivAt_deriv s a e c hs ha hv).comp r hlin
  have heq : F =ᶠ[𝓝 r] (fun t => R (1 - t)) := by
    filter_upwards [Ioo_mem_nhds hrlo hrhi] with t ht
    exact mean_deficit_eq_powerRatio hk hh0 hh ht.1 ht.2
  have hdF := hd.congr_of_eventuallyEq heq
  have hFnonneg : 0 ≤ deriv F r := by
    rw [hdF.deriv]
    simpa only [mul_neg_one] using neg_nonneg.mpr hnonpos
  have hdmean := (Analytic.mean_hasDerivAt hk hh.le hrlo hrhi).differentiableAt.hasDerivAt
  have hquot := ((hasDerivAt_const r (1 : ℝ)).sub hdmean).div hlin (ne_of_gt hv)
  change HasDerivAt F _ r at hquot
  rw [hquot.deriv] at hFnonneg
  have hmul := mul_nonneg hFnonneg (sq_nonneg (1 - r))
  rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hv))] at hmul
  nlinarith only [hmul]

theorem mean_strictMonoOn {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) : StrictMonoOn (Analytic.mean k h) (Ioo (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
  · intro r hr
    exact (Analytic.mean_hasDerivAt hk hh hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    exact mean_deriv_pos hk hh0 hh (interior_subset hr).1 (interior_subset hr).2

theorem mean_lt_one {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    Analytic.mean k h r < 1 := by
  have hslo : -1 < (r + 1) / 2 := by linarith
  have hshi : (r + 1) / 2 < 1 := by linarith
  exact (mean_strictMonoOn hk hh0 hh ⟨hrlo, hrhi⟩ ⟨hslo, hshi⟩ (by linarith)).trans_le
    (Analytic.mean_le_one (by omega) hh hslo hshi)

theorem ascendingProduct_pos {k : ℝ} (hk : 0 < k) (h : ℕ) :
    0 < ascendingProduct k h := by
  induction h with
  | zero => norm_num [ascendingProduct]
  | succ h ih =>
      rw [ascendingProduct]
      have hh0 : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
      exact mul_pos (by linarith) ih

theorem Phi_mean_ratio_at_two {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) :
    Phi (k : ℝ) (h - 1) 2 / Phi (k : ℝ) h 2 =
      ((k : ℝ) - (h : ℝ)) / ((k : ℝ) + (h : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hsmall : (n : ℝ) < (k : ℝ) := by exact_mod_cast (show n < k by omega)
  have hbig : ((n + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show n + 1 < k by omega)
  have h0 := D_eq_fallingProduct_mul_Phi (k : ℝ) 2 n hsmall
  have h1 := D_eq_fallingProduct_mul_Phi (k : ℝ) 2 (n + 1) hbig
  norm_num only [show (1 : ℝ) - 2 = -1 by norm_num] at h0 h1
  rw [D_at_neg_one] at h0 h1
  rw [fallingProduct, ascendingProduct] at h1
  have hf : fallingProduct (k : ℝ) n ≠ 0 :=
    ne_of_gt (Analytic.fallingProduct_pos (by omega : n < k))
  have hp : Phi (k : ℝ) (n + 1) 2 ≠ 0 := ne_of_gt (Phi_pos hbig (by norm_num))
  have hden : (k : ℝ) + ((n : ℝ) + 1) ≠ 0 := by
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  simp only [Nat.cast_succ, Nat.succ_sub_one]
  apply (div_eq_div_iff hp hden).2
  apply mul_left_cancel₀ hf
  linear_combination h1 - ((k : ℝ) + ((n : ℝ) + 1)) * h0

/-- The endpoint lower bound for the actual mean, obtained from its
finite positive-coefficient quotient. -/
theorem mean_lower_bound {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    ((k : ℝ) - (h : ℝ)) / ((k : ℝ) + (h : ℝ)) ≤ Analytic.mean k h r := by
  let s := Finset.range (h + 1)
  let a := coeff (k : ℝ) (h : ℝ)
  let e := fun j : ℕ => (j : ℝ)
  let c := meanCoefficient (h : ℝ)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hhr : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hkr : (h : ℝ) < (k : ℝ) := by exact_mod_cast (show h < k by omega)
  have ha : ∀ j ∈ s, 0 < a j := by
    intro j hj
    exact coeff_pos h hkr j (by have := Finset.mem_range.mp hj; omega)
  have hec : ∀ i ∈ s, ∀ j ∈ s, (e i - e j) * (c i - c j) ≤ 0 := by
    intro i _ j _
    exact meanCoefficient_order hhr i j
  have hanti := CoefficientRatio.powerRatio_antitone s a e c hs ha hec
  have hl := hanti (show 1 - r ∈ Ioi (0 : ℝ) by change 0 < 1 - r; linarith)
    (show (2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num) (by linarith : 1 - r ≤ 2)
  rw [← mean_eq_powerRatio hk hh0 hh hrlo hrhi] at hl
  change CoefficientRatio.powerRatio (Finset.range (h + 1)) (coeff (k : ℝ) (h : ℝ))
    (fun j => (j : ℝ)) (meanCoefficient (h : ℝ)) 2 ≤ Analytic.mean k h r at hl
  rw [← Phi_mean_ratio_eq_powerRatio _ _ hh0, Phi_mean_ratio_at_two hk hh0 hh] at hl
  exact hl

theorem one_le_k_sub_one_mul_mean {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h < k - 1) {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    1 ≤ ((k : ℝ) - 1) * Analytic.mean k h r := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    linarith
  have hden : 0 < (k : ℝ) + (h : ℝ) := by
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hhr : (h : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show h + 2 ≤ k by omega)
  have hfrac : 1 / ((k : ℝ) - 1) ≤
      ((k : ℝ) - (h : ℝ)) / ((k : ℝ) + (h : ℝ)) := by
    apply (div_le_div_iff₀ hk1 hden).2
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonneg hk0 (show 0 ≤ (k : ℝ) - (h : ℝ) - 2 by linarith)]
  have hbound := hfrac.trans (mean_lower_bound hk hh0 hh.le hrlo hrhi)
  have hmul := (div_le_iff₀ hk1).1 hbound
  nlinarith only [hmul]

end

end BLN.PositiveCoefficients
