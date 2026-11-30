import BLN.UniformRefinement.UniformGap
import BLN.UniformRefinement.LogComparison
import BLN.UniformRefinement.OddReference
import BLN.OddTangent

/-!
# Grouped small odd parameter estimates

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). Only three smaller-endpoint classes are used, with the
stronger centered lower bound at k = 9. No critical-root evaluations or
finite-certificate check functions occur in these proofs.
-/
namespace BLN.Analytic
noncomputable section
open Set

private theorem smallOdd_correction_le {k n : ℕ} (hn : 7 ≤ n) (hnk : n ≤ k) :
    109/(96*(k : ℝ)^2-109) ≤ 109/(96*(n : ℝ)^2-109) := by
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs := (sq_le_sq₀ hn0 hk0).2 hnkR
  have hs0 : (49 : ℝ) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-7)]
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

private theorem smallOdd_ratio_sq {k h n d : ℕ} (hk : 0 < k) (hdn : d ≤ n)
    (hn : 0 < n) (hnk : n ≤ k) (hs : h+d=k) :
    ((n : ℝ)-(d : ℝ))^2/(n : ℝ)^2 ≤ ((h : ℝ)/(k : ℝ))^2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdR : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hsR : (h : ℝ)+(d : ℝ)=k := by exact_mod_cast hs
  have he : ((n : ℝ)-(d : ℝ))/(n : ℝ) ≤ (h : ℝ)/(k : ℝ) := by
    apply (div_le_div_iff₀ hn0 hk0).2
    have hmul := mul_le_mul_of_nonneg_left hnkR hd0
    have heq : (h : ℝ)=(k : ℝ)-(d : ℝ) := by linarith
    rw [heq]
    nlinarith only [hmul]
  have hsq := (sq_le_sq₀ (div_nonneg (sub_nonneg.mpr hdR) hn0.le)
    (div_nonneg (Nat.cast_nonneg h) hk0.le)).2 he
  simpa only [div_pow] using hsq

/-- A single inequality packages each of the endpoint classes. -/
private theorem smallOdd_from_bounds {k h : ℕ} (hk : 7 ≤ k) (hh0 : 3 ≤ h)
    (hh : h ≤ k-2) {aMin HMax uMin C : ℝ}
    (ha : aMin < obstruction k 0 0) (hH : obstruction k h 0 < HMax)
    (hu : uMin ≤ ((h : ℝ)/(k : ℝ))^2)
    (hcor : 109/(96*(k : ℝ)^2-109) ≤ C)
    (hcoeff : 0 ≤ (11/20 : ℝ)*(9/20)-(11/20-aMin)/16)
    (hmargin : C < ((11/20 : ℝ)*(9/20)-(11/20-aMin)/16)*uMin-(HMax-aMin)) :
    oddTangent k h (1/(k : ℝ)) < 1 := by
  let t : ℝ := 1/(k : ℝ)
  let u : ℝ := ((h : ℝ)/(k : ℝ))^2
  let a := obstruction k 0 0
  let f := obstruction k 0 t
  let H := obstruction k h 0
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := one_div_pos.2 hk0
  have ht1 : t < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show 1 < k by omega))
  have htlo : -1 < t := by linarith
  have hu0 : 0 ≤ u := sq_nonneg _
  have haf : a ≤ f := (centered_obstruction_strictMono (k := k) (by omega)).monotoneOn
    ⟨by norm_num,by norm_num⟩ ⟨htlo,ht1⟩ ht0.le
  have hf : f < 11/20 := refined_f_seven hk
  have hgap : H-a < HMax-aMin := by linarith [hH,ha]
  have h0 := slope_at_zero_bound (by omega : 4 ≤ k) (by omega : 1 ≤ h) hh
  have ht := refined_slope_at_safe_six (by omega : 6 ≤ k) (by omega : 1 ≤ h) hh
  have hT0 := obstruction_centered_tangent (by omega : 4 ≤ k) (by omega : 1 ≤ h) hh
    (a := 0) (b := t) (by norm_num) ht1 ht0.le
  have hT : centeredTangent k h t ≤ H+slope k h 0*(f-a)+slope k h t*(1-f) := by
    unfold centeredTangent; linarith only [hT0]
  have hM := BLN.UniformRefinement.centered_margin (A := 1/16) (B := 11/20)
    (fMax := 11/20) (u := u) hu0 ha.le haf hf.le (by linarith) (by norm_num) (by norm_num)
    hgap (by dsimp only [u]; linarith [h0]) (by dsimp only [u, t]; linarith [ht]) hT
  have hM' := mul_le_mul_of_nonneg_left hu hcoeff
  have hs0 := (slope_pos (k := k) (h := h) (by omega) (by omega) htlo ht1).le
  have hs1 : slope k h t ≤ 1 := by
    change slope k h t ≤ 1-11*u/20 at ht
    linarith
  have hcor' := BLN.UniformRefinement.odd_correction (by exact_mod_cast (show 5 ≤ k by omega) : (5 : ℝ) ≤ k)
    hs0 hs1 (refined_slope_one_at_safe_lower (by omega : 5 ≤ k))
  have htransfer := oddTangent_le_centered_correction (by omega : 5 ≤ k) hh htlo ht1
  dsimp only [u, t, f, a, H] at *
  linarith only [hM,hM',hmargin,hcor,hcor',htransfer]

/-- The three endpoint classes exhaust all odd k = 7,...,13 with h > k/2. -/
theorem refined_small_odd_large_imbalance {k h : ℕ} (hk : 7 ≤ k) (hk13 : k ≤ 13)
    (hodd : k%2=1) (hh0 : 3 ≤ h) (hh : h ≤ k-2) (hp : h%2=1)
    (hm : k < 2*h) : oddTangent k h (1/(k : ℝ)) < 1 := by
  have hpar : h%2=k%2 := by omega
  have ha := refined_a_lower (by omega : 4 ≤ k)
  have hkR : (k : ℝ) ≤ 13 := by exact_mod_cast hk13
  have hz : Real.sqrt (k : ℝ) < 15/4 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have ha0 : 0 < obstruction k 0 0 := obstruction_pos (by omega) (by norm_num) (by norm_num)
  have ha20 : (1/20 : ℝ) < obstruction k 0 0 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 16*Real.sqrt (k : ℝ))).1 ha
    have hm := mul_lt_mul_of_pos_right hz ha0
    nlinarith only [h,hm]
  have hcor : 109/(96*(k : ℝ)^2-109) ≤ 109/4595 := by
    have hc := smallOdd_correction_le (n := 7) (by norm_num) hk
    norm_num at hc; exact hc
  let p : ℕ := (k-h)/2
  have hp123 : p=1 ∨ p=2 ∨ p=3 := by dsimp [p]; omega
  have hsum : h+2*p=k := by dsimp [p]; omega
  have hH := obstruction_at_zero_le_smaller_center (by omega : 2 ≤ k) hh hpar
  rcases hp123 with hp1|hp2|hp3
  · have hu := smallOdd_ratio_sq (k := k) (h := h) (n := 7) (d := 2) (by omega) (by norm_num)
      (by norm_num) hk (by omega)
    norm_num at hu
    apply smallOdd_from_bounds hk hh0 hh (aMin := 1/20) (HMax := 1/8)
      (uMin := 25/49) (C := 109/4595) ha20
      (obstruction_at_zero_lt_eighth (by omega) hh hpar) hu hcor <;> norm_num
  · have hdiff : k-h=4 := by omega
    rw [hdiff] at hH
    have hH4 := hH.trans_lt (refined_a_four (k := 4) (by norm_num))
    by_cases hk9 : k=9
    · have ha16 : (1/16 : ℝ) < obstruction k 0 0 := by
        rw [hk9] at ha ⊢
        norm_num at ha; exact ha
      have hcor9 : 109/(96*(k : ℝ)^2-109) ≤ 109/7667 := by rw [hk9]; norm_num
      have hu := smallOdd_ratio_sq (k := k) (h := h) (n := 9) (d := 4) (by omega)
        (by norm_num) (by norm_num) (by omega) (by omega)
      norm_num at hu
      apply smallOdd_from_bounds hk hh0 hh (aMin := 1/16) (HMax := 17/160)
        (uMin := 25/81) (C := 109/7667) ha16 hH4 hu hcor9 <;> norm_num
    · have hk11 : 11 ≤ k := by omega
      have hu := smallOdd_ratio_sq (k := k) (h := h) (n := 11) (d := 4) (by omega)
        (by norm_num) (by norm_num) hk11 (by omega)
      norm_num at hu
      apply smallOdd_from_bounds hk hh0 hh (aMin := 1/20) (HMax := 17/160)
        (uMin := 49/121) (C := 109/4595) ha20 hH4 hu hcor <;> norm_num
  · have hdiff : k-h=6 := by omega
    rw [hdiff] at hH
    have hH6 := hH.trans_lt refined_a_six
    have hu := smallOdd_ratio_sq (k := k) (h := h) (n := 13) (d := 6) (by omega)
      (by norm_num) (by norm_num) (by omega) (by omega)
    norm_num at hu
    apply smallOdd_from_bounds hk hh0 hh (aMin := 1/20) (HMax := 7/80)
      (uMin := 49/169) (C := 109/4595) ha20 hH6 hu hcor <;> norm_num

end
end BLN.Analytic
