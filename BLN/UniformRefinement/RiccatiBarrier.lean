import BLN.UniformRefinement.InitialGap
import BLN.MomentIdentities
import Mathlib.Tactic

/-!
# A polynomial integrating factor for the negative-parameter Riccati bound

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). No new hypothesis about the actual mean is introduced.
This replaces the square-root barrier and its singular-endpoint argument.
The weighted polynomial is defined even at r = -1; its value there is zero.
- Correctness of the scalar identities is independently checked by SymPy.
- Lean elaboration and kernel checking still require the pinned toolchain.
-/
namespace BLN.UniformRefinement
noncomputable section
open Set

/-- Homogeneous quadratic obtained by clearing the mean denominator. -/
def barrierPoly (k h r A E : ℝ) : ℝ :=
  (k-1/2)*(A^2-E^2)-h*(A^2-2*r*A*E+E^2)

def barrierPolyDerivative (k h r A E A' E' : ℝ) : ℝ :=
  (2*(k-1/2-h)*A+2*h*r*E)*A' +
    (2*h*r*A-2*(k-1/2+h)*E)*E' + 2*h*A*E

/-- Exact cancellation using the two first-order moment recurrences. -/
theorem barrier_transport {k h r A E A' E' : ℝ}
    (hA : (1-r^2)*A' = (k+h)*E-(k+h*r)*A)
    (hE : (1-r^2)*E' = (k-h)*A+(h*r-k)*E) :
    (1-r^2)*barrierPolyDerivative k h r A E A' E' =
      -2*k*barrierPoly k h r A E + h*r*(A^2-2*r*A*E+E^2) := by
  unfold barrierPolyDerivative barrierPoly
  linear_combination (2*(k-1/2-h)*A+2*h*r*E)*hA +
    (2*h*r*A-2*(k-1/2+h)*E)*hE

theorem barrier_hasDerivAt {k h r : ℝ} {A E : ℝ → ℝ} {A' E' : ℝ}
    (hA : HasDerivAt A A' r) (hE : HasDerivAt E E' r) :
    HasDerivAt (fun t => barrierPoly k h t (A t) (E t))
      (barrierPolyDerivative k h r (A r) (E r) A' E') r := by
  have h1 := ((hA.pow 2).sub (hE.pow 2)).const_mul (k-1/2)
  have h2 := (((hasDerivAt_id r).mul hA).mul hE).const_mul 2
  have h3 := (((hA.pow 2).sub h2).add (hE.pow 2)).const_mul h
  convert h1.sub h3 using 1
  · ext t; simp only [barrierPoly, id_eq]; ring
  · simp only [barrierPolyDerivative, id_eq, pow_one, Nat.cast_ofNat]; ring

/-- The positive integrating factor is a natural power, not an rpow;
its value at the left endpoint is exactly zero. -/
def barrierScale (k : ℕ) (r : ℝ) : ℝ := ((1+r)/(1-r))^k

def barrierScaleDerivative (k : ℕ) (r : ℝ) : ℝ :=
  (k : ℝ)*((1+r)/(1-r))^(k-1)*(2/(1-r)^2)

theorem barrierScale_hasDerivAt (k : ℕ) (r : ℝ) (hr : r ≠ 1) :
    HasDerivAt (barrierScale k) (barrierScaleDerivative k r) r := by
  have hv : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hd : HasDerivAt (fun t : ℝ => (1+t)/(1-t)) (2/(1-r)^2) r := by
    have hdiv := ((hasDerivAt_id r).const_add 1).div
      ((hasDerivAt_id r).const_sub 1) (by simpa only [id_eq] using hv)
    simp only [id_eq] at hdiv
    convert hdiv using 1
    field_simp
    ring
  exact (hd.pow k).congr_deriv (by unfold barrierScaleDerivative; ring)

theorem barrierScale_transport {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≠ 1) :
    (1-r^2)*barrierScaleDerivative k r = 2*(k : ℝ)*barrierScale k r := by
  have hv : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  unfold barrierScaleDerivative barrierScale
  have hpow : ((1+r)/(1-r))^k = ((1+r)/(1-r))^(k-1)*((1+r)/(1-r)) := by
    calc
      _ = ((1+r)/(1-r))^((k-1)+1) := by rw [show k-1+1=k by omega]
      _ = _ := pow_succ _ _
  rw [hpow]
  field_simp [hv]
  ring

/-- The scalar deficit consequence needs no radicals or root comparison.
Its key identity is the nonnegative square on the right. -/
theorem deficit_of_barrier {k h r m : ℝ}
    (hk : 0 < k-1/2-h) (hh : 0 ≤ h) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hrlo : -1 < r) (hrhi : r < 1)
    (hb : (k-1/2)*(1-m^2) ≤ h*BLN.Analytic.Q r m) :
    (1-m)^2/((1-r)^2*m) ≤ h^2/((k-1/2)^2-h^2) := by
  have hκ : 0 ≤ k-1/2 := by linarith
  have hq := BLN.Analytic.Q_pos (x := m) hrlo hrhi
  have hm2 : 0 ≤ 1-m^2 := by nlinarith
  have hsq := (sq_le_sq₀ (mul_nonneg hκ hm2) (mul_nonneg hh hq.le)).2 hb
  have hid : ((1-m)^2+(1-r)^2*m)*(1+m)^2-(BLN.Analytic.Q r m)^2 =
      (1+r)^2*m*(1-m)^2 := by unfold BLN.Analytic.Q; ring
  have hp : 0 ≤ (1+r)^2*m*(1-m)^2 := by positivity
  have hqbound : (BLN.Analytic.Q r m)^2 ≤
      ((1-m)^2+(1-r)^2*m)*(1+m)^2 := by linarith only [hid,hp]
  have hprod := mul_le_mul_of_nonneg_left hqbound (sq_nonneg h)
  have hcancel : ((k-1/2)^2*(1-m)^2)*(1+m)^2 ≤
      (h^2*((1-m)^2+(1-r)^2*m))*(1+m)^2 := by
    nlinarith only [hsq,hprod]
  have hhbound := (mul_le_mul_right (sq_pos_of_pos (show 0 < 1+m by linarith))).1 hcancel
  have hv : 0 < 1-r := by linarith
  have hd : 0 < (k-1/2)^2-h^2 := by
    have hpos := mul_pos hk (show 0 < k-1/2+h by linarith)
    nlinarith only [hpos]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hv) hm0) hd).2
  nlinarith only [hhbound]

end
end BLN.UniformRefinement

namespace BLN.Analytic
noncomputable section
open Set BLN.MomentPolynomials BLN.UniformRefinement

/-- Use n+1 as the actual imbalance, so both polynomials have natural
indices without a truncated subtraction. -/
def polynomialBarrier (k n : ℕ) (r : ℝ) : ℝ :=
  barrierPoly (k : ℝ) ((n : ℝ)+1) r (D (k : ℝ) (n+1) r)
    (((k : ℝ)-((n : ℝ)+1))*D (k : ℝ) n r)

def polynomialBarrierDerivative (k n : ℕ) (r : ℝ) : ℝ :=
  barrierPolyDerivative (k : ℝ) ((n : ℝ)+1) r (D (k : ℝ) (n+1) r)
    (((k : ℝ)-((n : ℝ)+1))*D (k : ℝ) n r)
    (DPrime (k : ℝ) (n+1) r) (((k : ℝ)-((n : ℝ)+1))*DPrime (k : ℝ) n r)

theorem polynomialBarrier_hasDerivAt (k n : ℕ) (r : ℝ) :
    HasDerivAt (polynomialBarrier k n) (polynomialBarrierDerivative k n r) r :=
  barrier_hasDerivAt (D_hasDerivAt (k : ℝ) (n+1) r)
    ((D_hasDerivAt (k : ℝ) n r).const_mul ((k : ℝ)-((n : ℝ)+1)))

def weightedBarrier (k n : ℕ) (r : ℝ) : ℝ :=
  barrierScale k r * polynomialBarrier k n r

theorem weightedBarrier_antitone {k n : ℕ} (hk : 0 < k) :
    AntitoneOn (weightedBarrier k n) (Icc (-1 : ℝ) 0) := by
  have hd : ∀ r ∈ Icc (-1 : ℝ) 0, HasDerivAt (weightedBarrier k n)
      (barrierScaleDerivative k r*polynomialBarrier k n r +
        barrierScale k r*polynomialBarrierDerivative k n r) r := by
    intro r hr
    exact (barrierScale_hasDerivAt k r (by linarith [hr.2])).mul
      (polynomialBarrier_hasDerivAt k n r)
  apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 : ℝ) 0)
  · intro r hr; exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr; exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 0 := by simpa only [interior_Icc] using hr
    have hc : 0 < 1-r^2 := BLN.slope_scalar_positive hr'.1 (by linarith [hr'.2])
    have hdiff := D_differential_pair (k : ℝ) r n
    let h : ℝ := (n : ℝ)+1
    let A : ℝ := D (k : ℝ) (n+1) r
    let E : ℝ := ((k : ℝ)-h)*D (k : ℝ) n r
    let A' : ℝ := DPrime (k : ℝ) (n+1) r
    let E' : ℝ := ((k : ℝ)-h)*DPrime (k : ℝ) n r
    have ha : (1-r^2)*A' = ((k : ℝ)+h)*E-((k : ℝ)+h*r)*A := by
      dsimp [A',A,E,h]; linear_combination hdiff.2
    have he : (1-r^2)*E' = ((k : ℝ)-h)*A+(h*r-(k : ℝ))*E := by
      dsimp [E',A,E,h]; linear_combination ((k : ℝ)-((n : ℝ)+1))*hdiff.1
    have hb := barrier_transport ha he
    change (1-r^2)*polynomialBarrierDerivative k n r =
      -2*(k : ℝ)*polynomialBarrier k n r + h*r*(A^2-2*r*A*E+E^2) at hb
    have hS := barrierScale_transport hk (show r ≠ 1 by linarith [hr'.2])
    have htransport : (1-r^2)*(barrierScaleDerivative k r*polynomialBarrier k n r +
        barrierScale k r*polynomialBarrierDerivative k n r) =
        barrierScale k r*h*r*(A^2-2*r*A*E+E^2) := by
      linear_combination polynomialBarrier k n r*hS + barrierScale k r*hb
    have hQ : 0 ≤ A^2-2*r*A*E+E^2 := by
      have hnonneg := mul_nonneg hc.le (sq_nonneg E)
      nlinarith only [hnonneg,sq_nonneg (A-r*E)]
    have hscale : 0 ≤ barrierScale k r := by
      unfold barrierScale; exact pow_nonneg (div_nonneg (by linarith [hr'.1]) (by linarith [hr'.2])) _
    rw [(hd r (interior_subset hr)).deriv]
    apply (mul_le_mul_left hc).1
    rw [mul_zero,htransport]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hscale (by dsimp [h]; positivity)) hr'.2.le) hQ

/-- Main new analytic inequality for the actual moment mean. -/
theorem refined_mean_barrier {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) {r : ℝ} (hrlo : -1 < r) (hr0 : r ≤ 0) :
    ((k : ℝ)-1/2)*(1-(mean k h r)^2) ≤ (h : ℝ)*Q r (mean k h r) := by
  cases h with
  | zero => omega
  | succ n =>
    have hrhi : r < 1 := by linarith
    have hanti := weightedBarrier_antitone (n := n) (by omega : 0 < k)
      (show (-1 : ℝ) ∈ Icc (-1) 0 by norm_num) ⟨hrlo.le,hr0⟩ hrlo.le
    have hz : weightedBarrier k n (-1) = 0 := by
      simp [weightedBarrier,barrierScale,zero_pow (Nat.ne_of_gt (by omega : 0 < k))]
    rw [hz] at hanti
    have hs : 0 < barrierScale k r := by
      unfold barrierScale; exact pow_pos (div_pos (by linarith) (by linarith)) _
    have hp : polynomialBarrier k n r ≤ 0 := by
      apply (mul_le_mul_left hs).1
      simpa only [mul_zero,weightedBarrier] using hanti
    have hD := D_pos (k := k) (h := n+1) hk (by omega) hrlo hrhi
    have hm := mean_eq_polynomialMean (k := k) (h := n) hk (by omega) hrlo hrhi
    let A := D (k : ℝ) (n+1) r
    let E := ((k : ℝ)-((n : ℝ)+1))*D (k : ℝ) n r
    have hEA : E = mean k (n+1) r*A := by
      rw [hm]; unfold polynomialMean; dsimp [A,E]; field_simp [hD.ne']
    change barrierPoly (k : ℝ) ((n : ℝ)+1) r A E ≤ 0 at hp
    rw [hEA] at hp
    have hfactor : barrierPoly (k : ℝ) ((n : ℝ)+1) r A (mean k (n+1) r*A) =
        A^2*(((k : ℝ)-1/2)*(1-(mean k (n+1) r)^2)-
        ((n : ℝ)+1)*Q r (mean k (n+1) r)) := by unfold barrierPoly Q; ring
    rw [hfactor] at hp
    have hb := (mul_le_mul_left (sq_pos_of_pos hD)).1 (show _ ≤ A^2*0 by simpa using hp)
    push_cast
    linarith only [hb]

theorem refined_normalized_deficit {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) {r : ℝ} (hrlo : -1 < r) (hr0 : r ≤ 0) :
    (1-mean k h r)^2/((1-r)^2*mean k h r) ≤
      (h : ℝ)^2/(((k : ℝ)-1/2)^2-(h : ℝ)^2) := by
  have hhR : (h : ℝ)+2 ≤ k := by exact_mod_cast (show h+2 ≤ k by omega)
  exact deficit_of_barrier (by linarith) (Nat.cast_nonneg h)
    (mean_pos (by omega) hrlo (by linarith)) (mean_le_one (by omega) (by omega) hrlo (by linarith))
    hrlo (by linarith) (refined_mean_barrier (by omega) hh0 hh hrlo hr0)

/-- Same improved moderate initial-gap constant as in the manuscript,
using the polynomial barrier and the existing hazard inequality. -/
theorem refined_moderate_initial_gap {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : 2*h ≤ k) :
    obstruction k h 0-obstruction k 0 0 ≤
      (3277/2280)*obstruction k 0 0*((h : ℝ)/(k : ℝ))^2 := by
  let K : ℝ := k
  let H : ℝ := h
  let u : ℝ := (H/K)^2
  have hkR : 4 ≤ K := by show (4 : ℝ) ≤ (k : ℝ); exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have hhR : 0 ≤ H := Nat.cast_nonneg h
  have hmR : 2*H ≤ K := by show 2*(h : ℝ) ≤ (k : ℝ); exact_mod_cast hm
  have hx0 : 0 ≤ H/K := div_nonneg hhR hk0.le
  have hx1 : H/K ≤ 1/2 := (div_le_iff₀ hk0).2 (by linarith)
  have hu : 0 ≤ u := sq_nonneg _
  have hu4 : u ≤ 1/4 := by
    have hsq := (sq_le_sq₀ hx0 (by norm_num : (0 : ℝ) ≤ 1/2)).2 hx1
    calc u = (H/K)^2 := rfl
      _ ≤ (1/2)^2 := hsq
      _ = 1/4 := by norm_num
  have hcompare := refined_initial_comparison_of_deficit hk hh
    (fun r hr => refined_normalized_deficit hk hh0 hh hr.1 hr.2)
  have hB : 33*K^2/64 ≤ (K-1/2)^2-H^2 := by
    have h1 := (sq_le_sq₀ (by positivity : 0 ≤ 7*K/8) (by linarith : 0 ≤ K-1/2)).2
      (show 7*K/8 ≤ K-1/2 by linarith)
    have h2 := (sq_le_sq₀ hhR (by positivity : 0 ≤ K/2)).2 (show H ≤ K/2 by linarith)
    nlinarith only [h1,h2]
  have hD : 0 < (K-1/2)^2-H^2 := by
    exact (by positivity : 0 < 33*K^2/64).trans_le hB
  have ha : (2*K-1/2)/(2*(2*K-1)) ≤ 15/28 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*(2*K-1))).2
    linarith
  have hb : H^2/((K-1/2)^2-H^2) ≤ (64/33)*u := by
    calc
      _ ≤ H^2/(33*K^2/64) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hB
      _ = _ := by dsimp [u]; rw [div_pow]; ring
  have hd : refinedSlopeLoss K H/(2*K-1) ≤ 80*u/77 := by
    calc
      _ = ((2*K-1/2)/(2*(2*K-1)))*(H^2/((K-1/2)^2-H^2)) := by
        unfold refinedSlopeLoss
        generalize (K-1/2)^2-H^2 = D
        generalize 2*K-1 = E
        ring
      _ ≤ (15/28)*((64/33)*u) := mul_le_mul ha hb (by positivity) (by norm_num)
      _ = _ := by ring
  exact initial_gap_margin hu hu4 (obstruction_nonneg (by omega) (by omega) (by norm_num) (by norm_num))
    (refined_moderate_slope_zero hk hh0 hh hx1) hd hcompare

end
end BLN.Analytic
