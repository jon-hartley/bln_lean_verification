import BLN.RakedInterpolation
import BLN.GeneralizedRolle

/-!
# Zero counts and exact multiplicities for normalized raked interpolation

Actual Rolle witnesses turn the zero-constant semicircle count into the
general `2k` count. This also excludes excess multiplicity at any node of
the normalized interpolant.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Trigonometric GeneralizedRolle
open scoped BigOperators

theorem hasDerivAt_rakedPolynomial {k : ℕ} (constant : ℝ)
    (a b : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (rakedPolynomial constant a b)
      (rakedPolynomial 0
        (fun j => (((2 * j.val + 1 : ℕ) : ℝ)) * b j)
        (fun j => -(((2 * j.val + 1 : ℕ) : ℝ)) * a j) t) t := by
  have hterm (j : Fin k) : HasDerivAt
      (fun u : ℝ => a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * u) +
        b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * u))
      ((((2 * j.val + 1 : ℕ) : ℝ)) * b j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
        (-(((2 * j.val + 1 : ℕ) : ℝ)) * a j) *
          sin (((2 * j.val + 1 : ℕ) : ℝ) * t)) t := by
    have hc := (((hasDerivAt_id t).const_mul (((2 * j.val + 1 : ℕ) : ℝ))).cos).const_mul (a j)
    have hs := (((hasDerivAt_id t).const_mul (((2 * j.val + 1 : ℕ) : ℝ))).sin).const_mul (b j)
    convert hc.add hs using 1
    dsimp
    ring
  simpa only [rakedPolynomial, zero_add] using
    (HasDerivAt.sum (fun j _ => hterm j)).const_add constant

theorem deriv_rakedPolynomial {k : ℕ} (constant : ℝ) (a b : Fin k → ℝ) :
    deriv (rakedPolynomial constant a b) =
      rakedPolynomial 0
        (fun j => (((2 * j.val + 1 : ℕ) : ℝ)) * b j)
        (fun j => -(((2 * j.val + 1 : ℕ) : ℝ)) * a j) := by
  funext t
  exact (hasDerivAt_rakedPolynomial constant a b t).deriv

theorem normalized_rakedPolynomial_ne_zero {k : ℕ} (a b : Fin k → ℝ) :
    rakedPolynomial 1 a b ≠ 0 := by
  intro h
  have hh := rakedPolynomial_add_pi 1 a b 0
  simp only [h, Pi.zero_apply] at hh
  norm_num at hh

theorem rakedPolynomial_sum_orders_le_sorted {n k : ℕ} (hk : 1 ≤ k)
    (constant : ℝ) (a b : Fin k → ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (m : Fin (n + 1) → ℕ) (hm : ∀ i, 0 < m i) (c : ℝ)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a b (x i)).order)
    (hnonzero : rakedPolynomial constant a b ≠ 0) :
    ∑ i, m i ≤ 2 * k := by
  let f := rakedPolynomial constant a b
  have hf (t : ℝ) : AnalyticAt ℝ f t := rakedPolynomial_analyticAt constant a b t
  obtain ⟨y, hy, hleft, hgap, hyo, hsum⟩ :=
    exists_derivative_configuration hf x hx m hm horder
  let A : Fin k → ℝ := fun j => (((2 * j.val + 1 : ℕ) : ℝ)) * b j
  let B : Fin k → ℝ := fun j => -(((2 * j.val + 1 : ℕ) : ℝ)) * a j
  have hd : deriv f = rakedPolynomial 0 A B := deriv_rakedPolynomial constant a b
  have hderiv : rakedPolynomial 0 A B ≠ 0 := by
    intro hz
    have hzero (t : ℝ) : deriv f t = 0 := congrFun (hd.trans hz) t
    have hroot : f (x 0) = 0 := (one_le_order_iff (hf (x 0))).mp
      ((by exact_mod_cast hm 0 : (1 : ℕ∞) ≤ (m 0 : ℕ)).trans (horder 0))
    apply hnonzero
    funext t
    exact (is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt)
      hzero t (x 0)).trans hroot
  have hnodes : ∀ i, x i ∈ Ioo (c - π / 2) (c + π / 2) := by
    intro i
    constructor <;> linarith [(hchart i).1, (hchart i).2]
  have hynodes := derivative_configuration_mem_Ioo x y hnodes hleft hgap
  have hychart : ∀ i, y i - c ∈ Ioo (-(π / 2)) (π / 2) := by
    intro i
    constructor <;> linarith [(hynodes i).1, (hynodes i).2]
  have horders (i : Fin (n + 1) ⊕ Fin n) :
      ((Sum.elim (fun j => m j - 1) (fun _ => 1) i : ℕ) : ℕ∞) ≤
        (rakedPolynomial_analyticAt 0 A B (y i)).order := by
    have he := (hf (y i)).deriv.order_congr
      (Filter.Eventually.of_forall fun t => congrFun hd t)
    exact (hyo i).trans_eq he.symm
  have hbound := rakedPolynomial_sum_orders_le A B y
    (Sum.elim (fun j => m j - 1) (fun _ => 1)) c hy hychart horders hderiv
  omega

/-- The full semicircle zero count for a nonzero raked polynomial,
with arbitrary finite positive prescribed multiplicities. -/
theorem rakedPolynomial_sum_orders_le_general {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (constant : ℝ) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hm : ∀ i, 0 < m i)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a b (x i)).order)
    (hnonzero : rakedPolynomial constant a b ≠ 0) :
    ∑ i, m i ≤ 2 * k := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi => simp
  | inr hi =>
    letI : Nonempty ι := hi
    letI : LinearOrder ι := LinearOrder.lift' x hx
    let n := Fintype.card ι - 1
    have hcard : Fintype.card ι = n + 1 := by
      have hp := Fintype.card_pos_iff.mpr hi
      dsimp [n]
      omega
    let e := Fintype.orderIsoFinOfCardEq ι hcard
    have hmono : StrictMono (fun i => x (e i)) := by
      intro i j hij
      exact e.strictMono hij
    have hh := rakedPolynomial_sum_orders_le_sorted hk constant a b
      (fun i => x (e i)) hmono (fun i => m (e i)) (fun i => hm (e i)) c
      (fun i => hchart (e i)) (fun i => horder (e i)) hnonzero
    have heq : (∑ i : Fin (n + 1), m (e i)) = ∑ i, m i := e.toEquiv.sum_comp m
    rw [heq] at hh
    exact hh

/-- If positive prescribed multiplicities already total `2k`, none can
be exceeded by a nonzero raked polynomial on the same semicircle. -/
theorem rakedPolynomial_order_eq_of_total {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (constant : ℝ) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a b (x i)).order)
    (hnonzero : rakedPolynomial constant a b ≠ 0) (i : ι) :
    (rakedPolynomial_analyticAt constant a b (x i)).order = (m i : ℕ) := by
  classical
  apply le_antisymm ?_ (horder i)
  by_contra! hlt
  have hsucc : ((m i + 1 : ℕ) : ℕ∞) ≤
      (rakedPolynomial_analyticAt constant a b (x i)).order := by
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
  let m' : ι → ℕ := fun j => m j + if j = i then 1 else 0
  have hm' : ∀ j, 0 < m' j := by
    intro j
    dsimp [m']
    exact (hm j).trans_le (Nat.le_add_right _ _)
  have ho' : ∀ j, (m' j : ℕ∞) ≤ (rakedPolynomial_analyticAt constant a b (x j)).order := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [m', if_true] using hsucc
    · simpa only [m', if_neg hji, Nat.add_zero] using horder j
  have hsum : ∑ j, m' j = 2 * k + 1 := by
    simp [m', Finset.sum_add_distrib, htotal]
  have hb := rakedPolynomial_sum_orders_le_general hk constant a b x m' c
    hx hm' hchart ho' hnonzero
  omega

/-- Exact standard analytic orders for the normalized interpolant at
all prescribed positive-multiplicity nodes. -/
theorem normalized_interpolant_exact_orders {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order) :
    ∀ i, (rakedPolynomial_analyticAt 1 a b (x i)).order = (m i : ℕ) :=
  rakedPolynomial_order_eq_of_total hk 1 a b x m c hx hm hchart htotal
    horder (normalized_rakedPolynomial_ne_zero a b)

/-- The first derivative not required to vanish by interpolation really
is nonzero, in ordinary iterated-derivative notation. -/
theorem normalized_interpolant_first_nonzero_derivative {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    (i : ι) : iteratedDeriv (m i) (rakedPolynomial 1 a b) (x i) ≠ 0 := by
  intro hz
  have he := normalized_interpolant_exact_orders hk a b x m c hx hm hchart htotal horder i
  have hlower := (AnalyticJets.nat_le_order_iff_iteratedDeriv_eq_zero
    (rakedPolynomial_analyticAt 1 a b (x i)) (m i)).mp (horder i)
  have hmore : ((m i + 1 : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order := by
    apply (AnalyticJets.nat_le_order_iff_iteratedDeriv_eq_zero _ (m i + 1)).mpr
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact hlower j hj'
    · exact hz
  rw [he, ENat.coe_le_coe] at hmore
  omega

theorem rakedPolynomial_periodic {k : ℕ} (constant : ℝ) (a b : Fin k → ℝ) :
    Function.Periodic (rakedPolynomial constant a b) (2 * π) := by
  intro t
  rw [show t + 2 * π = (t + π) + π by ring,
    rakedPolynomial_add_pi, rakedPolynomial_add_pi]
  ring

/-- A normalized interpolant with total multiplicity `2k` has no other
zero anywhere in the same open semicircle. -/
theorem normalized_interpolant_no_extra_zero {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    {t : ℝ} (ht : t - c ∈ Ioo (-(π / 2)) (π / 2))
    (hnot : ∀ i, t ≠ x i) : rakedPolynomial 1 a b t ≠ 0 := by
  classical
  intro hz
  let y : Option ι → ℝ := fun i => i.elim t x
  let w : Option ι → ℕ := fun i => i.elim 1 m
  have hy : Function.Injective y := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (hnot j he)
    | some i =>
      cases j with
      | none => exact False.elim (hnot i he.symm)
      | some j => exact congrArg Option.some (hx he)
  have hw : ∀ i, 0 < w i := by
    intro i
    cases i with
    | none => exact Nat.zero_lt_one
    | some i => exact hm i
  have hychart : ∀ i, y i - c ∈ Ioo (-(π / 2)) (π / 2) := by
    intro i
    cases i with
    | none => exact ht
    | some i => exact hchart i
  have hyorder : ∀ i, (w i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (y i)).order := by
    intro i
    cases i with
    | none => exact (one_le_order_iff (rakedPolynomial_analyticAt 1 a b t)).mpr hz
    | some i => exact horder i
  have hb := rakedPolynomial_sum_orders_le_general hk 1 a b y w c
    hy hw hychart hyorder (normalized_rakedPolynomial_ne_zero a b)
  have hsum : ∑ i, w i = 1 + 2 * k := by
    simp [w, Fintype.sum_option, htotal]
  omega

private theorem semicircle_of_closed_interval {u v c t : ℝ}
    (hc : c = (u + v) / 2) (huv : v - u < π) (ht : t ∈ Icc u v) :
    t - c ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor <;> linarith [ht.1, ht.2]

/-- Any additional zero of a normalized interpolant lies in the opposite
closed arc of its prescribed-node interval, after choosing one period.
This is the finite-configuration content needed from BLN 3.1(4). -/
theorem normalized_interpolant_extra_zero_opposite {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) {u v : ℝ}
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (huv : v - u < π) (hnodes : ∀ i, x i ∈ Icc u v)
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    {t : ℝ} (ht : t ∈ Ico u (u + 2 * π))
    (hnot : ∀ i, t ≠ x i) (hz : rakedPolynomial 1 a b t = 0) :
    t ∈ Icc (u + π) (v + π) := by
  constructor
  · by_contra! hleft
    have hspan : max v t - u < π := by
      rcases le_total v t with hvt | htv
      · rw [max_eq_right hvt]
        linarith
      · rw [max_eq_left htv]
        exact huv
    have hchart : ∀ i, x i - (u + max v t) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
      intro i
      exact semicircle_of_closed_interval rfl hspan
        ⟨(hnodes i).1, (hnodes i).2.trans (le_max_left _ _)⟩
    exact normalized_interpolant_no_extra_zero hk a b x m ((u + max v t) / 2)
      hx hm hchart htotal horder
      (semicircle_of_closed_interval rfl hspan ⟨ht.1, le_max_right _ _⟩) hnot hz
  · by_contra! hright
    let z := t - 2 * π
    have hzu : z < u := by dsimp [z]; linarith [ht.2]
    have hspan : v - z < π := by dsimp [z]; linarith
    have hchart : ∀ i, x i - (z + v) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
      intro i
      exact semicircle_of_closed_interval rfl hspan
        ⟨hzu.le.trans (hnodes i).1, (hnodes i).2⟩
    have hn : ∀ i, z ≠ x i := fun i => ne_of_lt (hzu.trans_le (hnodes i).1)
    have hz' : rakedPolynomial 1 a b z = 0 :=
      ((rakedPolynomial_periodic 1 a b).sub_eq t).trans hz
    have hnonempty : Nonempty ι := by
      by_contra hi
      haveI : IsEmpty ι := not_nonempty_iff.mp hi
      simp at htotal
      omega
    obtain ⟨i⟩ := hnonempty
    have hzv : z ≤ v := hzu.le.trans ((hnodes i).1.trans (hnodes i).2)
    exact normalized_interpolant_no_extra_zero hk a b x m ((z + v) / 2)
      hx hm hchart htotal horder
      (semicircle_of_closed_interval rfl hspan ⟨le_rfl, hzv⟩) hn hz'

/-- For prescribed nodes in an open arc of length less than pi, every
additional zero is in the open opposite arc. -/
theorem normalized_interpolant_extra_zero_opposite_open {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (a b : Fin k → ℝ)
    (x : ι → ℝ) (m : ι → ℕ) {u v : ℝ}
    (hx : Function.Injective x) (hm : ∀ i, 0 < m i)
    (huv : v - u < π) (hnodes : ∀ i, x i ∈ Ioo u v)
    (htotal : ∑ i, m i = 2 * k)
    (horder : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    {t : ℝ} (ht : t ∈ Ico u (u + 2 * π))
    (hnot : ∀ i, t ≠ x i) (hz : rakedPolynomial 1 a b t = 0) :
    t ∈ Ioo (u + π) (v + π) := by
  classical
  have hi : Nonempty ι := by
    by_contra hi
    haveI : IsEmpty ι := not_nonempty_iff.mp hi
    simp at htotal
    omega
  letI : Nonempty ι := hi
  let S := Finset.univ.image x
  have hS : S.Nonempty := Finset.univ_nonempty.image x
  let lo := S.min' hS
  let up := S.max' hS
  have hlo : lo ∈ Ioo u v := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp (S.min'_mem hS)
    change S.min' hS ∈ Ioo u v
    rw [← he]
    exact hnodes i
  have hup : up ∈ Ioo u v := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp (S.max'_mem hS)
    change S.max' hS ∈ Ioo u v
    rw [← he]
    exact hnodes i
  have hbound (i : ι) : x i ∈ Icc lo up :=
    ⟨S.min'_le (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
      S.le_max' (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  have hclosed := normalized_interpolant_extra_zero_opposite hk a b x m hx hm huv
    (fun i => ⟨(hnodes i).1.le, (hnodes i).2.le⟩) htotal horder ht hnot hz
  have ht' : t ∈ Ico lo (lo + 2 * π) := by
    constructor <;> linarith [hclosed.1, ht.2, hlo.1, hlo.2]
  have hspan : up - lo < π := by linarith [hlo.1, hup.2]
  have hclosed' := normalized_interpolant_extra_zero_opposite hk a b x m hx hm hspan
    hbound htotal horder ht' hnot hz
  constructor <;> linarith [hclosed'.1, hclosed'.2, hlo.1, hup.2]

end

end BLN.Geometry
