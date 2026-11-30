import BLN.PhaseMean
import Mathlib.Algebra.Field.Periodic

/-!
# Primitive identities and the actual trigonometric sign criterion

The functions are the concrete integrals defined in `PhaseMean`.
-/

namespace BLN.Trigonometric

noncomputable section
open Real MeasureTheory Set

theorem odd_endpoint_exponent {p : ℕ} (hp : 1 ≤ p) : Odd (2 * p - 1) := by
  refine ⟨p - 1, ?_⟩
  omega

theorem trigDerivative_eq_weight {p q : ℕ} (hq : 1 ≤ q) (L s t : ℝ) :
    trigDerivative p q L s t = trigWeight p q L t * Real.sin (s - t) := by
  have hL : Real.sin (t - L) = -Real.sin (L - t) := by
    rw [Real.sin_sub, Real.sin_sub]
    ring
  have hs : Real.sin (t - s) = -Real.sin (s - t) := by
    rw [Real.sin_sub, Real.sin_sub]
    ring
  simp only [trigDerivative, trigWeight, hL, hs, (odd_endpoint_exponent hq).neg_pow]
  ring

theorem trigDerivative_add_pi {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) : trigDerivative p q L s (t + Real.pi) = -trigDerivative p q L s t := by
  have hL : t + Real.pi - L = (t - L) + Real.pi := by ring
  have hs : t + Real.pi - s = (t - s) + Real.pi := by ring
  simp only [trigDerivative, hL, hs, Real.sin_add_pi,
    (odd_endpoint_exponent hp).neg_pow, (odd_endpoint_exponent hq).neg_pow]
  ring

theorem trigPrimitive_zero (p q : ℕ) (L s : ℝ) : trigPrimitive p q L s 0 = 0 := by
  simp [trigPrimitive]

theorem trigPrimitive_length {p q : ℕ} (hq : 1 ≤ q) (L s : ℝ) :
    trigPrimitive p q L s L = phaseIntegral p q L s := by
  unfold trigPrimitive phaseIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  exact trigDerivative_eq_weight hq L s t

theorem trigPrimitive_phase {p q : ℕ} (hq : 1 ≤ q) (L s : ℝ) :
    trigPrimitive p q L s s = trigInner p q L s := by
  unfold trigPrimitive trigInner
  apply intervalIntegral.integral_congr
  intro t ht
  exact trigDerivative_eq_weight hq L s t

theorem trigPrimitive_sub (p q : ℕ) (L s u v : ℝ) :
    trigPrimitive p q L s v - trigPrimitive p q L s u =
      ∫ t in u..v, trigDerivative p q L s t := by
  exact intervalIntegral.integral_interval_sub_left
    ((continuous_trigDerivative p q L s).intervalIntegrable 0 v)
    ((continuous_trigDerivative p q L s).intervalIntegrable 0 u)

theorem trigPrimitive_add_pi {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) :
    trigPrimitive p q L s (t + Real.pi) =
      trigPrimitive p q L s Real.pi - trigPrimitive p q L s t := by
  have hc := continuous_trigDerivative p q L s
  calc
    trigPrimitive p q L s (t + Real.pi) = trigPrimitive p q L s Real.pi +
      ∫ u in Real.pi..t + Real.pi, trigDerivative p q L s u := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (t + Real.pi))).symm
    _ = trigPrimitive p q L s Real.pi +
      ∫ u in (0 : ℝ)..t, trigDerivative p q L s (u + Real.pi) := by
        rw [intervalIntegral.integral_comp_add_right]
        simp
    _ = _ := by
      simp_rw [trigDerivative_add_pi hp hq]
      rw [intervalIntegral.integral_neg]
      rfl

theorem trigPrimitive_periodic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) : Function.Periodic (trigPrimitive p q L s) (2 * Real.pi) := by
  intro t
  have he : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
  rw [he, trigPrimitive_add_pi hp hq, trigPrimitive_add_pi hp hq]
  ring

theorem trigPrimitive_pi {p q : ℕ} {L s : ℝ} (hq : 1 ≤ q)
    (hphase : phaseIntegral p q L s = 0) :
    trigPrimitive p q L s Real.pi = trigOuter p q L s := by
  have hzero : trigPrimitive p q L s L = 0 := by
    rw [trigPrimitive_length hq, hphase]
  have hsub := trigPrimitive_sub p q L s L Real.pi
  rw [hzero, sub_zero] at hsub
  exact hsub

theorem hasDerivAt_trigPrimitive (p q : ℕ) (L s t : ℝ) :
    HasDerivAt (trigPrimitive p q L s) (trigDerivative p q L s t) t := by
  have hc := continuous_trigDerivative p q L s
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt

theorem trigInner_pos {p q : ℕ} {L s : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L) :
    0 < trigInner p q L s := by
  apply intervalIntegral.integral_pos hs.1
    (((continuous_trigWeight p q L).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).continuousOn)
  · intro u hu
    exact mul_nonneg (trigWeight_nonneg hL.le hLpi.le ⟨hu.1.le, hu.2.trans hs.2.le⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨by dsimp; linarith [hu.2], by dsimp; linarith [hu.1, hs.2]⟩)
  · refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩, ?_⟩
    exact mul_pos (trigWeight_pos hL hLpi ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp; linarith [hs.1])
        (by dsimp; linarith [hs.1, hs.2]))

theorem trigOuter_pos {p q : ℕ} {L s : ℝ}
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L) :
    0 < trigOuter p q L s := by
  apply intervalIntegral.integral_pos hLpi (continuous_trigDerivative p q L s).continuousOn
  · intro u hu
    unfold trigDerivative
    refine mul_nonneg (mul_nonneg (pow_nonneg ?_ _) (pow_nonneg ?_ _)) ?_
    · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
    · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1, hs.2], by linarith [hu.2, hs.1]⟩
  · refine ⟨(L + Real.pi) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold trigDerivative
    refine mul_pos (mul_pos (pow_pos ?_ _) (pow_pos ?_ _)) ?_
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1])

theorem trigPrimitive_mono_of_nonneg {p q : ℕ} {L s u v : ℝ} (huv : u ≤ v)
    (hg : ∀ t ∈ Icc u v, 0 ≤ trigDerivative p q L s t) :
    trigPrimitive p q L s u ≤ trigPrimitive p q L s v := by
  have hi : 0 ≤ ∫ t in u..v, trigDerivative p q L s t :=
    intervalIntegral.integral_nonneg huv hg
  rw [← trigPrimitive_sub] at hi
  linarith

theorem trigPrimitive_anti_of_nonpos {p q : ℕ} {L s u v : ℝ} (huv : u ≤ v)
    (hg : ∀ t ∈ Icc u v, trigDerivative p q L s t ≤ 0) :
    trigPrimitive p q L s v ≤ trigPrimitive p q L s u := by
  have hi : 0 ≤ ∫ t in u..v, -trigDerivative p q L s t :=
    intervalIntegral.integral_nonneg huv (fun t ht => neg_nonneg.mpr (hg t ht))
  rw [intervalIntegral.integral_neg, ← trigPrimitive_sub] at hi
  linarith

theorem trigDerivative_nonneg_left {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Icc 0 s) : 0 ≤ trigDerivative p q L s t := by
  rw [trigDerivative_eq_weight hq]
  exact mul_nonneg (trigWeight_nonneg hL.le hLpi.le ⟨ht.1, ht.2.trans hs.2.le⟩)
    (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩)

theorem trigDerivative_nonpos_middle {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Icc s L) : trigDerivative p q L s t ≤ 0 := by
  rw [trigDerivative_eq_weight hq]
  exact mul_nonpos_of_nonneg_of_nonpos
    (trigWeight_nonneg hL.le hLpi.le ⟨hs.1.le.trans ht.1, ht.2⟩)
    (Real.sin_nonpos_of_nonnpos_of_neg_pi_le (by linarith [ht.1])
      (by linarith [ht.2, hs.1]))

theorem trigDerivative_nonneg_right {p q : ℕ} {L s t : ℝ}
    (hL : 0 < L) (hs : s ∈ Ioo 0 L) (ht : t ∈ Icc L Real.pi) :
    0 ≤ trigDerivative p q L s t := by
  unfold trigDerivative
  refine mul_nonneg (mul_nonneg (pow_nonneg ?_ _) (pow_nonneg ?_ _)) ?_
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩

theorem trigPrimitive_bounds_first {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) (ht : t ∈ Icc 0 Real.pi) :
    0 ≤ trigPrimitive p q L s t ∧
      trigPrimitive p q L s t ≤ max (trigInner p q L s) (trigOuter p q L s) := by
  have hzero : trigPrimitive p q L s L = 0 := by
    rw [trigPrimitive_length hq, hphase]
  by_cases hts : t ≤ s
  · have hlow := trigPrimitive_mono_of_nonneg ht.1 (p := p) (q := q) (L := L) (s := s)
      (fun u hu => trigDerivative_nonneg_left hq hL hLpi hs ⟨hu.1, hu.2.trans hts⟩)
    have hhigh := trigPrimitive_mono_of_nonneg hts (p := p) (q := q) (L := L) (s := s)
      (fun u hu => trigDerivative_nonneg_left hq hL hLpi hs ⟨ht.1.trans hu.1, hu.2⟩)
    rw [trigPrimitive_zero] at hlow
    rw [trigPrimitive_phase hq] at hhigh
    exact ⟨hlow, hhigh.trans (le_max_left _ _)⟩
  · have hst : s ≤ t := le_of_not_ge hts
    by_cases htL : t ≤ L
    · have hlow := trigPrimitive_anti_of_nonpos htL (p := p) (q := q) (L := L) (s := s)
        (fun u hu => trigDerivative_nonpos_middle hq hL hLpi hs ⟨hst.trans hu.1, hu.2⟩)
      have hhigh := trigPrimitive_anti_of_nonpos hst (p := p) (q := q) (L := L) (s := s)
        (fun u hu => trigDerivative_nonpos_middle hq hL hLpi hs ⟨hu.1, hu.2.trans htL⟩)
      rw [hzero] at hlow
      rw [trigPrimitive_phase hq] at hhigh
      exact ⟨hlow, hhigh.trans (le_max_left _ _)⟩
    · have hLt : L ≤ t := le_of_not_ge htL
      have hlow := trigPrimitive_mono_of_nonneg hLt (p := p) (q := q) (L := L) (s := s)
        (fun u hu => trigDerivative_nonneg_right hL hs ⟨hu.1, hu.2.trans ht.2⟩)
      have hhigh := trigPrimitive_mono_of_nonneg ht.2 (p := p) (q := q) (L := L) (s := s)
        (fun u hu => trigDerivative_nonneg_right hL hs ⟨hLt.trans hu.1, hu.2⟩)
      rw [hzero] at hlow
      rw [trigPrimitive_pi hq hphase] at hhigh
      exact ⟨hlow, hhigh.trans (le_max_right _ _)⟩

theorem trigPrimitive_opposite_phase {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hphase : phaseIntegral p q L s = 0) :
    trigPrimitive p q L s (s + Real.pi) = trigOuter p q L s - trigInner p q L s := by
  rw [trigPrimitive_add_pi hp hq, trigPrimitive_pi hq hphase, trigPrimitive_phase hq]

theorem trigPrimitive_nonneg_iff {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0) :
    (∀ t : ℝ, 0 ≤ trigPrimitive p q L s t) ↔ trigInner p q L s ≤ trigOuter p q L s := by
  constructor
  · intro h
    have ho := h (s + Real.pi)
    rw [trigPrimitive_opposite_phase hp hq hphase] at ho
    linarith
  · intro hsafe t
    obtain ⟨v, hv, htv⟩ := (trigPrimitive_periodic hp hq L s).exists_mem_Ico₀
      (by positivity : 0 < 2 * Real.pi) t
    rw [htv]
    by_cases hvpi : v ≤ Real.pi
    · exact (trigPrimitive_bounds_first hq hL hLpi hs hphase ⟨hv.1, hvpi⟩).1
    · have hvsub : v - Real.pi ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [hv.2]⟩
      have hb := (trigPrimitive_bounds_first hq hL hLpi hs hphase hvsub).2
      rw [max_eq_right hsafe] at hb
      have he : v = (v - Real.pi) + Real.pi := by ring
      rw [he, trigPrimitive_add_pi hp hq, trigPrimitive_pi hq hphase]
      linarith

theorem trigPrimitive_opposite_zero_iff {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hphase : phaseIntegral p q L s = 0) :
    trigPrimitive p q L s (s + Real.pi) = 0 ↔ trigInner p q L s = trigOuter p q L s := by
  rw [trigPrimitive_opposite_phase hp hq hphase]
  constructor <;> intro h <;> linarith

theorem trigPrimitive_opposite_neg_iff {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hphase : phaseIntegral p q L s = 0) :
    trigPrimitive p q L s (s + Real.pi) < 0 ↔ trigOuter p q L s < trigInner p q L s := by
  rw [trigPrimitive_opposite_phase hp hq hphase]
  constructor <;> intro h <;> linarith

theorem trigPrimitive_le_inner {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Icc 0 L) : trigPrimitive p q L s t ≤ trigInner p q L s := by
  by_cases hts : t ≤ s
  · have h := trigPrimitive_mono_of_nonneg hts (p := p) (q := q) (L := L) (s := s)
      (fun u hu => trigDerivative_nonneg_left hq hL hLpi hs ⟨ht.1.trans hu.1, hu.2⟩)
    rwa [trigPrimitive_phase hq] at h
  · have hst : s ≤ t := le_of_not_ge hts
    have h := trigPrimitive_anti_of_nonpos hst (p := p) (q := q) (L := L) (s := s)
      (fun u hu => trigDerivative_nonpos_middle hq hL hLpi hs ⟨hu.1, hu.2.trans ht.2⟩)
    rwa [trigPrimitive_phase hq] at h

theorem trigPrimitive_opposite_pos_of_lt {p q : ℕ} {L s t : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0)
    (hlt : trigInner p q L s < trigOuter p q L s)
    (ht : t ∈ Ioo Real.pi (Real.pi + L)) : 0 < trigPrimitive p q L s t := by
  have hu : t - Real.pi ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := trigPrimitive_le_inner (p := p) hq hL hLpi hs hu
  have he : t = (t - Real.pi) + Real.pi := by ring
  rw [he, trigPrimitive_add_pi hp hq, trigPrimitive_pi hq hphase]
  linarith

/-- Criticality uses actual global nonnegativity and an actual zero somewhere
in the opposite arc; it is not defined by an analytic obstruction root. -/
theorem trigPrimitive_critical_iff {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0) :
    ((∀ t : ℝ, 0 ≤ trigPrimitive p q L s t) ∧
      ∃ t ∈ Ioo Real.pi (Real.pi + L), trigPrimitive p q L s t = 0) ↔
        trigInner p q L s = trigOuter p q L s := by
  constructor
  · rintro ⟨hnonneg, t, ht, hz⟩
    have hle := (trigPrimitive_nonneg_iff hp hq hL hLpi hs hphase).mp hnonneg
    rcases eq_or_lt_of_le hle with he | hlt
    · exact he
    · have hpos := trigPrimitive_opposite_pos_of_lt hp hq hL hLpi hs hphase hlt ht
      rw [hz] at hpos
      exact False.elim (lt_irrefl 0 hpos)
  · intro he
    refine ⟨(trigPrimitive_nonneg_iff hp hq hL hLpi hs hphase).mpr he.le,
      s + Real.pi, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    exact (trigPrimitive_opposite_zero_iff hp hq hphase).mpr he

theorem trigDerivative_pos_left {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Ioo 0 s) : 0 < trigDerivative p q L s t := by
  rw [trigDerivative_eq_weight hq]
  exact mul_pos (trigWeight_pos hL hLpi ⟨ht.1, ht.2.trans hs.2⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, hs.2]))

theorem trigDerivative_neg_middle {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Ioo s L) : trigDerivative p q L s t < 0 := by
  rw [trigDerivative_eq_weight hq]
  exact mul_neg_of_pos_of_neg (trigWeight_pos hL hLpi ⟨hs.1.trans ht.1, ht.2⟩)
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.1]) (by linarith [ht.2, hs.1]))

theorem trigDerivative_pos_right {p q : ℕ} {L s t : ℝ}
    (hL : 0 < L) (hs : s ∈ Ioo 0 L) (ht : t ∈ Ioo L Real.pi) :
    0 < trigDerivative p q L s t := by
  unfold trigDerivative
  refine mul_pos (mul_pos (pow_pos ?_ _) (pow_pos ?_ _)) ?_
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) ht.2
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hs.2]) (by linarith [ht.2, hs.1])

theorem trigPrimitive_strictMonoOn_of_pos {p q : ℕ} {L s a b : ℝ}
    (hn : ∀ t ∈ Icc a b, 0 ≤ trigDerivative p q L s t)
    (hp : ∀ t ∈ Ioo a b, 0 < trigDerivative p q L s t) :
    StrictMonoOn (trigPrimitive p q L s) (Icc a b) := by
  intro u hu v hv huv
  have hi : 0 < ∫ t in u..v, trigDerivative p q L s t := by
    apply intervalIntegral.integral_pos huv (continuous_trigDerivative p q L s).continuousOn
    · intro t ht
      exact hn t ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩
    · refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact hp _ ⟨by linarith [hu.1], by linarith [hv.2]⟩
  rw [← trigPrimitive_sub] at hi
  linarith

theorem trigPrimitive_strictAntiOn_of_neg {p q : ℕ} {L s a b : ℝ}
    (hn : ∀ t ∈ Icc a b, trigDerivative p q L s t ≤ 0)
    (hp : ∀ t ∈ Ioo a b, trigDerivative p q L s t < 0) :
    StrictAntiOn (trigPrimitive p q L s) (Icc a b) := by
  intro u hu v hv huv
  have hi : 0 < ∫ t in u..v, -trigDerivative p q L s t := by
    apply intervalIntegral.integral_pos huv (continuous_trigDerivative p q L s).neg.continuousOn
    · intro t ht
      exact neg_nonneg.mpr (hn t ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩)
    · refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact neg_pos.mpr (hp _ ⟨by linarith [hu.1], by linarith [hv.2]⟩)
  rw [intervalIntegral.integral_neg, ← trigPrimitive_sub] at hi
  linarith

theorem trigPrimitive_strictMonoOn_left {p q : ℕ} {L s : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L) :
    StrictMonoOn (trigPrimitive p q L s) (Icc 0 s) := by
  exact trigPrimitive_strictMonoOn_of_pos
    (fun _ ht => trigDerivative_nonneg_left hq hL hLpi hs ht)
    (fun _ ht => trigDerivative_pos_left hq hL hLpi hs ht)

theorem trigPrimitive_strictAntiOn_middle {p q : ℕ} {L s : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L) :
    StrictAntiOn (trigPrimitive p q L s) (Icc s L) := by
  exact trigPrimitive_strictAntiOn_of_neg
    (fun _ ht => trigDerivative_nonpos_middle hq hL hLpi hs ht)
    (fun _ ht => trigDerivative_neg_middle hq hL hLpi hs ht)

theorem trigPrimitive_strictMonoOn_right {p q : ℕ} {L s : ℝ}
    (hL : 0 < L) (hs : s ∈ Ioo 0 L) :
    StrictMonoOn (trigPrimitive p q L s) (Icc L Real.pi) := by
  exact trigPrimitive_strictMonoOn_of_pos
    (fun _ ht => trigDerivative_nonneg_right hL hs ht)
    (fun _ ht => trigDerivative_pos_right hL hs ht)

private theorem strictMonoOn_inj {f : ℝ → ℝ} {S : Set ℝ} (h : StrictMonoOn f S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (he : f a = f b) : a = b := by
  exact (h.eq_iff_eq ha hb).mp he

private theorem strictAntiOn_inj {f : ℝ → ℝ} {S : Set ℝ} (h : StrictAntiOn f S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (he : f a = f b) : a = b := by
  exact ((h.eq_iff_eq ha hb).mp he).symm

theorem trigPrimitive_eq_inner_iff {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (ht : t ∈ Icc 0 L) : trigPrimitive p q L s t = trigInner p q L s ↔ t = s := by
  constructor
  · intro he
    have he' : trigPrimitive p q L s t = trigPrimitive p q L s s := by
      rwa [trigPrimitive_phase hq]
    by_cases hts : t ≤ s
    · exact strictMonoOn_inj (trigPrimitive_strictMonoOn_left hq hL hLpi hs)
        ⟨ht.1, hts⟩ ⟨hs.1.le, le_rfl⟩ he'
    · exact strictAntiOn_inj (trigPrimitive_strictAntiOn_middle hq hL hLpi hs)
        ⟨(lt_of_not_ge hts).le, ht.2⟩ ⟨le_rfl, hs.2.le⟩ he'
  · rintro rfl
    exact trigPrimitive_phase hq L _

theorem trigPrimitive_zero_first_iff {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) (ht : t ∈ Icc 0 Real.pi) :
    trigPrimitive p q L s t = 0 ↔ t = 0 ∨ t = L := by
  have hzero : trigPrimitive p q L s L = 0 := by rw [trigPrimitive_length hq, hphase]
  constructor
  · intro he
    by_cases hts : t ≤ s
    · left
      apply strictMonoOn_inj (trigPrimitive_strictMonoOn_left (p := p) hq hL hLpi hs)
        ⟨ht.1, hts⟩ ⟨le_rfl, hs.1.le⟩
      simpa [trigPrimitive_zero] using he
    · by_cases htL : t ≤ L
      · right
        apply strictAntiOn_inj (trigPrimitive_strictAntiOn_middle (p := p) hq hL hLpi hs)
          ⟨(lt_of_not_ge hts).le, htL⟩ ⟨hs.2.le, le_rfl⟩
        rwa [hzero]
      · right
        apply strictMonoOn_inj (trigPrimitive_strictMonoOn_right (p := p) (q := q) hL hs)
          ⟨(lt_of_not_ge htL).le, ht.2⟩ ⟨le_rfl, hLpi.le⟩
        rwa [hzero]
  · rintro (rfl | rfl)
    · exact trigPrimitive_zero p q L s
    · exact hzero

theorem trigPrimitive_eq_outer_first_iff {p q : ℕ} {L s t : ℝ} (hq : 1 ≤ q)
    (hL : 0 < L) (hLpi : L < Real.pi) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) (ht : t ∈ Icc 0 Real.pi)
    (hsafe : trigInner p q L s ≤ trigOuter p q L s) :
    trigPrimitive p q L s t = trigOuter p q L s ↔
      t = Real.pi ∨ (trigInner p q L s = trigOuter p q L s ∧ t = s) := by
  constructor
  · intro he
    by_cases htL : t ≤ L
    · right
      have hb := trigPrimitive_le_inner (p := p) hq hL hLpi hs ⟨ht.1, htL⟩
      have heq : trigInner p q L s = trigOuter p q L s := by linarith
      refine ⟨heq, (trigPrimitive_eq_inner_iff (p := p) hq hL hLpi hs ⟨ht.1, htL⟩).mp ?_⟩
      exact he.trans heq.symm
    · left
      apply strictMonoOn_inj (trigPrimitive_strictMonoOn_right (p := p) (q := q) hL hs)
        ⟨(lt_of_not_ge htL).le, ht.2⟩ ⟨hLpi.le, le_rfl⟩
      rwa [trigPrimitive_pi hq hphase]
  · rintro (rfl | ⟨he, rfl⟩)
    · exact trigPrimitive_pi hq hphase
    · rw [trigPrimitive_phase hq, he]

theorem trigPrimitive_zero_period_iff {p q : ℕ} {L s t : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0)
    (hsafe : trigInner p q L s ≤ trigOuter p q L s) (ht : t ∈ Icc 0 (2 * Real.pi)) :
    trigPrimitive p q L s t = 0 ↔
      t = 0 ∨ t = L ∨ t = 2 * Real.pi ∨
        (trigInner p q L s = trigOuter p q L s ∧ t = s + Real.pi) := by
  have htwo : trigPrimitive p q L s (2 * Real.pi) = 0 := by
    have h := trigPrimitive_periodic hp hq L s 0
    simpa [trigPrimitive_zero] using h
  constructor
  · intro hz
    by_cases htpi : t ≤ Real.pi
    · rcases (trigPrimitive_zero_first_iff hq hL hLpi hs hphase ⟨ht.1, htpi⟩).mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hu : t - Real.pi ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [ht.2]⟩
      have htshift : t = (t - Real.pi) + Real.pi := by ring
      have he : trigPrimitive p q L s (t - Real.pi) = trigOuter p q L s := by
        rw [htshift, trigPrimitive_add_pi hp hq, trigPrimitive_pi hq hphase] at hz
        linarith
      rcases (trigPrimitive_eq_outer_first_iff hq hL hLpi hs hphase hu hsafe).mp he with h | ⟨h, hu⟩
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith⟩))
  · rintro (rfl | rfl | rfl | ⟨he, rfl⟩)
    · exact trigPrimitive_zero p q L s
    · rw [trigPrimitive_length hq, hphase]
    · exact htwo
    · exact (trigPrimitive_opposite_zero_iff hp hq hphase).mpr he

theorem trigPrimitive_pos_period_of_strict {p q : ℕ} {L s t : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0)
    (hlt : trigInner p q L s < trigOuter p q L s)
    (ht : t ∈ Ioo 0 (2 * Real.pi)) (htL : t ≠ L) :
    0 < trigPrimitive p q L s t := by
  have hn := (trigPrimitive_nonneg_iff hp hq hL hLpi hs hphase).mpr hlt.le t
  apply lt_of_le_of_ne hn
  intro hz
  rcases (trigPrimitive_zero_period_iff hp hq hL hLpi hs hphase hlt.le
    ⟨ht.1.le, ht.2.le⟩).mp hz.symm with h | h | h | ⟨h, _⟩
  · linarith [ht.1]
  · exact htL h
  · linarith [ht.2]
  · exact (ne_of_lt hlt) h

theorem trigPrimitive_opposite_zero_unique {p q : ℕ} {L s t : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0)
    (heq : trigInner p q L s = trigOuter p q L s)
    (ht : t ∈ Ioo Real.pi (Real.pi + L)) :
    trigPrimitive p q L s t = 0 ↔ t = s + Real.pi := by
  constructor
  · intro hz
    rcases (trigPrimitive_zero_period_iff hp hq hL hLpi hs hphase heq.le
      ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2]⟩).mp hz with h | h | h | ⟨_, h⟩
    · linarith [Real.pi_pos, ht.1]
    · linarith [ht.1]
    · linarith [ht.2]
    · exact h
  · rintro rfl
    exact (trigPrimitive_opposite_zero_iff hp hq hphase).mpr heq

theorem differentiable_trigWeight (p q : ℕ) (L : ℝ) :
    Differentiable ℝ (trigWeight p q L) := by
  exact (Real.differentiable_sin.pow _).mul
    (((differentiable_const L).sub differentiable_id).sin.pow _)

theorem trigWeight_add_pi {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L t : ℝ) : trigWeight p q L (t + Real.pi) = trigWeight p q L t := by
  have he : L - (t + Real.pi) = (L - t) - Real.pi := by ring
  simp only [trigWeight, he, Real.sin_add_pi, Real.sin_sub_pi,
    (odd_endpoint_exponent hp).neg_pow, (odd_endpoint_exponent hq).neg_pow]
  ring

theorem trigDerivative_opposite_phase (p q : ℕ) (L s : ℝ) :
    trigDerivative p q L s (s + Real.pi) = 0 := by
  simp [trigDerivative, add_sub_cancel_left]

theorem deriv_trigPrimitive (p q : ℕ) (L s : ℝ) :
    deriv (trigPrimitive p q L s) = trigDerivative p q L s := by
  funext t
  exact (hasDerivAt_trigPrimitive p q L s t).deriv

theorem hasDerivAt_trigDerivative_opposite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) :
    HasDerivAt (trigDerivative p q L s) (trigWeight p q L s) (s + Real.pi) := by
  have he : trigDerivative p q L s = fun t => trigWeight p q L t * Real.sin (s - t) :=
    funext (trigDerivative_eq_weight hq L s)
  rw [he]
  have hd := ((differentiable_trigWeight p q L) (s + Real.pi)).hasDerivAt.mul
    (((hasDerivAt_id (s + Real.pi)).const_sub s).sin)
  have harg : s - (s + Real.pi) = -Real.pi := by ring
  simpa [id, harg, trigWeight_add_pi hp hq] using hd

theorem trigPrimitive_second_deriv_opposite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) :
    deriv (deriv (trigPrimitive p q L s)) (s + Real.pi) = trigWeight p q L s := by
  rw [deriv_trigPrimitive]
  exact (hasDerivAt_trigDerivative_opposite hp hq L s).deriv

theorem trigPrimitive_second_deriv_opposite_pos {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) :
    0 < deriv (deriv (trigPrimitive p q L s)) (s + Real.pi) := by
  rw [trigPrimitive_second_deriv_opposite hp hq]
  exact trigWeight_pos hL hLpi hs

theorem trigPrimitive_critical_opposite_derivatives {p q : ℕ} {L s : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hL : 0 < L) (hLpi : L < Real.pi)
    (hs : s ∈ Ioo 0 L) (hphase : phaseIntegral p q L s = 0)
    (heq : trigInner p q L s = trigOuter p q L s) :
    trigPrimitive p q L s (s + Real.pi) = 0 ∧
      deriv (trigPrimitive p q L s) (s + Real.pi) = 0 ∧
        0 < deriv (deriv (trigPrimitive p q L s)) (s + Real.pi) := by
  refine ⟨(trigPrimitive_opposite_zero_iff hp hq hphase).mpr heq, ?_,
    trigPrimitive_second_deriv_opposite_pos hp hq hL hLpi hs⟩
  rw [deriv_trigPrimitive, trigDerivative_opposite_phase]

end
end BLN.Trigonometric
