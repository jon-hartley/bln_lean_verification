import BLN.CurveGeometry
import BLN.PhaseMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Harmonic content of products of shifted sines

The finite-dimensional harmonic claim in the geometric bridge is proved
by product-to-sum identities. Frequencies are signed integers so that
multiplication adds their bounds and their parity without exceptions.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set
open scoped BigOperators

def cosHarmonic (m : ℤ) : ℝ → ℝ := fun t => cos ((m : ℝ) * t)
def sinHarmonic (m : ℤ) : ℝ → ℝ := fun t => sin ((m : ℝ) * t)

@[simp] theorem cosHarmonic_zero : cosHarmonic 0 = fun _ => 1 := by
  funext t
  simp [cosHarmonic]

@[simp] theorem cosHarmonic_neg (m : ℤ) : cosHarmonic (-m) = cosHarmonic m := by
  funext t
  simp [cosHarmonic]

@[simp] theorem sinHarmonic_neg (m : ℤ) : sinHarmonic (-m) = -sinHarmonic m := by
  funext t
  simp [sinHarmonic]

def AllowedFrequency (n : ℕ) (m : ℤ) : Prop :=
  -(n : ℤ) ≤ m ∧ m ≤ n ∧ m % 2 = (n : ℤ) % 2

def harmonicSpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ m : ℤ, AllowedFrequency n m ∧
    (f = cosHarmonic m ∨ f = sinHarmonic m)}

theorem cosHarmonic_mem {n : ℕ} {m : ℤ} (hm : AllowedFrequency n m) :
    cosHarmonic m ∈ harmonicSpace n :=
  Submodule.subset_span ⟨m, hm, Or.inl rfl⟩

theorem sinHarmonic_mem {n : ℕ} {m : ℤ} (hm : AllowedFrequency n m) :
    sinHarmonic m ∈ harmonicSpace n :=
  Submodule.subset_span ⟨m, hm, Or.inr rfl⟩

theorem allowedFrequency_add {n m : ℕ} {a b : ℤ}
    (ha : AllowedFrequency n a) (hb : AllowedFrequency m b) :
    AllowedFrequency (n + m) (a + b) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  simp only [AllowedFrequency, Nat.cast_add]
  omega

theorem allowedFrequency_sub {n m : ℕ} {a b : ℤ}
    (ha : AllowedFrequency n a) (hb : AllowedFrequency m b) :
    AllowedFrequency (n + m) (a - b) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  simp only [AllowedFrequency, Nat.cast_add]
  omega

private theorem cos_mul_cos_harmonic (a b : ℤ) :
    cosHarmonic a * cosHarmonic b =
      (1 / 2 : ℝ) • (cosHarmonic (a + b) + cosHarmonic (a - b)) := by
  ext t
  simp only [cosHarmonic, Pi.mul_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
  ring

private theorem sin_mul_sin_harmonic (a b : ℤ) :
    sinHarmonic a * sinHarmonic b =
      (1 / 2 : ℝ) • (cosHarmonic (a - b) - cosHarmonic (a + b)) := by
  ext t
  simp only [sinHarmonic, cosHarmonic, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, add_mul, sub_mul, cos_add, cos_sub]
  ring

private theorem sin_mul_cos_harmonic (a b : ℤ) :
    sinHarmonic a * cosHarmonic b =
      (1 / 2 : ℝ) • (sinHarmonic (a + b) + sinHarmonic (a - b)) := by
  ext t
  simp only [sinHarmonic, cosHarmonic, Pi.mul_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, add_mul, sub_mul, sin_add, sin_sub]
  ring

private theorem cos_mul_sin_harmonic (a b : ℤ) :
    cosHarmonic a * sinHarmonic b =
      (1 / 2 : ℝ) • (sinHarmonic (a + b) - sinHarmonic (a - b)) := by
  ext t
  simp only [sinHarmonic, cosHarmonic, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, add_mul, sub_mul, sin_add, sin_sub]
  ring

/-- Multiplication adds the frequency bounds and parity. -/
theorem harmonicSpace_mul {n m : ℕ} {f g : ℝ → ℝ}
    (hf : f ∈ harmonicSpace n) (hg : g ∈ harmonicSpace m) :
    f * g ∈ harmonicSpace (n + m) := by
  induction hf using Submodule.span_induction generalizing g with
  | mem f hf =>
      rcases hf with ⟨a, ha, hf | hf⟩ <;> subst f
      · induction hg using Submodule.span_induction with
        | mem g hg =>
            rcases hg with ⟨b, hb, hg | hg⟩ <;> subst g
            · rw [cos_mul_cos_harmonic]
              exact (harmonicSpace _).smul_mem _ ((harmonicSpace _).add_mem
                (cosHarmonic_mem (allowedFrequency_add ha hb))
                (cosHarmonic_mem (allowedFrequency_sub ha hb)))
            · rw [cos_mul_sin_harmonic]
              exact (harmonicSpace _).smul_mem _ ((harmonicSpace _).sub_mem
                (sinHarmonic_mem (allowedFrequency_add ha hb))
                (sinHarmonic_mem (allowedFrequency_sub ha hb)))
        | zero => simp
        | add x y _ _ hx hy =>
            simpa only [mul_add] using (harmonicSpace (n + m)).add_mem hx hy
        | smul c x _ hx =>
            simpa only [mul_smul_comm] using (harmonicSpace (n + m)).smul_mem c hx
      · induction hg using Submodule.span_induction with
        | mem g hg =>
            rcases hg with ⟨b, hb, hg | hg⟩ <;> subst g
            · rw [sin_mul_cos_harmonic]
              exact (harmonicSpace _).smul_mem _ ((harmonicSpace _).add_mem
                (sinHarmonic_mem (allowedFrequency_add ha hb))
                (sinHarmonic_mem (allowedFrequency_sub ha hb)))
            · rw [sin_mul_sin_harmonic]
              exact (harmonicSpace _).smul_mem _ ((harmonicSpace _).sub_mem
                (cosHarmonic_mem (allowedFrequency_sub ha hb))
                (cosHarmonic_mem (allowedFrequency_add ha hb)))
        | zero => simp
        | add x y _ _ hx hy =>
            simpa only [mul_add] using (harmonicSpace (n + m)).add_mem hx hy
        | smul c x _ hx =>
            simpa only [mul_smul_comm] using (harmonicSpace (n + m)).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy =>
      simpa only [add_mul] using (harmonicSpace (n + m)).add_mem (hx hg) (hy hg)
  | smul c x _ hx =>
      simpa only [smul_mul_assoc] using (harmonicSpace (n + m)).smul_mem c (hx hg)

theorem shifted_sine_mem (s : ℝ) : (fun t => sin (t - s)) ∈ harmonicSpace 1 := by
  have h1 : AllowedFrequency 1 1 := by norm_num [AllowedFrequency]
  have h := (harmonicSpace 1).sub_mem
    ((harmonicSpace 1).smul_mem (cos s) (sinHarmonic_mem h1))
    ((harmonicSpace 1).smul_mem (sin s) (cosHarmonic_mem h1))
  convert h using 1
  ext t
  simp [sinHarmonic, cosHarmonic, sin_sub, mul_comm]

theorem shifted_sine_pow_mem (s : ℝ) (n : ℕ) :
    (fun t => sin (t - s) ^ n) ∈ harmonicSpace n := by
  induction n with
  | zero =>
      have h : cosHarmonic 0 ∈ harmonicSpace 0 := cosHarmonic_mem
        (show AllowedFrequency 0 0 by norm_num [AllowedFrequency])
      simpa only [pow_zero, cosHarmonic_zero] using h
  | succ n ih =>
      simpa only [pow_succ, Pi.mul_apply] using harmonicSpace_mul ih (shifted_sine_mem s)

/-- The nonconstant part of a raked polynomial, with the same coordinates
as the symmetric moment curve. -/
def rakedSum {k : ℕ} (a b : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
    b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * t))

def rakedHarmonicSpace (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ a b : Fin k → ℝ, ∀ t, f t = rakedSum a b t}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    intro t
    simp [rakedSum]
  add_mem' := by
    rintro f g ⟨a, b, hf⟩ ⟨c, d, hg⟩
    refine ⟨a + c, b + d, ?_⟩
    intro t
    simp only [Pi.add_apply, hf, hg, rakedSum, add_mul, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro c f ⟨a, b, hf⟩
    refine ⟨c • a, c • b, ?_⟩
    intro t
    simp only [Pi.smul_apply, smul_eq_mul, hf, rakedSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rakedSum_mem {k : ℕ} (a b : Fin k → ℝ) :
    rakedSum a b ∈ rakedHarmonicSpace k := ⟨a, b, fun _ => rfl⟩

theorem positive_cosHarmonic_mem_raked {k : ℕ} (j : Fin k) :
    cosHarmonic (2 * (j.val : ℤ) + 1) ∈ rakedHarmonicSpace k := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, 0, ?_⟩
  intro t
  simp [cosHarmonic, rakedSum]

theorem positive_sinHarmonic_mem_raked {k : ℕ} (j : Fin k) :
    sinHarmonic (2 * (j.val : ℤ) + 1) ∈ rakedHarmonicSpace k := by
  classical
  refine ⟨0, fun i => if i = j then 1 else 0, ?_⟩
  intro t
  simp [sinHarmonic, rakedSum]

theorem odd_frequency_index {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hm : AllowedFrequency (2 * k - 1) m) :
    ∃ j : Fin k, m = 2 * (j.val : ℤ) + 1 ∨ m = -(2 * (j.val : ℤ) + 1) := by
  rcases hm with ⟨hm0, hm1, hm2⟩
  have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  have hodd : m % 2 = 1 := by omega
  by_cases hpos : 0 ≤ m
  · have hnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hpos
    have hj : m.toNat / 2 < k := by omega
    exact ⟨⟨m.toNat / 2, hj⟩, Or.inl (by dsimp; omega)⟩
  · have hnat : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hj : (-m).toNat / 2 < k := by omega
    exact ⟨⟨(-m).toNat / 2, hj⟩, Or.inr (by dsimp; omega)⟩

/-- Signed odd frequencies below `2k` are exactly the curve's coordinates. -/
theorem odd_harmonicSpace_le_raked {k : ℕ} (hk : 1 ≤ k) :
    harmonicSpace (2 * k - 1) ≤ rakedHarmonicSpace k := by
  apply Submodule.span_le.mpr
  rintro f ⟨m, hm, hf | hf⟩ <;> subst f
  · obtain ⟨j, hj | hj⟩ := odd_frequency_index hk hm
    · rw [hj]
      exact positive_cosHarmonic_mem_raked j
    · rw [hj]
      rw [cosHarmonic_neg]
      exact positive_cosHarmonic_mem_raked j
  · obtain ⟨j, hj | hj⟩ := odd_frequency_index hk hm
    · rw [hj]
      exact positive_sinHarmonic_mem_raked j
    · rw [hj]
      rw [sinHarmonic_neg]
      exact (rakedHarmonicSpace k).neg_mem (positive_sinHarmonic_mem_raked j)

theorem continuous_rakedSum {k : ℕ} (a b : Fin k → ℝ) : Continuous (rakedSum a b) := by
  apply continuous_finset_sum
  intro j _
  exact (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id)))

/-- Integrating a nonzero odd harmonic stays in the raked harmonic space,
apart from the integration constant. -/
theorem hasDerivAt_raked_antiderivative {k : ℕ} (a b : Fin k → ℝ) (t : ℝ) :
    HasDerivAt
      (rakedSum (fun j => -b j / ((2 * j.val + 1 : ℕ) : ℝ))
        (fun j => a j / ((2 * j.val + 1 : ℕ) : ℝ)))
      (rakedSum a b t) t := by
  apply HasDerivAt.sum
  intro j _
  have hω : ((2 * j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc := (((hasDerivAt_id t).const_mul
    (((2 * j.val + 1 : ℕ) : ℝ))).cos).const_mul
      (-b j / ((2 * j.val + 1 : ℕ) : ℝ))
  have hs := (((hasDerivAt_id t).const_mul
    (((2 * j.val + 1 : ℕ) : ℝ))).sin).const_mul
      (a j / ((2 * j.val + 1 : ℕ) : ℝ))
  convert hc.add hs using 1
  simp only [id_eq, mul_one]
  field_simp
  ring

theorem integral_rakedSum {k : ℕ} (a b : Fin k → ℝ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, rakedSum a b u) =
      rakedSum (fun j => -b j / ((2 * j.val + 1 : ℕ) : ℝ))
        (fun j => a j / ((2 * j.val + 1 : ℕ) : ℝ)) t -
      rakedSum (fun j => -b j / ((2 * j.val + 1 : ℕ) : ℝ))
        (fun j => a j / ((2 * j.val + 1 : ℕ) : ℝ)) 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_raked_antiderivative a b x)
    ((continuous_rakedSum a b).intervalIntegrable 0 t)

/-- The concrete endpoint derivative has only the allowed odd harmonics. -/
theorem trigDerivative_mem_raked {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) : trigDerivative p q L s ∈ rakedHarmonicSpace (p + q) := by
  apply odd_harmonicSpace_le_raked (by omega : 1 ≤ p + q)
  have h := harmonicSpace_mul
    (harmonicSpace_mul (shifted_sine_pow_mem 0 (2 * p - 1))
      (shifted_sine_pow_mem L (2 * q - 1))) (shifted_sine_mem s)
  have hn : (2 * p - 1) + (2 * q - 1) + 1 = 2 * (p + q) - 1 := by omega
  rw [hn] at h
  convert h using 1
  ext t
  simp [trigDerivative]

/-- The actual integral primitive, rather than an abstract interpolation
object, is a raked polynomial in the curve's precise coordinates. -/
theorem trigPrimitive_raked_representation {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s : ℝ) :
    ∃ (c : ℝ) (a b : Fin (p + q) → ℝ),
      ∀ t, trigPrimitive p q L s t = Geometry.rakedPolynomial c a b t := by
  obtain ⟨a, b, hab⟩ := trigDerivative_mem_raked hp hq L s
  let A : Fin (p + q) → ℝ := fun j => -b j / ((2 * j.val + 1 : ℕ) : ℝ)
  let B : Fin (p + q) → ℝ := fun j => a j / ((2 * j.val + 1 : ℕ) : ℝ)
  refine ⟨-rakedSum A B 0, A, B, ?_⟩
  intro t
  calc
    trigPrimitive p q L s t = ∫ u in (0 : ℝ)..t, rakedSum a b u := by
      exact intervalIntegral.integral_congr (fun u _ => hab u)
    _ = rakedSum A B t - rakedSum A B 0 := integral_rakedSum a b t
    _ = Geometry.rakedPolynomial (-rakedSum A B 0) A B t := by
      simp only [Geometry.rakedPolynomial, rakedSum]
      ring

end

end BLN.Trigonometric
