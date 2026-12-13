import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the polynomial loss from type-class testing

The type-class argument compares every positive
tensor power up to a polynomial factor. The lemmas below remove that factor.
They allow zero bases and, in the first form, any fixed nonnegative prefactor.
-/

namespace KNRSKernels

open Filter
open scoped Topology

/-- The mass of a type class does not cost anything after isolated vertices
are removed: its vertex exponent is at most twice its edge exponent. -/
theorem type_mass_power_bound {u c d : ℝ} {n m : ℕ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hc : 0 ≤ c) (hnm : n ≤ 2 * m)
    (hcd : c ^ m ≤ d) : (u ^ 2 * c) ^ m ≤ u ^ n * d := by
  rw [mul_pow, ← pow_mul]
  calc
    u ^ (2 * m) * c ^ m ≤ u ^ n * c ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu hu₁ hnm) (pow_nonneg hc m)
    _ ≤ u ^ n * d := mul_le_mul_of_nonneg_left hcd (pow_nonneg hu n)

/-- A fixed polynomial loss cannot reverse the order of exponential bases.
The estimate need only hold eventually. No positivity of `a` is required. -/
theorem le_of_eventually_pow_le_polynomial_mul_pow
    {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a ^ n ≤ C * ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hratio₀ : 0 ≤ b / a := div_nonneg hb ha.le
  have hratio₁ : b / a < 1 := (div_lt_one ha).2 hba
  have hlim : Tendsto
      (fun n : ℕ => C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one d hratio₀ hratio₁).const_mul (C * 2 ^ d)
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 ≤ C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
    have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    have hshift : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hnormalized : 1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := by
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos ha n)).2
      simpa only [one_mul] using hn
    calc
      1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := hnormalized
      _ ≤ C * (2 * (n : ℝ)) ^ d * (b / a) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hshift d) hC)
          (pow_nonneg hratio₀ n)
      _ = C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
        rw [mul_pow]
        ring
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hbound
  norm_num at hbad

/-- The all-positive-integer version used after taking coordinate type classes. -/
theorem le_of_pow_le_polynomial_mul_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  apply le_of_eventually_pow_le_polynomial_mul_pow hb (show (0 : ℝ) ≤ 1 by norm_num) d
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [one_mul] using h n (lt_of_lt_of_le Nat.zero_lt_one hn)

/-- The denominator form occurring in the source's type-class estimate. -/
theorem le_of_pow_div_polynomial_le_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n / ((n : ℝ) + 1) ^ d ≤ b ^ n) :
    a ≤ b := by
  apply le_of_pow_le_polynomial_mul_pow hb d
  intro n hn
  have hdenom : 0 < ((n : ℝ) + 1) ^ d := pow_pos (by positivity) d
  simpa only [mul_comm] using (div_le_iff₀ hdenom).1 (h n hn)

end KNRSKernels
