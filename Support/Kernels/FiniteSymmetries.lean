import Support.Kernels.FiniteKernels
import Mathlib.Tactic.Positivity

/-!
# Finite transitive kernel tests

This proves the row-normalization part of the coordinate-type argument.
Transitivity is expressed by actual permutations preserving the kernel.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Uniform probability on a finite nonempty set. -/
noncomputable def uniform [Nonempty Ω] : FiniteProbability Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp [Fintype.card_ne_zero]

@[simp] theorem uniform_weight [Nonempty Ω] (x : Ω) :
    (uniform : FiniteProbability Ω).weight x = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- One row integral with respect to a finite probability measure. -/
def row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (x : Ω) : ℝ :=
  ∑ y, μ.weight y * K x y

theorem mean_eq_sum_weight_mul_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.mean K = ∑ x, μ.weight x * μ.row K x := by
  simp only [mean, row, Finset.mul_sum, mul_assoc]

theorem row_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (c : ℝ) (x : Ω) :
    μ.row (K.scale c) x = c * μ.row K x := by
  simp only [row, SymmetricKernel.scale_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

end FiniteProbability

namespace SymmetricKernel

variable {Ω : Type*} [Fintype Ω]

/-- The full kernel automorphism group acts transitively on the states. -/
def IsTransitive (K : SymmetricKernel Ω) : Prop :=
  ∀ x y, ∃ e : Ω ≃ Ω, e x = y ∧ ∀ a b, K (e a) (e b) = K a b

theorem IsTransitive.uniform_rows_eq [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x y : Ω) :
    FiniteProbability.uniform.row K x = FiniteProbability.uniform.row K y := by
  obtain ⟨e, he, hpres⟩ := hK x y
  calc
    FiniteProbability.uniform.row K x =
        ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K x z := rfl
    _ = ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K y (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← he, hpres]
    _ = FiniteProbability.uniform.row K y :=
      Equiv.sum_comp e (fun z => (Fintype.card Ω : ℝ)⁻¹ * K y z)

theorem IsTransitive.uniform_mean_eq_row [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x : Ω) :
    FiniteProbability.uniform.mean K = FiniteProbability.uniform.row K x := by
  rw [FiniteProbability.mean_eq_sum_weight_mul_row]
  calc
    (∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K y) =
        ∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K x := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hK.uniform_rows_eq y x]
    _ = FiniteProbability.uniform.row K x := by
      rw [← Finset.sum_mul, FiniteProbability.total, one_mul]

theorem IsTransitive.normalize_isMarkov [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (hm : FiniteProbability.uniform.mean K ≠ 0) :
    FiniteProbability.uniform.IsMarkov
      (K.scale (FiniteProbability.uniform.mean K)⁻¹) := by
  intro x _
  change FiniteProbability.uniform.row
    (K.scale (FiniteProbability.uniform.mean K)⁻¹) x = 1
  rw [FiniteProbability.row_scale, ← hK.uniform_mean_eq_row x, inv_mul_cancel₀ hm]

omit [Fintype Ω] in
theorem IsTransitive.scale {K : SymmetricKernel Ω} (hK : K.IsTransitive) (c : ℝ) :
    (K.scale c).IsTransitive := by
  intro x y
  obtain ⟨e, he, hpres⟩ := hK x y
  exact ⟨e, he, fun a b => congrArg (c * ·) (hpres a b)⟩

end SymmetricKernel

end KNRSKernels
