import Support.Kernels.FinitePositivity
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite probabilities as Mathlib measures

The measure is constructed through `PMF.ofFintype`. On a finite measurable
space with measurable singletons, every real function has exactly the
weighted integral used by the finite-kernel layer. Zero weights are allowed.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels
namespace FiniteProbability

variable {Ω Λ : Type*} [Fintype Ω]

/-- The Mathlib probability mass function associated to the real weights. -/
noncomputable def toPMF (μ : FiniteProbability Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (μ.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.total]
    exact ENNReal.ofReal_one)

@[simp] theorem toPMF_apply (μ : FiniteProbability Ω) (x : Ω) :
    μ.toPMF x = ENNReal.ofReal (μ.weight x) := rfl

/-- The probability measure associated to the finite weights. -/
noncomputable def toMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) : Measure Ω :=
  μ.toPMF.toMeasure

instance toMeasure_isProbabilityMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) :
    IsProbabilityMeasure μ.toMeasure := by
  change IsProbabilityMeasure μ.toPMF.toMeasure
  infer_instance

section Discrete

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

@[simp] theorem toMeasure_singleton (μ : FiniteProbability Ω) (x : Ω) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weight x) := by
  exact μ.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)

theorem toMeasure_eq_sum_dirac (μ : FiniteProbability Ω) :
    μ.toMeasure = ∑ x, ENNReal.ofReal (μ.weight x) • Measure.dirac x := by
  simpa only [Measure.sum_fintype, μ.toMeasure_singleton] using
    (Measure.sum_smul_dirac μ.toMeasure).symm

theorem integrable_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    Integrable f μ.toMeasure := Integrable.of_finite

/-- The Bochner integral is exactly the finite weighted integral. -/
theorem integral_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.integral f := by
  simp only [toMeasure, PMF.integral_eq_sum, toPMF_apply,
    ENNReal.toReal_ofReal (μ.nonneg _), smul_eq_mul, integral]

section Product

variable [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

@[simp] theorem toMeasure_prod_singleton (μ : FiniteProbability Ω)
    (ν : FiniteProbability Λ) (x : Ω) (y : Λ) :
    (μ.toMeasure.prod ν.toMeasure) {(x, y)} =
      ENNReal.ofReal (μ.weight x * ν.weight y) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    μ.toMeasure_singleton, ν.toMeasure_singleton, ENNReal.ofReal_mul (μ.nonneg x)]

/-- Integration over the product measure is the double weighted sum. -/
theorem integral_prod_toMeasure (μ : FiniteProbability Ω) (ν : FiniteProbability Λ)
    (f : Ω × Λ → ℝ) :
    ∫ z, f z ∂(μ.toMeasure.prod ν.toMeasure) =
      ∑ x, ∑ y, μ.weight x * ν.weight y * f (x, y) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, measureReal_def, toMeasure_prod_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (μ.nonneg _) (ν.nonneg _)), smul_eq_mul]

end Product

/-- The finite kernel mean agrees with its integral on the host square. -/
theorem integral_kernel_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    ∫ z : Ω × Ω, K z.1 z.2 ∂(μ.toMeasure.prod μ.toMeasure) = μ.mean K := by
  rw [μ.integral_prod_toMeasure μ]
  rfl

end Discrete

end FiniteProbability

#print axioms FiniteProbability.toMeasure_isProbabilityMeasure
#print axioms FiniteProbability.integral_toMeasure
#print axioms FiniteProbability.integral_prod_toMeasure

end KNRSKernels
