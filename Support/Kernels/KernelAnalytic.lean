import Support.Kernels.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel quadratic forms on probability spaces

These definitions use arbitrary measurable probability spaces and an already
chosen pointwise symmetric kernel representative. `KernelRepresentatives.lean`
constructs this representative from an almost-everywhere symmetric kernel.
The finite comparison theorems below assume measurable singletons and allow
zero probability weights.
-/

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral of a symmetric kernel over the host square. -/
noncomputable def kernelMean (μ : Measure Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∫ z : Ω × Ω, K z.1 z.2 ∂μ.prod μ

/-- Nonnegativity of the kernel quadratic form on real `L²` functions. -/
def KernelPSD (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ f : Ω → ℝ, MemLp f 2 μ →
    0 ≤ ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ

/-- Row integrals are one almost everywhere with respect to the host measure. -/
def KernelMarkov (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = 1

/-- Bounded, nonnegative, PSD kernels in the chosen symmetric representative. -/
structure AdmissibleKernel (μ : Measure Ω) (K : SymmetricKernel Ω) : Prop where
  bounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)
  nonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2
  psd : KernelPSD μ K

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Essential boundedness makes the kernel integrable; Fubini then uses the Markov rows. -/
theorem kernelMean_eq_one (K : SymmetricKernel Ω)
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) : kernelMean μ K = 1 := by
  have hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ) :=
    MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hbounded
  rw [kernelMean, MeasureTheory.integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae hMarkov
    _ = 1 := by simp

@[simp] theorem kernelMean_const (c : ℝ) :
    kernelMean μ (SymmetricKernel.const c) = c := by
  simp only [kernelMean, SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- A nonnegative constant kernel has a nonnegative quadratic form. -/
theorem kernelPSD_const (c : ℝ) (hc : 0 ≤ c) :
    KernelPSD μ (SymmetricKernel.const c) := by
  intro f _
  simp only [SymmetricKernel.const_apply]
  have hfun : (fun z : Ω × Ω => f z.1 * c * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * f z.2)) := by
    funext z
    ring
  rw [hfun, integral_const_mul, integral_prod_mul]
  exact mul_nonneg hc (mul_self_nonneg _)

theorem admissibleKernel_const (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (SymmetricKernel.const c) where
  bounded := memLp_const c
  nonneg := Filter.Eventually.of_forall fun _ => hc
  psd := kernelPSD_const μ c hc

theorem kernelMarkov_one : KernelMarkov μ (SymmetricKernel.const 1) := by
  unfold KernelMarkov
  filter_upwards [] with x
  simp only [SymmetricKernel.const_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

end Probability

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- Every real function on the finite discrete host belongs to every `Lᵖ` space. -/
theorem memLp_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ x, ‖f x‖)
  apply Filter.Eventually.of_forall
  intro x
  exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

/-- The integral quadratic form is exactly the finite weighted bilinear form. -/
theorem integral_quadratic_toMeasure (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (f : Ω → ℝ) :
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * f z.2 ∂μ.toMeasure.prod μ.toMeasure) =
      μ.bilinear K f f := by
  rw [μ.integral_prod_toMeasure μ]
  unfold bilinear
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Analytic PSD and finite weighted PSD coincide without positive-weight assumptions. -/
theorem kernelPSD_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelPSD μ.toMeasure K ↔ μ.IsPSD K := by
  rw [μ.isPSD_iff_bilinear_nonneg K]
  constructor
  · intro h f
    have hf := h f (μ.memLp_toMeasure f 2)
    rwa [μ.integral_quadratic_toMeasure K f] at hf
  · intro h f _
    rw [μ.integral_quadratic_toMeasure K f]
    exact h f

@[simp] theorem kernelMean_toMeasure (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelMean μ.toMeasure K = μ.mean K :=
  μ.integral_kernel_toMeasure K

/-- Almost-everywhere Markov normalization is exactly normalization on positive-mass states. -/
theorem kernelMarkov_toMeasure_iff (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    KernelMarkov μ.toMeasure K ↔ μ.IsMarkov K := by
  unfold KernelMarkov
  rw [ae_iff_of_countable]
  simp only [μ.toMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
  constructor
  · intro h x hx
    have hi := h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))
    rw [μ.integral_toMeasure] at hi
    exact hi
  · intro h x hx
    rw [μ.integral_toMeasure]
    exact h x (ne_of_gt hx)

end FiniteProbability

end KNRSKernels
