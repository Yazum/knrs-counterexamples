import Support.Kernels.FiniteMeasure
import Support.Kernels.FinitePowers
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Homomorphism density on measurable probability spaces

The definition uses a genuine finite product measure on an arbitrary measurable
host space. The finite-space theorem below identifies it with the weighted
finite sum, including zero weights and the empty target vertex type.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Homomorphism density as a Bochner integral over all vertex assignments.
The definition itself does not require a probability measure or kernel regularity. -/
noncomputable def kernelDensity (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) : ℝ :=
  ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, K.edgeValue x e ∂Measure.pi (fun _ : V => μ)

@[simp] theorem kernelDensity_const (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) :
    kernelDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  simp

@[simp] theorem kernelDensity_bot (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) : kernelDensity (⊥ : SimpleGraph V) μ K = 1 := by
  simp [kernelDensity, SimpleGraph.edgeFinset]

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

/-- The measure associated to the finite independent power is Mathlib's product measure. -/
theorem toMeasure_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    (μ.power I).toMeasure = Measure.pi (fun _ : I => μ.toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [(μ.power I).toMeasure_singleton, power_weight, Measure.pi_singleton]
  simp only [μ.toMeasure_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg (x i))

end FiniteProbability

/-- On finite discrete probability spaces the integral density is exactly the
previous finite weighted density. No positivity or Markov hypothesis on the kernel is needed. -/
theorem kernelDensity_toMeasure [Fintype Ω] [MeasurableSingletonClass Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelDensity H μ.toMeasure K = finiteDensity H μ K := by
  unfold kernelDensity
  rw [← μ.toMeasure_power V, (μ.power V).integral_toMeasure]
  rfl

#print axioms kernelDensity_const
#print axioms FiniteProbability.toMeasure_power
#print axioms kernelDensity_toMeasure

end KNRSKernels
