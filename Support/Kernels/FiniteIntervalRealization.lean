import Support.Kernels.FiniteMeasure
import Mathlib.Probability.Kernel.Representation

/-!
# Realizing finite probabilities on the unit interval

Mathlib equips `unitInterval` with the restriction of real Lebesgue measure
to the closed unit interval, of total mass one. Its probability representation
theorem applies to finite spaces because their measurable singletons make
them discrete standard Borel spaces. Nonemptiness follows from total mass one;
zero weights require no special treatment.
-/

open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Every finite probability is the law of a measurable label on the standard unit interval. -/
theorem exists_measurePreserving_from_unitInterval (μ : FiniteProbability Ω) :
    ∃ f : unitInterval → Ω, MeasurePreserving f volume μ.toMeasure := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ.toMeasure
  obtain ⟨f, hf, hmap⟩ := μ.toMeasure.exists_measurable_map_eq
  exact ⟨f, hf, hmap⟩

end KNRSKernels
