import Support.Kernels.KernelDensityBounds
import Support.Kernels.KernelAnalytic

/-!
# Pulling kernels back along measure-preserving maps

The host and target measurable spaces are arbitrary. In particular, the map
need not be injective, and no countability or atomlessness hypothesis is used.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- Pull a symmetric kernel back along a map of host spaces. -/
def pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ) : SymmetricKernel Ω where
  val x y := K (f x) (f y)
  symm x y := K.symm (f x) (f y)

@[simp] theorem pullback_apply (K : SymmetricKernel Ξ) (f : Ω → Ξ) (x y : Ω) :
    K.pullback f x y = K (f x) (f y) := rfl

@[simp] theorem edgeValue_pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ)
    (x : V → Ω) (e : Sym2 V) :
    (K.pullback f).edgeValue x e = K.edgeValue (fun v => f (x v)) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

variable {Ω Ξ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A.e. strong measurability is preserved under a measure-preserving pullback. -/
theorem aestronglyMeasurable_kernel_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    AEStronglyMeasurable (fun z : Ω × Ω => K.pullback f z.1 z.2) (μ.prod μ) :=
  hK.comp_quasiMeasurePreserving (hf.prod hf).quasiMeasurePreserving

/-- The mean depends only on the law of the host map. -/
theorem kernelMean_pullback (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelMean μ (K.pullback f) = kernelMean ν K := by
  have hprod := hf.prod hf
  have hmap : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2)
      ((μ.prod μ).map (Prod.map f f)) := by rwa [hprod.map_eq]
  simpa only [kernelMean, SymmetricKernel.pullback_apply, hprod.map_eq] using
    (integral_map hprod.measurable.aemeasurable hmap).symm

/-- Every finite graph density is invariant under a measure-preserving host map. -/
theorem kernelDensity_pullback [Fintype V] (H : SimpleGraph V)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelDensity H μ (K.pullback f) = kernelDensity H ν K := by
  have hpi := measurePreserving_pi (fun _ : V => μ) (fun _ : V => ν) (fun _ => hf)
  have hmap : AEStronglyMeasurable (fun x : V → Ξ => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      ((Measure.pi (fun _ : V => μ)).map (fun x v => f (x v))) := by
    rw [hpi.map_eq]
    exact aestronglyMeasurable_edgeProduct H ν K hK
  simpa only [kernelDensity, SymmetricKernel.edgeValue_pullback, hpi.map_eq] using
    (integral_map hpi.measurable.aemeasurable hmap).symm

/-- Finite weighted kernels can be evaluated on any host with the prescribed label law. -/
theorem kernelDensity_pullback_finite [Fintype V] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) :
    kernelDensity H μ (K.pullback f) = finiteDensity H ν K := by
  rw [kernelDensity_pullback H μ ν.toMeasure hf K
    (measurable_of_countable _).aestronglyMeasurable, kernelDensity_toMeasure]

#print axioms kernelDensity_pullback
#print axioms kernelDensity_pullback_finite

end KNRSKernels
