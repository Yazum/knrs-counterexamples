import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two distinct coordinates of a finite product probability

No countable-generation, standard Borel, or atomlessness assumption is imposed
on the host measurable space. The coordinate projections are independent
under the finite product measure.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

/-- Two distinct coordinates have exactly the product law of the host measure. -/
theorem measurePreserving_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) :
    MeasurePreserving (fun x : V → Ω => (x u, x v))
      (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
  have hindep : iIndepFun (fun i (x : V → Ω) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply u).prodMk (measurable_pi_apply v), ?_⟩
  have hmap := (hindep.indepFun huv).map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : V => μ) u).map_eq,
    (measurePreserving_eval (fun _ : V => μ) v).map_eq] using hmap

/-- Any almost-everywhere property on the host square pulls back to distinct coordinates. -/
theorem ae_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {p : Ω × Ω → Prop}
    (hp : ∀ᵐ z ∂μ.prod μ, p z) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ), p (x u, x v) :=
  (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving.ae hp

theorem aestronglyMeasurable_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {f : Ω × Ω → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => f (x u, x v))
      (Measure.pi (fun _ : V => μ)) :=
  hf.comp_quasiMeasurePreserving
    (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving

/-- The pullback along two distinct coordinates preserves the integral. -/
theorem integral_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) (f : Ω × Ω → ℝ)
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    ∫ x : V → Ω, f (x u, x v) ∂Measure.pi (fun _ : V => μ) =
      ∫ z, f z ∂μ.prod μ := by
  have hcoord := measurePreserving_coordinatePair μ u v huv
  have hfmap : AEStronglyMeasurable f
      ((Measure.pi (fun _ : V => μ)).map (fun x : V → Ω => (x u, x v))) := by
    rwa [hcoord.map_eq]
  simpa only [hcoord.map_eq] using
    (MeasureTheory.integral_map hcoord.measurable.aemeasurable hfmap).symm

#print axioms measurePreserving_coordinatePair
#print axioms ae_coordinatePair
#print axioms integral_coordinatePair

end KNRSKernels
