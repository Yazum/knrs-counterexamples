import Support.Kernels.KernelDensity
import Support.Kernels.CoordinateMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Almost-everywhere invariance and boundedness of graph densities

Every edge uses two distinct vertex variables. This is why an a.e. statement
on the host square suffices, without any assumptions about the diagonal.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem ae_edgeValue_congr (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    (fun x : V → Ω => K.edgeValue x e) =ᵐ[Measure.pi (fun _ : V => μ)]
      (fun x => L.edgeValue x e) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hKL

theorem aestronglyMeasurable_edgeValue (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    AEStronglyMeasurable (fun x : V → Ω => K.edgeValue x e) (Measure.pi (fun _ : V => μ)) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact aestronglyMeasurable_coordinatePair μ u v huv hK

theorem aestronglyMeasurable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) :=
  H.edgeFinset.aestronglyMeasurable_fun_prod (fun e he =>
    aestronglyMeasurable_edgeValue H μ K hK e he)

theorem kernelDensity_congr_ae (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L : SymmetricKernel Ω)
    (hKL : (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] (fun z => L z.1 z.2)) :
    kernelDensity H μ K = kernelDensity H μ L := by
  apply integral_congr_ae
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_congr H μ K L hKL e he)] with x hx
  exact Finset.prod_congr rfl hx

theorem ae_edgeValue_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M)
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), |K.edgeValue x e| ≤ M := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact ae_coordinatePair μ u v huv hK

theorem ae_edgeProduct_bound (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      |∏ e ∈ H.edgeFinset, K.edgeValue x e| ≤ M ^ H.edgeSet.ncard := by
  filter_upwards [(H.edgeFinset.eventually_all).2
    (fun e he => ae_edgeValue_bound H μ K M hK e he)] with x hx
  rw [Finset.abs_prod]
  calc
    (∏ e ∈ H.edgeFinset, |K.edgeValue x e|) ≤ ∏ _e ∈ H.edgeFinset, M :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) hx
    _ = M ^ H.edgeSet.ncard := by
      rw [Finset.prod_const]
      exact congrArg (M ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

theorem integrable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (M : ℝ) (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    Integrable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) := by
  apply (MemLp.of_bound (p := 1) (aestronglyMeasurable_edgeProduct H μ K hK)
    (M ^ H.edgeSet.ncard) ?_).integrable le_rfl
  simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound

theorem kernelDensity_nonneg (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (hK : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    0 ≤ kernelDensity H μ K := by
  apply integral_nonneg_of_ae
  have he (e : Sym2 V) (he : e ∈ H.edgeFinset) :
      ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ), 0 ≤ K.edgeValue x e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := H.ne_of_adj (by simpa using he)
      exact ae_coordinatePair μ u v huv hK
  filter_upwards [(H.edgeFinset.eventually_all).2 he] with x hx
  exact Finset.prod_nonneg hx

theorem abs_kernelDensity_le (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (M : ℝ)
    (hbound : ∀ᵐ z : Ω × Ω ∂μ.prod μ, |K z.1 z.2| ≤ M) :
    |kernelDensity H μ K| ≤ M ^ H.edgeSet.ncard := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : V => μ))
    (show ∀ᵐ x : V → Ω ∂Measure.pi (fun _ : V => μ),
      ‖∏ e ∈ H.edgeFinset, K.edgeValue x e‖ ≤ M ^ H.edgeSet.ncard by
        simpa only [Real.norm_eq_abs] using ae_edgeProduct_bound H μ K M hbound)
  simpa only [kernelDensity, Real.norm_eq_abs, probReal_univ, mul_one] using h

end KNRSKernels
