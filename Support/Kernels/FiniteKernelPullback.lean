import Support.Kernels.KernelPullback
import Support.Kernels.FiniteAveraging

/-!
# Pulling finite weighted kernels back to arbitrary probability spaces

The integral of a test function over each label fiber, divided by that label's
weight, gives a finite test vector. Null fibers have zero integral, so this
construction preserves weighted quadratic forms without positive-weight
assumptions.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype Ξ] [MeasurableSingletonClass Ξ]

/-- Every finite kernel has a bounded pullback, for every finite `Lᵖ` exponent or `∞`. -/
theorem memLp_kernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (p : ℝ≥0∞) :
    MemLp (fun z : Ω × Ω => K.pullback f z.1 z.2) p (μ.prod μ) := by
  apply MemLp.of_bound
    (aestronglyMeasurable_kernel_pullback μ ν.toMeasure hf K
      (measurable_of_finite _).aestronglyMeasurable)
    (∑ i : Ξ × Ξ, ‖K i.1 i.2‖)
  exact Filter.Eventually.of_forall fun z =>
    Finset.single_le_sum (fun i _ => norm_nonneg (K i.1 i.2))
      (Finset.mem_univ (f z.1, f z.2))

/-- A pair of integrable test functions can be multiplied against a finite pullback. -/
theorem integrable_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun z : Ω × Ω => g z.1 * K.pullback f z.1 z.2 * h z.2) (μ.prod μ) := by
  have hi := (hg.mul_prod hh).mul_of_top_left (memLp_kernel_pullback_finite μ ν hf K ∞)
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Fiber means of a test function, retaining the coordinates of weight zero. -/
noncomputable def fiberTestVector (μ : Measure Ω) (ν : FiniteProbability Ξ)
    (f : Ω → Ξ) (g : Ω → ℝ) (i : Ξ) : ℝ :=
  (∫ x in f ⁻¹' {i}, g x ∂μ) / ν.weight i

theorem weight_mul_fiberTestVector (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (g : Ω → ℝ) (i : Ξ) :
    ν.weight i * fiberTestVector μ ν f g i = ∫ x in f ⁻¹' {i}, g x ∂μ := by
  by_cases hi : ν.weight i = 0
  · have hn : μ (f ⁻¹' {i}) = 0 := by
      rw [hf.measure_preimage (measurableSet_singleton i).nullMeasurableSet,
        ν.toMeasure_singleton, hi,
        ENNReal.ofReal_zero]
    simp only [fiberTestVector, hi, zero_mul, Measure.restrict_eq_zero.2 hn,
      integral_zero_measure]
  · exact mul_div_cancel₀ _ hi

/-- The pullback bilinear form equals the finite weighted form on fiber means. -/
theorem integral_bilinear_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ z : Ω × Ω, g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
      ν.bilinear K (fiberTestVector μ ν f g) (fiberTestVector μ ν f h) := by
  rw [integral_eq_sum_fibers (μ.prod μ) (c := Prod.map f f)
    (hf.measurable.prodMap hf.measurable) _
    (integrable_bilinear_pullback_finite μ ν hf K g h hg hh), Fintype.sum_prod_type]
  unfold FiniteProbability.bilinear
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hcell : (Prod.map f f) ⁻¹' {(i, j)} = (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}) := by
    ext z
    simp [Prod.map, Prod.mk.injEq]
  rw [hcell]
  calc
    (∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}),
        g z.1 * K.pullback f z.1 z.2 * h z.2 ∂μ.prod μ) =
        ∫ z in (f ⁻¹' {i}) ×ˢ (f ⁻¹' {j}), (g z.1 * K i j) * h z.2 ∂μ.prod μ := by
      apply setIntegral_congr_fun ((hf.measurable (measurableSet_singleton i)).prod
        (hf.measurable (measurableSet_singleton j)))
      intro z hz
      simp only [SymmetricKernel.pullback_apply, show f z.1 = i from hz.1,
        show f z.2 = j from hz.2]
    _ = (∫ x in f ⁻¹' {i}, g x ∂μ) * K i j * (∫ y in f ⁻¹' {j}, h y ∂μ) := by
      rw [← Measure.prod_restrict, integral_prod_mul (fun x => g x * K i j) h,
        integral_mul_const]
    _ = ν.weight i * fiberTestVector μ ν f g i * K i j *
        ν.weight j * fiberTestVector μ ν f h j := by
      rw [← weight_mul_fiberTestVector μ ν hf g i,
        ← weight_mul_fiberTestVector μ ν hf h j]
      ring

/-- Finite weighted PSD is preserved by a measure-preserving pullback. -/
theorem kernelPSD_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hPSD : ν.IsPSD K) : KernelPSD μ (K.pullback f) := by
  intro g hg
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg
  rw [integral_bilinear_pullback_finite μ ν hf K g g hg1 hg1]
  exact ((ν.isPSD_iff_bilinear_nonneg K).1 hPSD) _

/-- Support-wise finite Markov normalization becomes almost-everywhere normalization. -/
theorem kernelMarkov_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hMarkov : ν.IsMarkov K) : KernelMarkov μ (K.pullback f) := by
  have hrows := hf.quasiMeasurePreserving.ae ((ν.kernelMarkov_toMeasure_iff K).2 hMarkov)
  filter_upwards [hrows] with x hx
  have hm : AEStronglyMeasurable (fun j => K (f x) j) (μ.map f) :=
    (measurable_of_finite _).aestronglyMeasurable
  have hi := (integral_map hf.measurable.aemeasurable hm).symm
  rw [hf.map_eq] at hi
  exact hi.trans hx

omit [MeasurableSingletonClass Ξ] in
/-- Nonnegativity transfers even when it is assumed only almost everywhere on the finite host. -/
theorem kernel_nonneg_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ)
    (hK : ∀ᵐ z : Ξ × Ξ ∂ν.toMeasure.prod ν.toMeasure, 0 ≤ K z.1 z.2) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K.pullback f z.1 z.2 :=
  (hf.prod hf).quasiMeasurePreserving.ae hK

/-- A finite nonnegative PSD kernel gives an admissible kernel on any prescribed host law. -/
theorem admissibleKernel_pullback_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : ∀ i j, 0 ≤ K i j) (hPSD : ν.IsPSD K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := Filter.Eventually.of_forall fun z => hK (f z.1) (f z.2)
  psd := kernelPSD_pullback_finite μ ν hf K hPSD

/-- The analytic admissible-kernel interface also pulls back from a finite host. -/
theorem admissibleKernel_pullback_of_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) (hK : AdmissibleKernel ν.toMeasure K) :
    AdmissibleKernel μ (K.pullback f) where
  bounded := memLp_kernel_pullback_finite μ ν hf K ∞
  nonneg := kernel_nonneg_pullback_finite μ ν hf K hK.nonneg
  psd := kernelPSD_pullback_finite μ ν hf K ((ν.kernelPSD_toMeasure_iff K).1 hK.psd)

#print axioms integral_bilinear_pullback_finite
#print axioms kernelPSD_pullback_finite
#print axioms kernelMarkov_pullback_finite
#print axioms admissibleKernel_pullback_of_finite

end KNRSKernels
