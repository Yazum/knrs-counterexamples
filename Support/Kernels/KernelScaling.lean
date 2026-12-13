import Support.Kernels.KernelDensity
import Support.Kernels.KernelAnalytic

/-!
# Scaling kernels and subtracting constant kernels

Density scaling holds for every real scalar, including zero and for graphs
without edges. Subtraction of a constant kernel subtracts a rank-one form.
-/

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant kernel `pJ`. -/
def subConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω where
  val x y := K x y - p
  symm x y := congrArg (fun a => a - p) (K.symm x y)

@[simp] theorem subConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.subConst p x y = K x y - p := rfl

/-- Add the constant kernel `pJ`. -/
def addConst (K : SymmetricKernel Ω) (p : ℝ) : SymmetricKernel Ω := K.subConst (-p)

@[simp] theorem addConst_apply (K : SymmetricKernel Ω) (p : ℝ) (x y : Ω) :
    K.addConst p x y = K x y + p := by simp only [addConst, subConst_apply, sub_neg_eq_add]

end SymmetricKernel

variable {Ω V : Type*} [MeasurableSpace Ω]

theorem kernelMean_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (c : ℝ) :
    kernelMean μ (K.scale c) = c * kernelMean μ K := by
  simp only [kernelMean, SymmetricKernel.scale_apply, integral_const_mul]

theorem kernelDensity_scale [Fintype V] (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    kernelDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * kernelDensity H μ K := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const, integral_const_mul]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]

theorem memLp_kernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) p (μ.prod μ)) (c : ℝ) :
    MemLp (fun z : Ω × Ω => K.scale c z.1 z.2) p (μ.prod μ) := hK.const_mul c

theorem kernelPSD_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : KernelPSD μ K) (c : ℝ) (hc : 0 ≤ c) : KernelPSD μ (K.scale c) := by
  intro f hf
  have hfun : (fun z : Ω × Ω => f z.1 * K.scale c z.1 z.2 * f z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * f z.2)) := by
    funext z
    simp only [SymmetricKernel.scale_apply]
    ring
  rw [hfun, integral_const_mul]
  exact mul_nonneg hc (hK f hf)

theorem admissibleKernel_scale (μ : Measure Ω) (K : SymmetricKernel Ω)
    (hK : AdmissibleKernel μ K) (c : ℝ) (hc : 0 ≤ c) :
    AdmissibleKernel μ (K.scale c) where
  bounded := memLp_kernel_scale μ K ∞ hK.bounded c
  nonneg := hK.nonneg.mono fun _ hz => mul_nonneg hc hz
  psd := kernelPSD_scale μ K hK.psd c hc

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem memLp_kernel_subConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.subConst p z.1 z.2) q (μ.prod μ) :=
  hK.sub (memLp_const p)

theorem memLp_kernel_addConst (K : SymmetricKernel Ω) (q : ℝ≥0∞)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) q (μ.prod μ)) (p : ℝ) :
    MemLp (fun z : Ω × Ω => K.addConst p z.1 z.2) q (μ.prod μ) :=
  memLp_kernel_subConst μ K q hK (-p)

theorem kernelMean_subConst (K : SymmetricKernel Ω)
    (hK : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (p : ℝ) :
    kernelMean μ (K.subConst p) = kernelMean μ K - p := by
  simp only [kernelMean, SymmetricKernel.subConst_apply]
  rw [integral_sub hK (integrable_const p)]
  simp

omit [IsProbabilityMeasure μ] in
/-- Bounded kernels act integrably on pairs of integrable test functions. -/
theorem integrable_bilinear_of_bounded (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hi := (hf.mul_prod hg).mul_of_top_left hK
  convert hi using 1
  funext z
  simp only [Pi.mul_apply]
  ring

/-- Subtracting `pJ` subtracts `p` times the product of the two test integrals. -/
theorem integral_bilinear_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ z : Ω × Ω, f z.1 * K.subConst p z.1 z.2 * g z.2 ∂μ.prod μ) =
      (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) -
        p * (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := by
  have hfun : (fun z : Ω × Ω => f z.1 * K.subConst p z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - p * (f z.1 * g z.2)) := by
    funext z
    simp only [SymmetricKernel.subConst_apply]
    ring
  rw [hfun, integral_sub (integrable_bilinear_of_bounded μ K hK f g hf hg)
    ((hf.mul_prod hg).const_mul p), integral_const_mul, integral_prod_mul]
  ring

/-- Adding a nonnegative constant to a bounded PSD kernel preserves PSD. -/
theorem kernelPSD_addConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (p : ℝ) (hp : 0 ≤ p) : KernelPSD μ (K.addConst p) := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  rw [SymmetricKernel.addConst, integral_bilinear_subConst μ K hK (-p) f f hf1 hf1]
  simpa only [neg_mul, sub_neg_eq_add, mul_assoc] using
    add_nonneg (hPSD f hf) (mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ)))

/-- Centered positivity implies positivity after restoring a nonnegative constant. -/
theorem kernelPSD_of_subConst (K : SymmetricKernel Ω)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (p : ℝ) (hp : 0 ≤ p) (hPSD : KernelPSD μ (K.subConst p)) : KernelPSD μ K := by
  intro f hf
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hi := hPSD f hf
  rw [integral_bilinear_subConst μ K hK p f f hf1 hf1] at hi
  have hn : 0 ≤ p * (∫ x, f x ∂μ) * (∫ y, f y ∂μ) := by
    simpa only [mul_assoc] using mul_nonneg hp (mul_self_nonneg (∫ x, f x ∂μ))
  exact hn.trans (sub_nonneg.mp hi)

end Probability

#print axioms kernelDensity_scale
#print axioms integral_bilinear_subConst
#print axioms kernelPSD_addConst
#print axioms kernelPSD_of_subConst

end KNRSKernels
