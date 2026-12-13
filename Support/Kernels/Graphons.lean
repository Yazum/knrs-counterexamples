import Support.Kernels.KernelScaling
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Graphons and the regular-KNRS property

These definitions follow the fixed source's introduction (equations `local`
and `rknrs`). Regularity concerns the host graphon, not the degrees of the
finite graph. We use the already chosen symmetric representative and express
measurability and the graphon range up to almost-everywhere equality.

The implication from centered PSD to local density is indicator testing. The
reverse implication is not asserted in this module.
-/

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace KNRSKernels

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- The host kernel has row integral `p` almost everywhere. -/
def KernelRegular (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∫ y, K x y ∂μ = p

/-- Every measurable host subset has the prescribed internal kernel density. -/
def LocallyDense (μ : Measure Ω) (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  ∀ s : Set Ω, MeasurableSet s →
    p * (μ.real s) ^ 2 ≤ ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ

/-- A graphon on the canonical Lebesgue probability space `[0,1]`. -/
structure IsGraphon (W : SymmetricKernel unitInterval) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (fun z : unitInterval × unitInterval =>
    W z.1 z.2) (volume.prod volume)
  bounds : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume,
    0 ≤ W z.1 z.2 ∧ W z.1 z.2 ≤ 1

/-- The target graph lower bound tested on regular, locally dense graphon hosts. -/
def RegularKNRS [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ W : SymmetricKernel unitInterval,
    IsGraphon W → KernelRegular volume W p → LocallyDense volume W p →
      p ^ H.edgeSet.ncard ≤ kernelDensity H volume W

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem nonneg (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ W z.1 z.2 :=
  hW.bounds.mono fun _ hz => hz.1

theorem le_one (hW : IsGraphon W) :
    ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, W z.1 z.2 ≤ 1 :=
  hW.bounds.mono fun _ hz => hz.2

theorem bounded (hW : IsGraphon W) :
    MemLp (fun z : unitInterval × unitInterval => W z.1 z.2) ∞ (volume.prod volume) := by
  apply MemLp.of_bound hW.aestronglyMeasurable 1
  filter_upwards [hW.bounds] with z hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2

theorem integrable (hW : IsGraphon W) :
    Integrable (fun z : unitInterval × unitInterval => W z.1 z.2) (volume.prod volume) :=
  MemLp.integrable (show (1 : ℝ≥0∞) ≤ ∞ from le_top) hW.bounded

end IsGraphon

theorem kernelRegular_one_iff (μ : Measure Ω) (K : SymmetricKernel Ω) :
    KernelRegular μ K 1 ↔ KernelMarkov μ K := Iff.rfl

namespace KernelRegular

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : KernelRegular μ K p) (c : ℝ) :
    KernelRegular μ (K.scale c) (c * p) := by
  filter_upwards [hK] with x hx
  simp only [SymmetricKernel.scale_apply, integral_const_mul, hx]

theorem markov_scale_inv (hK : KernelRegular μ K p) (hp : p ≠ 0) :
    KernelMarkov μ (K.scale p⁻¹) := by
  have hi := hK.scale p⁻¹
  simpa only [inv_mul_cancel₀ hp] using hi

variable [IsProbabilityMeasure μ]

theorem mean_eq (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    kernelMean μ K = p := by
  rw [kernelMean, integral_prod _ hint]
  calc
    (∫ x, ∫ y, K x y ∂μ ∂μ) = ∫ _ : Ω, p ∂μ := integral_congr_ae hK
    _ = p := by simp

theorem subConst (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) (c : ℝ) :
    KernelRegular μ (K.subConst c) (p - c) := by
  filter_upwards [hK, hint.prod_right_ae] with x hx hi
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hi (integrable_const c), hx]
  simp

/-- Centering a regular host gives zero row integrals. -/
theorem subConst_self (hK : KernelRegular μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    KernelRegular μ (K.subConst p) 0 := by
  simpa only [sub_self] using hK.subConst hint p

/-- A nonnegative integrable kernel with zero row integrals vanishes almost everywhere. -/
theorem ae_eq_zero_of_nonneg (hK : KernelRegular μ K 0)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hnonneg : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2) :
    (fun z : Ω × Ω => K z.1 z.2) =ᵐ[μ.prod μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 (hK.mean_eq hint)

end KernelRegular

namespace LocallyDense

variable {μ : Measure Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem scale (hK : LocallyDense μ K p) (c : ℝ) (hc : 0 ≤ c) :
    LocallyDense μ (K.scale c) (c * p) := by
  intro s hs
  simp only [SymmetricKernel.scale_apply, integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hK s hs) hc

/-- Local density says precisely that the centered internal integrals are nonnegative. -/
theorem subConst_nonneg [IsProbabilityMeasure μ] (hK : LocallyDense μ K p)
    (hint : Integrable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (s : Set Ω) (hs : MeasurableSet s) :
    0 ≤ ∫ z in s ×ˢ s, K.subConst p z.1 z.2 ∂μ.prod μ := by
  simp only [SymmetricKernel.subConst_apply]
  rw [integral_sub hint.integrableOn (integrable_const p), setIntegral_const,
    measureReal_prod_prod, smul_eq_mul]
  apply sub_nonneg.mpr
  convert hK s hs using 1
  ring

end LocallyDense

/-- The kernel quadratic form of a set indicator is its internal integral. -/
theorem integral_kernel_indicator (μ : Measure Ω) (K : SymmetricKernel Ω)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ z : Ω × Ω, s.indicator (fun _ => (1 : ℝ)) z.1 * K z.1 z.2 *
      s.indicator (fun _ => (1 : ℝ)) z.2 ∂μ.prod μ) =
      ∫ z in s ×ˢ s, K z.1 z.2 ∂μ.prod μ := by
  rw [← integral_indicator (hs.prod hs)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ s <;>
    simp [hx, hy, Set.mem_prod]

/-- Centered PSD implies local density by testing measurable set indicators. -/
theorem LocallyDense_of_kernelPSD_subConst (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : SymmetricKernel Ω) (p : ℝ)
    (hK : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ (K.subConst p)) : LocallyDense μ K p := by
  intro s hs
  have hi := hPSD (s.indicator (fun _ => (1 : ℝ))) ((memLp_const (1 : ℝ)).indicator hs)
  have hf : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hsint : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real s := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_bilinear_subConst μ K hK p _ _ hf hf,
    integral_kernel_indicator μ K s hs, hsint] at hi
  simpa only [pow_two, mul_assoc] using sub_nonneg.mp hi

namespace IsGraphon

variable {W : SymmetricKernel unitInterval}

theorem ae_eq_zero (hW : IsGraphon W) (hreg : KernelRegular volume W 0) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 0 :=
  hreg.ae_eq_zero_of_nonneg hW.integrable hW.nonneg

theorem ae_eq_one (hW : IsGraphon W) (hreg : KernelRegular volume W 1) :
    (fun z : unitInterval × unitInterval => W z.1 z.2) =ᵐ[volume.prod volume] 1 := by
  have hint : Integrable (fun z : unitInterval × unitInterval => 1 - W z.1 z.2)
      (volume.prod volume) := (integrable_const (1 : ℝ)).sub hW.integrable
  have hn : ∀ᵐ z : unitInterval × unitInterval ∂volume.prod volume, 0 ≤ 1 - W z.1 z.2 :=
    hW.le_one.mono fun _ hz => sub_nonneg.mpr hz
  have hi : (∫ z : unitInterval × unitInterval, 1 - W z.1 z.2 ∂volume.prod volume) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hW.integrable]
    have hm := hreg.mean_eq hW.integrable
    change (∫ _ : unitInterval × unitInterval, (1 : ℝ) ∂volume.prod volume) -
      kernelMean volume W = 0
    simp [hm]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hint).1 hi
  filter_upwards [hz] with z hz
  exact (sub_eq_zero.mp hz).symm

end IsGraphon

#print axioms IsGraphon.bounded
#print axioms LocallyDense_of_kernelPSD_subConst
#print axioms KernelRegular.subConst_self
#print axioms IsGraphon.ae_eq_one

end KNRSKernels
