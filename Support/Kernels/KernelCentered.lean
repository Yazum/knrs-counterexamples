import Support.Kernels.KernelAnalytic

/-!
# Centering bounded PSD Markov kernels

All kernels and test functions are controlled almost everywhere. Integrability
is proved before using linearity or Fubini, on arbitrary probability spaces.
The centered kernel is PSD but is not asserted to be nonnegative.
-/

open scoped ENNReal
open MeasureTheory

namespace KNRSKernels

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real bilinear integral associated to a kernel. -/
noncomputable def kernelBilinear (μ : Measure Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : ℝ :=
  ∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)

/-- Bounded kernels give integrable bilinear integrands for all `L²` tests. -/
theorem kernelBilinear_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2) (μ.prod μ) := by
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num) hf
  have hg1 : Integrable g μ := MemLp.integrable (by norm_num) hg
  have hprod := (hf1.mul_prod hg1).mul_of_top_right hbounded
  apply hprod.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]
    ring

theorem kernelQuadratic_integrable
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2 * f z.2) (μ.prod μ) :=
  kernelBilinear_integrable μ K hbounded hf hf

theorem kernelBilinear_symm (f g : Ω → ℝ) :
    kernelBilinear μ K f g = kernelBilinear μ K g f := by
  unfold kernelBilinear
  calc
    (∫ z : Ω × Ω, f z.1 * K z.1 z.2 * g z.2 ∂μ.prod μ) =
        ∫ z : Ω × Ω,
          (fun w : Ω × Ω => g w.1 * K w.1 w.2 * f w.2) z.swap ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change f z.1 * K z.1 z.2 * g z.2 = g z.2 * K z.2 z.1 * f z.1
        rw [K.symm z.2 z.1]
        ring
    _ = ∫ z : Ω × Ω, g z.1 * K z.1 z.2 * f z.2 ∂μ.prod μ :=
      integral_prod_swap (μ := μ) (ν := μ) (fun z : Ω × Ω => g z.1 * K z.1 z.2 * f z.2)

theorem kernelBilinear_sub_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K (fun x => f x - g x) h =
      kernelBilinear μ K f h - kernelBilinear μ K g h := by
  have hfun : (fun z : Ω × Ω => (f z.1 - g z.1) * K z.1 z.2 * h z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * h z.2 - g z.1 * K z.1 z.2 * h z.2) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hh)
    (kernelBilinear_integrable μ K hbounded hg hh)]

theorem kernelBilinear_sub_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    kernelBilinear μ K f (fun x => g x - h x) =
      kernelBilinear μ K f g - kernelBilinear μ K f h := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_left μ K hbounded hg hh hf,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K h f]

omit [IsProbabilityMeasure μ] in
theorem kernelBilinear_const_mul_left (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K (fun x => c * f x) g = c * kernelBilinear μ K f g := by
  have hfun : (fun z : Ω × Ω => (c * f z.1) * K z.1 z.2 * g z.2) =
      (fun z : Ω × Ω => c * (f z.1 * K z.1 z.2 * g z.2)) := by
    funext z
    ring
  unfold kernelBilinear
  rw [hfun, integral_const_mul]

theorem kernelBilinear_const_mul_right (c : ℝ) (f g : Ω → ℝ) :
    kernelBilinear μ K f (fun x => c * g x) = c * kernelBilinear μ K f g := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_const_mul_left,
    kernelBilinear_symm μ K g f]

theorem kernelBilinear_sub_const_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K (fun x => f x - c) g =
      kernelBilinear μ K f g - c * kernelBilinear μ K (fun _ => 1) g := by
  rw [kernelBilinear_sub_left μ K hbounded hf (memLp_const c) hg]
  have hc := kernelBilinear_const_mul_left μ K c (fun _ => 1) g
  simpa only [mul_one] using congrArg (fun t => kernelBilinear μ K f g - t) hc

theorem kernelBilinear_sub_const_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    kernelBilinear μ K f (fun x => g x - c) =
      kernelBilinear μ K f g - c * kernelBilinear μ K f (fun _ => 1) := by
  rw [kernelBilinear_symm μ K f, kernelBilinear_sub_const_left μ K hbounded hg hf c,
    kernelBilinear_symm μ K g f, kernelBilinear_symm μ K (fun _ => 1) f]

/-- The Markov identity is used only almost everywhere in the outer integral. -/
theorem kernelBilinear_one_right
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K f (fun _ => 1) = ∫ x, f x ∂μ := by
  have hint : Integrable (fun z : Ω × Ω => f z.1 * K z.1 z.2) (μ.prod μ) := by
    simpa only [mul_one] using kernelBilinear_integrable μ K hbounded hf (memLp_const (1 : ℝ))
  simp only [kernelBilinear, mul_one]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hMarkov] with x hx
  rw [hx, mul_one]

theorem kernelBilinear_one_left
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    kernelBilinear μ K (fun _ => 1) g = ∫ x, g x ∂μ := by
  rw [kernelBilinear_symm μ K (fun _ => 1) g, kernelBilinear_one_right μ K hbounded hMarkov hg]

theorem kernelCentered_memLp
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ)) :
    MemLp (fun z : Ω × Ω => K.centered z.1 z.2) ∞ (μ.prod μ) := by
  simpa only [SymmetricKernel.centered_apply, Pi.sub_apply] using
    hbounded.sub (memLp_const (1 : ℝ))

/-- Centering the kernel subtracts the product of the test-function integrals. -/
theorem kernelBilinear_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kernelBilinear μ K.centered f g =
      kernelBilinear μ K f g - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hprod := (MemLp.integrable (by norm_num) hf).mul_prod
    (MemLp.integrable (by norm_num) hg)
  have hfun : (fun z : Ω × Ω => f z.1 * (K z.1 z.2 - 1) * g z.2) =
      (fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 - f z.1 * g z.2) := by
    funext z
    ring
  simp only [kernelBilinear, SymmetricKernel.centered_apply]
  rw [hfun, integral_sub (kernelBilinear_integrable μ K hbounded hf hg) hprod,
    integral_prod_mul]

/-- Centering the kernel is the same quadratic form as centering the test function. -/
theorem kernelBilinear_centered_diagonal
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hMarkov : KernelMarkov μ K) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    kernelBilinear μ K.centered f f =
      kernelBilinear μ K (fun x => f x - ∫ y, f y ∂μ) (fun x => f x - ∫ y, f y ∂μ) := by
  let c : ℝ := ∫ y, f y ∂μ
  have hshift : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  change kernelBilinear μ K.centered f f =
    kernelBilinear μ K (fun x => f x - c) (fun x => f x - c)
  rw [kernelBilinear_centered μ K hbounded hf hf,
    kernelBilinear_sub_const_left μ K hbounded hf hshift c,
    kernelBilinear_sub_const_right μ K hbounded hf hf c,
    kernelBilinear_sub_const_right μ K hbounded (memLp_const (1 : ℝ)) hf c,
    kernelBilinear_one_right μ K hbounded hMarkov hf,
    kernelBilinear_one_left μ K hbounded hMarkov hf,
    kernelBilinear_one_right μ K hbounded hMarkov (memLp_const (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp only [c]
  ring

/-- A bounded PSD Markov kernel remains PSD after subtracting the constant-one kernel. -/
theorem kernelPSD_centered
    (hbounded : MemLp (fun z : Ω × Ω => K z.1 z.2) ∞ (μ.prod μ))
    (hPSD : KernelPSD μ K) (hMarkov : KernelMarkov μ K) : KernelPSD μ K.centered := by
  intro f hf
  change 0 ≤ kernelBilinear μ K.centered f f
  rw [kernelBilinear_centered_diagonal μ K hbounded hMarkov hf]
  exact hPSD (fun x => f x - ∫ y, f y ∂μ) (hf.sub (memLp_const _))

end KNRSKernels
