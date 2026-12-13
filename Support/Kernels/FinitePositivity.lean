import Support.Kernels.FiniteKernels

/-!
# Positivity of finite weighted kernels

Positive semidefiniteness uses the matrix of the weighted quadratic form.
Consequently zero-mass states impose no extra restrictions on the kernel.
-/

open scoped BigOperators
open Matrix

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- Subtract the constant-one kernel. -/
def centered (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => K x y - 1, fun x y => by
    change K x y - 1 = K y x - 1
    rw [K.symm x y]⟩

@[simp] theorem centered_apply (K : SymmetricKernel Ω) (x y : Ω) :
    K.centered x y = K x y - 1 := rfl

theorem isHermitian (K : SymmetricKernel Ω) : Matrix.IsHermitian K.val := by
  apply Matrix.IsHermitian.ext
  intro x y
  simpa only [star_trivial] using K.symm y x

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Integration of a real function against the finite probability weights. -/
def integral (μ : FiniteProbability Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

@[simp] theorem integral_one (μ : FiniteProbability Ω) :
    μ.integral (fun _ => 1) = 1 := by
  simpa only [integral, mul_one] using μ.total

/-- The matrix representing the weighted kernel quadratic form. -/
def weightedMatrix (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Matrix Ω Ω ℝ :=
  fun x y => μ.weight x * K x y * μ.weight y

theorem weightedMatrix_isHermitian (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    (μ.weightedMatrix K).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [weightedMatrix, star_trivial]
  rw [K.symm y x]
  ring

/-- Operator PSD for finite probability weights, including weights equal to zero. -/
def IsPSD (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  (μ.weightedMatrix K).PosSemidef

/-- The finite weighted bilinear form of a kernel. -/
def bilinear (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (f g : Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, μ.weight x * f x * K x y * μ.weight y * g y

theorem weightedMatrix_quadratic (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f : Ω → ℝ) :
    star f ⬝ᵥ (μ.weightedMatrix K *ᵥ f) = μ.bilinear K f f := by
  simp only [dotProduct, Matrix.mulVec, weightedMatrix, bilinear, Pi.star_apply,
    star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_iff_bilinear_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.IsPSD K ↔ ∀ f : Ω → ℝ, 0 ≤ μ.bilinear K f f := by
  simp only [IsPSD, Matrix.posSemidef_iff_dotProduct_mulVec,
    μ.weightedMatrix_isHermitian K, true_and, μ.weightedMatrix_quadratic K]

theorem bilinear_symm (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) : μ.bilinear K f g = μ.bilinear K g f := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [K.symm y x]
  ring

theorem bilinear_sub_const_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K (fun x => f x - c) g =
      μ.bilinear K f g - c * μ.bilinear K (fun _ => 1) g := by
  simp only [bilinear, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_sub_const_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) (c : ℝ) :
    μ.bilinear K f (fun x => g x - c) =
      μ.bilinear K f g - c * μ.bilinear K f (fun _ => 1) := by
  rw [μ.bilinear_symm K f, μ.bilinear_sub_const_left,
    μ.bilinear_symm K g f, μ.bilinear_symm K (fun _ => 1) f]

theorem bilinear_one_right (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K f (fun _ => 1) = μ.integral f := by
  calc
    μ.bilinear K f (fun _ => 1) =
        ∑ x, μ.weight x * f x * (∑ y, μ.weight y * K x y) := by
      simp only [bilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = μ.integral f := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp only [hx, zero_mul]
      · rw [hK x hx, mul_one]

theorem bilinear_one_left (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K (fun _ => 1) f = μ.integral f := by
  rw [μ.bilinear_symm, μ.bilinear_one_right K hK]

theorem bilinear_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K.centered f g = μ.bilinear K f g - μ.integral f * μ.integral g := by
  have hprod : μ.integral f * μ.integral g =
      ∑ x, ∑ y, μ.weight x * f x * μ.weight y * g y := by
    unfold integral
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod]
  simp only [bilinear, SymmetricKernel.centered_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem bilinear_centered_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) (f : Ω → ℝ) :
    μ.bilinear K.centered f f =
      μ.bilinear K (fun x => f x - μ.integral f) (fun x => f x - μ.integral f) := by
  rw [μ.bilinear_centered, μ.bilinear_sub_const_left,
    μ.bilinear_sub_const_right, μ.bilinear_sub_const_right,
    μ.bilinear_one_right K hK, μ.bilinear_one_left K hK,
    μ.bilinear_one_right K hK, μ.integral_one]
  ring

/-- A PSD Markov kernel remains PSD after subtracting the constant-one kernel.
Only rows on the support of the probability measure are normalized. -/
theorem isPSD_centered (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hPSD : μ.IsPSD K) (hMarkov : μ.IsMarkov K) : μ.IsPSD K.centered := by
  apply (μ.isPSD_iff_bilinear_nonneg K.centered).2
  intro f
  rw [μ.bilinear_centered_diagonal K hMarkov]
  exact (μ.isPSD_iff_bilinear_nonneg K).1 hPSD _

theorem bilinear_eq_weighted_dotProduct (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (f g : Ω → ℝ) :
    μ.bilinear K f g =
      (fun x => μ.weight x * f x) ⬝ᵥ (K.val *ᵥ fun y => μ.weight y * g y) := by
  simp only [bilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem isPSD_of_posSemidef (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : Matrix.PosSemidef K.val) : μ.IsPSD K := by
  apply (μ.isPSD_iff_bilinear_nonneg K).2
  intro f
  rw [μ.bilinear_eq_weighted_dotProduct]
  simpa only [star_trivial] using
    hK.dotProduct_mulVec_nonneg (fun x => μ.weight x * f x)

/-- With positive weight at every state, weighted operator PSD is ordinary matrix PSD. -/
theorem isPSD_iff_posSemidef_of_positive (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hμ : ∀ x, 0 < μ.weight x) : μ.IsPSD K ↔ Matrix.PosSemidef K.val := by
  refine ⟨fun hK => ?_, μ.isPSD_of_posSemidef K⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg K.isHermitian
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * f x
  have hg : (fun x => μ.weight x * g x) = f := by
    funext x
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hμ x)), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  simpa only [star_trivial] using h

end FiniteProbability

#print axioms FiniteProbability.isPSD_centered
#print axioms FiniteProbability.isPSD_iff_posSemidef_of_positive

end KNRSKernels
