import Support.Kernels.FinitePositivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.StarOrdered

/-!
# Reweighting and restriction of finite kernels

Reweighting requires only inclusion of measure supports. Restrictions use the
conditional probability on a finite subset of positive mass. The density bound
allows every finite simple target, including empty targets and isolated vertices.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω V : Type*}

/-- Restrict a kernel to a finite subset of states. -/
def restrict (K : SymmetricKernel Ω) (s : Finset Ω) : SymmetricKernel s :=
  ⟨fun x y => K x.val y.val, fun x y => K.symm x.val y.val⟩

@[simp] theorem restrict_apply (K : SymmetricKernel Ω) (s : Finset Ω) (x y : s) :
    K.restrict s x y = K x.val y.val := rfl

theorem restrict_nonneg (K : SymmetricKernel Ω) (s : Finset Ω)
    (hK : ∀ x y, 0 ≤ K x y) : ∀ x y, 0 ≤ K.restrict s x y :=
  fun x y => hK x.val y.val

@[simp] theorem edgeValue_restrict (K : SymmetricKernel Ω) (s : Finset Ω)
    (x : V → s) (e : Sym2 V) :
    (K.restrict s).edgeValue x e = K.edgeValue (fun v => (x v).val) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- PSD is preserved by a new measure whose support lies in the old support. -/
theorem isPSD_reweight (μ ν : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K)
    (hsupport : ∀ x, ν.weight x ≠ 0 → μ.weight x ≠ 0) : ν.IsPSD K := by
  apply (ν.isPSD_iff_bilinear_nonneg K).2
  intro f
  let g : Ω → ℝ := fun x => (μ.weight x)⁻¹ * (ν.weight x * f x)
  have hg : (fun x => μ.weight x * g x) = (fun x => ν.weight x * f x) := by
    funext x
    by_cases hx : ν.weight x = 0
    · simp only [g, hx, zero_mul, mul_zero]
    · dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ (hsupport x hx), one_mul]
  have h := (μ.isPSD_iff_bilinear_nonneg K).1 hK g
  rw [μ.bilinear_eq_weighted_dotProduct, hg] at h
  rw [ν.bilinear_eq_weighted_dotProduct]
  exact h

/-- Probability mass of a finite set of states. -/
def mass (μ : FiniteProbability Ω) (s : Finset Ω) : ℝ :=
  ∑ x ∈ s, μ.weight x

theorem mass_nonneg (μ : FiniteProbability Ω) (s : Finset Ω) : 0 ≤ μ.mass s :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem mass_le_one (μ : FiniteProbability Ω) (s : Finset Ω) : μ.mass s ≤ 1 := by
  calc
    μ.mass s ≤ ∑ x, μ.weight x := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.total

/-- The normalized conditional probability on a subset of positive mass. -/
noncomputable def condition (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : FiniteProbability s where
  weight x := μ.weight x.val / μ.mass s
  nonneg x := div_nonneg (μ.nonneg x.val) (le_of_lt hs)
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_coe_sort]
    exact mul_inv_cancel₀ (ne_of_gt hs)

@[simp] theorem condition_weight (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) (x : s) :
    (μ.condition s hs).weight x = μ.weight x.val / μ.mass s := rfl

/-- Restricting to a subset and normalizing its measure preserves PSD. -/
theorem isPSD_condition (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (s : Finset Ω) (hs : 0 < μ.mass s) :
    (μ.condition s hs).IsPSD (K.restrict s) := by
  have hsub := (show (μ.weightedMatrix K).PosSemidef from hK).submatrix
    (fun x : s => x.val)
  have hmatrix : (μ.condition s hs).weightedMatrix (K.restrict s) =
      (μ.mass s)⁻¹ ^ 2 • (μ.weightedMatrix K).submatrix
        (fun x : s => x.val) (fun x : s => x.val) := by
    ext x y
    simp only [weightedMatrix, condition_weight, SymmetricKernel.restrict_apply,
      Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  change ((μ.condition s hs).weightedMatrix (K.restrict s)).PosSemidef
  rw [hmatrix]
  exact hsub.smul (sq_nonneg ((μ.mass s)⁻¹))

theorem condition_assignmentMass [Fintype V] (μ : FiniteProbability Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) (x : V → s) :
    μ.mass s ^ Fintype.card V * (μ.condition s hs).assignmentMass x =
      μ.assignmentMass (fun v => (x v).val) := by
  simp only [assignmentMass, condition_weight, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  calc
    μ.mass s ^ Fintype.card V * ((∏ v, μ.weight (x v).val) / μ.mass s ^ Fintype.card V) =
        (∏ v, μ.weight (x v).val) * (μ.mass s ^ Fintype.card V / μ.mass s ^ Fintype.card V) := by
      ring
    _ = ∏ v, μ.weight (x v).val := by
      rw [div_self (pow_ne_zero _ (ne_of_gt hs)), mul_one]

/-- The edge integral under conditional probability, before selecting any partition. -/
theorem condition_mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
      ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) = (μ.mass s / μ.mass s) ^ 2 *
            (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- The mass-normalized restricted density is the original sum over assignments
whose values all lie in the selected subset. -/
theorem finiteDensity_condition_identity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) =
      ∑ x : V → s, μ.assignmentMass (fun v => (x v).val) *
        ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => (x v).val) e := by
  simp only [finiteDensity, Finset.mul_sum, SymmetricKernel.edgeValue_restrict]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, μ.condition_assignmentMass s hs x]

/-- Restricting a nonnegative kernel costs at most the vertex power of the mass.
No nonemptiness, connectedness, or edge assumption is imposed on the target. -/
theorem finiteDensity_condition_le (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (s : Finset Ω) (hs : 0 < μ.mass s) :
    μ.mass s ^ Fintype.card V * finiteDensity H (μ.condition s hs) (K.restrict s) ≤
      finiteDensity H μ K := by
  let extend : (V → s) → (V → Ω) := fun x v => (x v).val
  let term : (V → Ω) → ℝ := fun x =>
    μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e
  have hinj : Function.Injective extend := by
    intro x y hxy
    funext v
    apply Subtype.ext
    exact congrFun hxy v
  have hnonneg : ∀ x, 0 ≤ term x := by
    intro x
    exact mul_nonneg (μ.assignmentMass_nonneg x)
      (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)
  rw [finiteDensity_condition_identity H μ K s hs]
  change (∑ x : V → s, term (extend x)) ≤ ∑ x : V → Ω, term x
  calc
    ∑ x : V → s, term (extend x) =
        ∑ x ∈ Finset.univ.image extend, term x :=
      (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ x : V → Ω, term x := Finset.sum_le_univ_sum_of_nonneg hnonneg

end Density

#print axioms FiniteProbability.isPSD_reweight
#print axioms FiniteProbability.isPSD_condition
#print axioms finiteDensity_condition_le

end KNRSKernels
