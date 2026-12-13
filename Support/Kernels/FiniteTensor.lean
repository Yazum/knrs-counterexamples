import Support.Kernels.FiniteKernels
import Mathlib.Logic.Equiv.Prod

/-!
# Tensor products of finite weighted kernels

The density identity is algebraic and retains zero-mass states, empty target
vertex types, and all simple graphs. Markov normalization is only required
on the support of each probability measure.
-/

open scoped BigOperators

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

/-- The tensor product multiplies the kernel values in the two coordinates. -/
def tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    SymmetricKernel (Ω × Ξ) where
  val x y := K x.1 y.1 * L x.2 y.2
  symm x y := by rw [K.symm x.1 y.1, L.symm x.2 y.2]

@[simp] theorem tensor_apply (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x y : Ω × Ξ) : K.tensor L x y = K x.1 y.1 * L x.2 y.2 := rfl

theorem tensor_nonneg (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : ∀ x y, 0 ≤ K x y) (hL : ∀ x y, 0 ≤ L x y) (x y : Ω × Ξ) :
    0 ≤ K.tensor L x y :=
  mul_nonneg (hK x.1 y.1) (hL x.2 y.2)

@[simp] theorem edgeValue_tensor (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (x : V → Ω × Ξ) (e : Sym2 V) :
    (K.tensor L).edgeValue x e =
      K.edgeValue (fun v => (x v).1) e * L.edgeValue (fun v => (x v).2) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ]

/-- Independent product of finite probability weights. -/
def prod (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) :
    FiniteProbability (Ω × Ξ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ν.total, mul_one, μ.total]

@[simp] theorem prod_weight (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (x : Ω × Ξ) : (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := rfl

@[simp] theorem assignmentMass_prod [Fintype V]
    (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ) (x : V → Ω × Ξ) :
    (μ.prod ν).assignmentMass x =
      μ.assignmentMass (fun v => (x v).1) * ν.assignmentMass (fun v => (x v).2) := by
  simp only [assignmentMass, prod_weight, Finset.prod_mul_distrib]

/-- Every tensor row integral is the product of its two row integrals. -/
theorem tensor_row (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) (x : Ω × Ξ) :
    (∑ y, (μ.prod ν).weight y * K.tensor L x y) =
      (∑ y, μ.weight y * K x.1 y) * (∑ y, ν.weight y * L x.2 y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [prod_weight, SymmetricKernel.tensor_apply]
  ring

theorem mean_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    (μ.prod ν).mean (K.tensor L) = μ.mean K * ν.mean L := by
  calc
    (μ.prod ν).mean (K.tensor L) =
        ∑ x, (μ.prod ν).weight x * (∑ y, (μ.prod ν).weight y * K.tensor L x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : Ω × Ξ,
        (μ.weight x.1 * (∑ y, μ.weight y * K x.1 y)) *
          (ν.weight x.2 * (∑ y, ν.weight y * L x.2 y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [prod_weight, tensor_row]
      ring
    _ = (∑ x, μ.weight x * (∑ y, μ.weight y * K x y)) *
        (∑ x, ν.weight x * (∑ y, ν.weight y * L x y)) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : Ω => μ.weight x * (∑ y, μ.weight y * K x y))
        (fun x : Ξ => ν.weight x * (∑ y, ν.weight y * L x y))).symm
    _ = μ.mean K * ν.mean L := by
      simp only [mean, Finset.mul_sum, mul_assoc]

theorem isMarkov_tensor (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ)
    (hK : μ.IsMarkov K) (hL : ν.IsMarkov L) :
    (μ.prod ν).IsMarkov (K.tensor L) := by
  intro x hx
  rw [prod_weight] at hx
  rw [tensor_row, hK x.1 (mul_ne_zero_iff.mp hx).1,
    hL x.2 (mul_ne_zero_iff.mp hx).2, mul_one]

end FiniteProbability

/-- Finite homomorphism densities multiply under independent tensor products. -/
theorem finiteDensity_tensor {Ω Ξ V : Type*} [Fintype Ω] [Fintype Ξ] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (ν : FiniteProbability Ξ)
    (K : SymmetricKernel Ω) (L : SymmetricKernel Ξ) :
    finiteDensity H (μ.prod ν) (K.tensor L) = finiteDensity H μ K * finiteDensity H ν L := by
  classical
  unfold finiteDensity
  calc
    (∑ x : V → Ω × Ξ, (μ.prod ν).assignmentMass x *
        ∏ e ∈ H.edgeFinset, (K.tensor L).edgeValue x e) =
        ∑ x : (V → Ω) × (V → Ξ),
          (μ.assignmentMass x.1 * ∏ e ∈ H.edgeFinset, K.edgeValue x.1 e) *
            (ν.assignmentMass x.2 * ∏ e ∈ H.edgeFinset, L.edgeValue x.2 e) := by
      apply Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow V (fun _ => Ω) (fun _ => Ξ))
      intro x
      simp only [FiniteProbability.assignmentMass_prod, SymmetricKernel.edgeValue_tensor,
        Finset.prod_mul_distrib, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
      ring
    _ = (∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e) *
        (∑ x : V → Ξ, ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e) := by
      rw [Fintype.sum_prod_type]
      exact (Fintype.sum_mul_sum
        (fun x : V → Ω => μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)
        (fun x : V → Ξ => ν.assignmentMass x * ∏ e ∈ H.edgeFinset, L.edgeValue x e)).symm

end KNRSKernels
