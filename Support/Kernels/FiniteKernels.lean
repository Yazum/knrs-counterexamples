import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite weighted kernels

Weights may vanish. No result here is presented as the arbitrary-space
kernel-testing theorem.
-/

open scoped BigOperators Classical

namespace KNRSKernels

/-- A symmetric real-valued kernel, before any measure is chosen. -/
structure SymmetricKernel (Ω : Type*) where
  val : Ω → Ω → ℝ
  symm : ∀ x y, val x y = val y x

instance {Ω : Type*} : CoeFun (SymmetricKernel Ω) (fun _ => Ω → Ω → ℝ) :=
  ⟨SymmetricKernel.val⟩

namespace SymmetricKernel

variable {Ω V : Type*}

/-- The value of an undirected edge under a vertex assignment. -/
def edgeValue (K : SymmetricKernel Ω) (x : V → Ω) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => K (x u) (x v), fun u v => K.symm (x u) (x v)⟩

@[simp] theorem edgeValue_mk (K : SymmetricKernel Ω) (x : V → Ω) (u v : V) :
    K.edgeValue x s(u, v) = K (x u) (x v) := rfl

theorem edgeValue_nonneg (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (x : V → Ω) (e : Sym2 V) : 0 ≤ K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact hK (x u) (x v)

/-- Constant kernel, including the zero kernel. -/
def const (c : ℝ) : SymmetricKernel Ω := ⟨fun _ _ => c, fun _ _ => rfl⟩

@[simp] theorem const_apply (c : ℝ) (x y : Ω) : const c x y = c := rfl

@[simp] theorem edgeValue_const (c : ℝ) (x : V → Ω) (e : Sym2 V) :
    (const c).edgeValue x e = c := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Multiplication of a kernel by a scalar. -/
def scale (c : ℝ) (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => c * K x y, fun x y => congrArg (c * ·) (K.symm x y)⟩

@[simp] theorem scale_apply (c : ℝ) (K : SymmetricKernel Ω) (x y : Ω) :
    K.scale c x y = c * K x y := rfl

@[simp] theorem edgeValue_scale (c : ℝ) (K : SymmetricKernel Ω)
    (x : V → Ω) (e : Sym2 V) :
    (K.scale c).edgeValue x e = c * K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

/-- Finite probability weights; zero weights are deliberately allowed. -/
structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

/-- Product mass of one vertex assignment. -/
def assignmentMass [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) : ℝ :=
  ∏ v, μ.weight (x v)

theorem assignmentMass_nonneg [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) :
    0 ≤ μ.assignmentMass x :=
  Finset.prod_nonneg fun _ _ => μ.nonneg _

@[simp] theorem sum_assignmentMass [Fintype V] (μ : FiniteProbability Ω) :
    ∑ x : V → Ω, μ.assignmentMass x = 1 := by
  unfold assignmentMass
  rw [← Fintype.prod_sum]
  simp [μ.total]

/-- The edge integral of a finite weighted kernel. -/
def mean (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : ℝ :=
  ∑ x, ∑ y, μ.weight x * μ.weight y * K x y

/-- Markov row normalization on the support of the probability measure. -/
def IsMarkov (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) : Prop :=
  ∀ x, μ.weight x ≠ 0 → ∑ y, μ.weight y * K x y = 1

theorem mean_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ μ.mean K := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (hK x y)

@[simp] theorem mean_const (μ : FiniteProbability Ω) (c : ℝ) :
    μ.mean (SymmetricKernel.const c) = c := by
  simp only [mean, SymmetricKernel.const_apply, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [μ.total]
  ring

theorem mean_eq_one (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsMarkov K) : μ.mean K = 1 := by
  calc
    μ.mean K = ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x, μ.weight x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ.weight x = 0
      · simp [hx]
      · rw [hK x hx, mul_one]
    _ = 1 := μ.total

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

/-- Homomorphism density as a finite expectation over all vertex maps.
The product is over undirected edges, so no edge is counted twice. -/
noncomputable def finiteDensity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) : ℝ := by
  classical
  exact ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e

theorem finiteDensity_nonneg (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ finiteDensity H μ K := by
  classical
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (μ.assignmentMass_nonneg x)
    (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)

@[simp] theorem finiteDensity_const (H : SimpleGraph V) (μ : FiniteProbability Ω) (c : ℝ) :
    finiteDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [← Finset.sum_mul, μ.sum_assignmentMass, one_mul]
  exact congrArg (c ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

@[simp] theorem finiteDensity_bot (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (⊥ : SimpleGraph V) μ K = 1 := by
  classical
  simp [finiteDensity, SimpleGraph.edgeFinset]

theorem finiteDensity_scale (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    finiteDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * finiteDensity H μ K := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Density

end KNRSKernels
