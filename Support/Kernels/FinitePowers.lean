import Support.Kernels.FiniteTensor
import Support.Kernels.FinitePositivity
import Mathlib.Analysis.Matrix.Order

/-!
# Finite tensor powers

Independent powers are indexed by an arbitrary finite type, including the
empty type. All identities and positivity statements retain zero-mass states.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace SymmetricKernel

variable {Ω : Type*}

/-- The independent kernel power with one coordinate for each element of `I`. -/
def power (K : SymmetricKernel Ω) (I : Type*) [Fintype I] :
    SymmetricKernel (I → Ω) where
  val x y := ∏ i, K (x i) (y i)
  symm x y := by
    apply Finset.prod_congr rfl
    intro i _
    exact K.symm (x i) (y i)

@[simp] theorem power_apply (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (x y : I → Ω) : K.power I x y = ∏ i, K (x i) (y i) := rfl

theorem power_nonneg (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    (hK : ∀ x y, 0 ≤ K x y) (x y : I → Ω) : 0 ≤ K.power I x y :=
  Finset.prod_nonneg fun i _ => hK (x i) (y i)

@[simp] theorem edgeValue_power (K : SymmetricKernel Ω) (I : Type*) [Fintype I]
    {V : Type*} (x : V → I → Ω) (e : Sym2 V) :
    (K.power I).edgeValue x e = ∏ i, K.edgeValue (fun v => x v i) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Independent product probability on all assignments of `I` to the state space. -/
noncomputable def power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    FiniteProbability (I → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [μ.total, Finset.prod_const_one]

@[simp] theorem power_weight (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    (x : I → Ω) : (μ.power I).weight x = ∏ i, μ.weight (x i) := rfl

@[simp] theorem assignmentMass_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    {V : Type*} [Fintype V] (x : V → I → Ω) :
    (μ.power I).assignmentMass x = ∏ i, μ.assignmentMass (fun v => x v i) := by
  simp only [assignmentMass, power_weight]
  exact Finset.prod_comm

/-- Row integrals multiply over every coordinate, before imposing Markov normalization. -/
theorem power_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (x : I → Ω) :
    (∑ y, (μ.power I).weight y * K.power I x y) =
      ∏ i, ∑ y, μ.weight y * K (x i) y := by
  simp only [power_weight, SymmetricKernel.power_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => μ.weight y * K (x i) y)).symm

theorem mean_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).mean (K.power I) = μ.mean K ^ Fintype.card I := by
  calc
    (μ.power I).mean (K.power I) =
        ∑ x, (μ.power I).weight x * (∑ y, (μ.power I).weight y * K.power I x y) := by
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = ∑ x : I → Ω, ∏ i, μ.weight (x i) * (∑ y, μ.weight y * K (x i) y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [power_weight, power_row, Finset.prod_mul_distrib]
    _ = ∏ _ : I, ∑ x, μ.weight x * (∑ y, μ.weight y * K x y) :=
      (Fintype.prod_sum (fun (_ : I) x => μ.weight x * (∑ y, μ.weight y * K x y))).symm
    _ = ∏ _ : I, μ.mean K := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [mean, Finset.mul_sum, mul_assoc]
    _ = μ.mean K ^ Fintype.card I := by simp only [Finset.prod_const, Finset.card_univ]

theorem isMarkov_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsMarkov K) :
    (μ.power I).IsMarkov (K.power I) := by
  intro x hx
  rw [power_weight] at hx
  rw [power_row]
  apply Finset.prod_eq_one
  intro i hi
  exact hK (x i) ((Finset.prod_ne_zero_iff.mp hx) i hi)

theorem weightedMatrix_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    (μ.power I).weightedMatrix (K.power I) =
      fun x y => ∏ i, μ.weightedMatrix K (x i) (y i) := by
  ext x y
  simp only [weightedMatrix, power_weight, SymmetricKernel.power_apply,
    Finset.prod_mul_distrib]

/-- Weighted PSD is preserved by all finite independent powers.
The proof applies Schur products to coordinate lifts of the weighted matrix. -/
theorem isPSD_power (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] (hK : μ.IsPSD K) :
    (μ.power I).IsPSD (K.power I) := by
  change Matrix.PosSemidef ((μ.power I).weightedMatrix (K.power I))
  rw [weightedMatrix_power]
  have hcoord (i : I) : Matrix.PosSemidef
      (fun x y : I → Ω => μ.weightedMatrix K (x i) (y i)) :=
    (show (μ.weightedMatrix K).PosSemidef from hK).submatrix (fun x : I → Ω => x i)
  have hprod (s : Finset I) : Matrix.PosSemidef
      (fun x y : I → Ω => ∏ i ∈ s, μ.weightedMatrix K (x i) (y i)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.prod_empty, Matrix.vecMulVec, Pi.star_apply, star_trivial, mul_one]
          using Matrix.posSemidef_vecMulVec_self_star (fun _ : I → Ω => (1 : ℝ))
    | @insert i s hi ih =>
        simpa only [Finset.prod_insert hi, Matrix.hadamard_apply] using (hcoord i).hadamard ih
  exact hprod Finset.univ

end FiniteProbability

/-- Every finite homomorphism density is multiplicative over all power coordinates. -/
theorem finiteDensity_power {Ω V : Type*} [Fintype Ω] [Fintype V]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (I : Type*) [Fintype I] :
    finiteDensity H (μ.power I) (K.power I) = finiteDensity H μ K ^ Fintype.card I := by
  calc
    finiteDensity H (μ.power I) (K.power I) =
        ∑ x : V → I → Ω, ∏ i,
          μ.assignmentMass (fun v => x v i) * ∏ e ∈ H.edgeFinset, K.edgeValue (fun v => x v i) e := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      simp only [FiniteProbability.assignmentMass_power, SymmetricKernel.edgeValue_power]
      rw [Finset.prod_comm (s := H.edgeFinset) (t := Finset.univ), Finset.prod_mul_distrib]
    _ = ∑ x : I → V → Ω, ∏ i,
        μ.assignmentMass (x i) * ∏ e ∈ H.edgeFinset, K.edgeValue (x i) e := by
      apply Fintype.sum_equiv (Equiv.piComm (fun (_ : V) (_ : I) => Ω))
      intro x
      rfl
    _ = ∏ _ : I, ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e :=
      (Fintype.prod_sum (fun (_ : I) (x : V → Ω) =>
        μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e)).symm
    _ = finiteDensity H μ K ^ Fintype.card I := by
      simp only [finiteDensity, Finset.prod_const, Finset.card_univ]

end KNRSKernels
