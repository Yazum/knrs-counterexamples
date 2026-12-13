import Projects.HG.KNRS.Expansion
import Projects.HG.KNRS.HalfKernels

/-! # Exact finite density expansion before passing to the field-size limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (L : Half X)

def sampleProduct (w : Step → PairState) (x : Node → X) :=
  ∏ s : Step, L.joint (w s) (x (src s)) (x (dst s))

def Half.test (w : Step → PairState) :=
  ∑ x : Node → X, L.μ.assignmentMass x * sampleProduct L w x

theorem coordinate_test (w : Link → Step → PairState) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x *
      ∏ γ, sampleProduct L (w γ) (fun v => x v γ)) = ∏ γ, L.test (w γ) := by
  unfold Half.test
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Node) (_ : Link) => X))
  intro x
  rw [prod_mul_distrib]
  change _ = (∏ γ, L.μ.assignmentMass (fun v => x v γ)) *
    ∏ γ, sampleProduct L (w γ) (fun v => x v γ)
  have he : L.coords.assignmentMass x = ∏ γ, L.μ.assignmentMass (fun v => x v γ) := by
    simp only [FiniteProbability.assignmentMass,Half.coords_weight]
    exact prod_comm
  rw [he]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def pathProduct (f : Node → Atom F) (x : Node → Link → X) :=
  ∏ s : Step, assembled L P ρ F (f (src s), x (src s)) (f (dst s), x (dst s))

theorem path_expansion (f : Node → Atom F) (x : Node → Link → X) :
    pathProduct L P ρ f x =
      ∑ u, assignmentWeight P ρ f u *
        ∏ γ, sampleProduct L (observed u γ) (fun v => x v γ) := by
  unfold pathProduct
  simp_rw [assembled_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib]
  apply congrArg (assignmentWeight P ρ f u * ·)
  rw [prod_comm]
  rfl

theorem integrated_path (f : Node → Atom F) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x) =
    ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  simp_rw [path_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← coordinate_test L (observed u),mul_sum]
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem density_types :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x := by
  unfold finiteDensity
  let Y := (Node → Atom F) × (Node → Link → X)
  let A (y : Y) := (typeLaw P ρ).assignmentMass y.1 *
      (L.coords.assignmentMass y.2 * pathProduct L P ρ y.1 y.2)
  trans ∑ y : Y, A y
  · apply Finset.sum_equiv (Equiv.arrowProdEquivProdArrow Node
      (fun _ => Atom F) (fun _ => Link → X))
    · intro x
      simp only [mem_univ]
    intro x _
    rw [edge_prod]
    simp only [A,mainLaw,FiniteProbability.assignmentMass_prod,Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_mk, mul_assoc, pathProduct,edge,SymmetricKernel.edgeValue_mk]
  · rw [Fintype.sum_prod_type]
    simp only [A,mul_sum]

theorem density_expansion :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  rw [density_types]
  simp_rw [integrated_path]

end
end HG.KNRS.Tetra
