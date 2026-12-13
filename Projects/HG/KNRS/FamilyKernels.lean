import Projects.HG.KNRS.FamilyTypeLaw
import Projects.HG.KNRS.FamilyFaceLimit

/-! # The completely positive kernel for arbitrary matching lengths -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (L : Half X)
variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def sideKernel (a : Atom F) (t : Tag F) := mix (halfWeight P ρ a t) (tensorHalf L (owner t))

omit [Fintype F] in
theorem side_normalized (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    BiMarkov L.coords L.coords (sideKernel L P ρ a t) :=
  mix_normalized (gate_nonneg _ _ (rate_range P hρ a t)) (gate_total ..) (tensor_normalized L _)

local instance tagNonempty : Nonempty (Tag F) := ⟨.inl ((0,0,0),0)⟩

def auxLaw (F : Type) [Field F] [Fintype F] := (FiniteProbability.uniform (Ω := Tag F)).prod
  L.coords

def mainLaw : FiniteProbability (Atom F × (Link → X)) :=
  (typeLaw P ρ).prod L.coords

def assembled (F : Type) [Field F] [Fintype F] :=
  gram (auxLaw L F) (block (sideKernel L P ρ))

theorem assembled_normalized (hρ : 0 ≤ ρ) :
    BiMarkov (mainLaw L P ρ (F := F)) (auxLaw L F) (block (sideKernel L P ρ)) :=
  BiMarkov.blocks _ _ (side_normalized L P ρ hρ)

theorem assembled_apply (a b : Atom F) (x y : Link → X) :
    assembled L P ρ F (a,x) (b,y) =
      ∑ u : ChoicePair F, edgeWeight P ρ a b u * ∏ γ, L.joint (word u γ) (x γ) (y γ) := by
  rw [assembled,auxLaw,gram_block]
  simp only [sideKernel,mix_overlap,tensor_overlap,FiniteProbability.uniform_weight,
    Fintype.sum_prod_type,edgeWeight,word,mul_sum,mul_assoc]

end
end HG.KNRS.Tetra.Family
