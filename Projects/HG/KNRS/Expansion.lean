import Projects.HG.KNRS.FaceMoments

/-! # Expanding the six face products and integrating the random labels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev PairState := Setting × Setting

def facial (w : Step → PairState) (v : Corner) :=
  ∏ s : Step, if s.1 ∈ boundary v then pairSignal (w s) else 1
def faceProduct (w : Step → PairState) := ∏ v : Corner, (1 + facial w v)

def placement (w : Step → Link → PairState) (v : Corner) (s : Mask) :=
  ∏ γ ∈ s, facial (fun a => w a γ) v

theorem pick_masks (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ v, placement w v (β v) := by
  unfold faceProduct
  rw [prod_comm,← Fintype.prod_sum (placement w)]
  apply prod_congr rfl
  intro v _
  rw [prod_one_add,powerset_univ]
  rfl

theorem placement_prod (w : Step → Link → PairState) (v : Corner) (s : Mask) :
    placement w v s = ∏ a : Step, if a.1 ∈ boundary v then maskValue (w a) s else 1 := by
  unfold placement facial
  rw [prod_comm]
  apply prod_congr rfl
  intro a _
  by_cases h : a.1 ∈ boundary v <;> simp [h,maskValue]

theorem boundary_prod (e : Link) (g : Corner → ℝ) :
    (∏ v, if e ∈ boundary v then g v else 1) = g (sideA e) * g (sideB e) := by
  have h (v : Corner) : (if e ∈ boundary v then g v else 1) =
      (if v = sideA e then g v else 1) * (if v = sideB e then g v else 1) := by
    have he : sideA e ≠ sideB e := port_distinct _
    simp only [sides]
    split_ifs <;> simp_all
  simp only [h,prod_mul_distrib]
  simp

theorem expansion (w : Step → Link → PairState) :
    (∏ γ, faceProduct (fun a => w a γ)) =
      ∑ β : Pattern, ∏ s : Step, maskValue (w s) (β (sideA s.1)) *
        maskValue (w s) (β (sideB s.1)) := by
  rw [pick_masks]
  apply sum_congr rfl
  intro β _
  simp_rw [placement_prod]
  rw [prod_comm]
  exact prod_congr rfl fun s _ => boundary_prod s.1 (fun v => maskValue (w s) (β v))

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assignmentWeight (f : Node → Atom F) (u : Step → ChoicePair F) :=
  ∏ s, edgeWeight P ρ (f (src s)) (f (dst s)) (u s)

def observed (u : Step → ChoicePair F) (γ : Link) (s : Step) := word (u s) γ

theorem integrated_expansion (f : Node → Atom F) :
    (∑ u, assignmentWeight P ρ f u * ∏ γ, faceProduct (observed u γ)) =
      ∑ β : Pattern, ∏ s, weightFactor P ρ f β s := by
  have he (u : Step → ChoicePair F) := expansion (fun s => word (u s))
  unfold observed
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  unfold weightFactor edgeMoment
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [prod_mul_distrib]
  rfl

end
end HG.KNRS.Tetra
