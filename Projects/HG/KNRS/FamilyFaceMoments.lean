import Projects.HG.KNRS.FamilySwitches

/-! # Eliminate the independent edge variables from a face-labelled product -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def mixScale (a b : Atom F) := (Fintype.card (Tag F) : ℝ)⁻¹ *
    Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P))

theorem edge_nonempty (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = mixScale P ρ a b * coupling P ρ a b s t := by
  rw [edge_raw P ρ a b h, mixScale, mul_assoc]
  congr 1
  let v (k : Tag F) := rate P ρ a k * rate P ρ b k * overlapAt a b s t k
  have hn : ∑ k : {k : Tag F // ¬ common a b k}, v k.val = 0 := by
    apply sum_eq_zero
    intro k _
    have hh := k.property
    unfold v rate
    split_ifs with ha hb
    · exact (hh ⟨ha,hb⟩).elim
    all_goals simp
  rw [← Fintype.sum_subtype_add_sum_subtype (common a b) v,hn,add_zero]
  unfold coupling
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold v
  rw [rate_product P ρ k.property,mul_assoc]

def weightFactor (f : Node → Atom F) (β : Pattern) (s : Step) :=
  edgeMoment P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

def totalScale (f : Node → Atom F) :=
  ∏ s : Step, mixScale P ρ (f (src s)) (f (dst s))

theorem weight_not_linked (f : Node → Atom F) {β : Pattern} (hn : ¬ Linked β) :
    (∏ s : Step, weightFactor P ρ f β s) = 0 := by
  unfold Linked at hn
  push Not at hn
  obtain ⟨e,hd,hh⟩ := hn
  have h : ¬ (β (sideA e) = ∅ ∧ β (sideB e) = ∅) := fun he => (hh he.1).ne_empty he.2
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  apply prod_eq_zero (mem_univ s)
  unfold weightFactor
  rw [edge_nonempty P ρ _ _ h]
  apply mul_eq_zero_of_right
  unfold coupling
  apply sum_eq_zero
  intro k _
  simp only [overlapAt,moment_disjoint _ _ hd h,mul_zero]

theorem weight_product (f : Node → Atom F) {β : Pattern} (hne : β ≠ blank) :
    (∏ s : Step, weightFactor P ρ f β s) = totalScale P ρ f * patternTerm P ρ f β := by
  by_cases h : Linked β
  · unfold totalScale patternTerm
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro s _
    exact edge_nonempty P ρ _ _ (fun he => (h.all hne _).ne_empty he.1)
  · rw [weight_not_linked P ρ f h,not_ne_iff.mp (mt (term_linked P ρ) h),mul_zero]

theorem weight_blank (f : Node → Atom F) :
    (∏ s : Step, weightFactor P ρ f blank s) = 1 :=
  prod_eq_one fun _ _ => edge_empty _ _ _ _

theorem face_sum (f : Node → Atom F) :
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s) =
      1 + totalScale P ρ f * leading P ρ f := by
  have he (β : Pattern) :
      (∏ s : Step, weightFactor P ρ f β s) =
        (if β = blank then 1 else 0) +
          totalScale P ρ f * (if β = blank then 0 else patternTerm P ρ f β) := by
    by_cases h : β = blank
    · subst β
      simp [weight_blank]
    · rw [if_neg h,if_neg h,zero_add,weight_product P ρ f h]
  simp only [he,sum_add_distrib, ← mul_sum,leading]
  simp

end
end HG.KNRS.Tetra.Family
