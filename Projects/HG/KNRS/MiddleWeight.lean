import Projects.HG.KNRS.FamilyFaceMoments
import Projects.HG.KNRS.JoinedMixtures

/-! # The total nonconstant weight, including all columns at a middle type -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def joinWeight (a b : Atom F) :=
  (Fintype.card (Tag F) : ℝ)⁻¹ * ∑ t, rate P ρ a t * rate P ρ b t

theorem joinWeight_eq (a b : Atom F) :
    joinWeight P ρ a b =
    mixScale P ρ a b * ∑ t : both a b, attenuation P ρ a b t.val := by
  let v (t : Tag F) := rate P ρ a t * rate P ρ b t
  have hz : ∑ t : {t : Tag F // ¬ common a b t}, v t.val = 0 := by
    apply sum_eq_zero
    intro t _
    have hn := t.property
    unfold v rate
    split_ifs with ha hb
    · exact (hn ⟨ha,hb⟩).elim
    all_goals simp
  rw [joinWeight,← Fintype.sum_subtype_add_sum_subtype (common a b) v,hz,add_zero,
    mixScale,mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun t _ => rate_product P ρ t.property

theorem off_diagonal {a b : Atom F} (hne : a ≠ b) :
    joinWeight P ρ a b = if allowed a b then mixScale P ρ a b else 0 := by
  rw [joinWeight_eq]
  by_cases h : allowed a b
  · have hc : Fintype.card (both a b) = 1 := by
      rw [← Nat.card_eq_fintype_card,distinct_count h hne]
    simp [h,attenuation,hne,hc]
  · rw [if_neg h]
    have hz : IsEmpty (both a b) := ⟨fun t => h (common_allowed t.property)⟩
    simp

theorem diagonal_bound (hρ : 0 ≤ ρ) (a : Atom F) :
    joinWeight P ρ a a ≤ Real.exp (ρ * (P.pair (kind a) (kind a) - topScore P)) := by
  rw [joinWeight_eq,mixScale,mul_assoc,inv_mul_le_iff₀ tag_pos]
  have hb : (∑ t : both a a, attenuation P ρ a a t.val) ≤ (Fintype.card (Tag F) : ℝ) := by
    refine (sum_le_sum (fun t _ => (attenuation_range P hρ a a t.val).2)).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)
  rw [mul_comm (Fintype.card (Tag F) : ℝ)]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem middle_weight (a : Atom F) (ha : central (kind a)) :
    joinWeight P ρ a a =
      (if index (kind a) = 0 then 2 * (Fintype.card F : ℝ) else 1) /
        Fintype.card (Tag F) * Real.exp (ρ * (P.pair (kind a) (kind a) - topScore P)) := by
  have he : Fintype.card (both a a) = if index (kind a) = 0 then 2 * Fintype.card F else 1 :=
    (Nat.card_eq_fintype_card.symm.trans (same_count a ha))
  rw [joinWeight_eq,mixScale]
  simp only [attenuation,charge,if_pos ha,mul_zero,neg_zero,Real.exp_zero,
    sum_const,card_univ,nsmul_eq_mul,he]
  split <;> push_cast <;> ring

omit [Fintype F] in
theorem middle_array (a : Atom F) (ha : central (kind a)) (t : both a a) (s r : Mask) (i : Hue) :
    overlapAt a a s r t.val =
      Biased.paired (1/2) (readWire i a).1 false false s r := by
  have h : kind a ≠ none := by intro hh; rw [hh] at ha; exact ha
  rw [overlapAt,inner_owner a h t.val t.property.1 i]
  have he (e : Link) (b : Bool) :
      Biased.paired (1/2) e b b s r = moment e b s r * moment e b s r := by
    norm_num [Biased.paired,Biased.affine]
  rw [← he]
  cases pole a t.val
  · rfl
  · exact Biased.flip (1/2) _ false false s r

end
end HG.KNRS.Tetra.Family
