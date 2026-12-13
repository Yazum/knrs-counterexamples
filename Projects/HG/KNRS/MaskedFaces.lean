import Projects.HG.KNRS.FamilyKernels

/-! # One face expansion for both complete and incomplete step sets -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open scoped Classical
noncomputable section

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

def sampleWord (b : Bool) (u : ChoicePair F) (γ : Link) : PairState :=
  if b then word u γ else (none,none)

def observed (d : Step → Bool) (u : Step → ChoicePair F) (γ : Link) (s : Step) :=
  sampleWord (d s) (u s) γ

def maskedFactor (d : Step → Bool) (f : Node → Atom F) (β : Pattern) (s : Step) :=
  ∑ u, edgeWeight P ρ (f (src s)) (f (dst s)) u *
    (maskValue (sampleWord (d s) u) (β (sideA s.1)) *
     maskValue (sampleWord (d s) u) (β (sideB s.1)))

theorem integrated_expansion (d : Step → Bool) (f : Node → Atom F) :
    (∑ u, assignmentWeight P ρ f u * ∏ γ, faceProduct (observed d u γ)) =
      ∑ β : Pattern, ∏ s, maskedFactor P ρ d f β s := by
  have he (u : Step → ChoicePair F) := expansion (fun s => sampleWord (d s) (u s))
  unfold observed
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  unfold maskedFactor
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [prod_mul_distrib]
  rfl

theorem masked_on (d : Step → Bool) (f : Node → Atom F) (β : Pattern)
    {s : Step} (hs : d s = true) :
    maskedFactor P ρ d f β s = weightFactor P ρ f β s := by
  rw [maskedFactor,hs]
  rfl

theorem masked_off (d : Step → Bool) (f : Node → Atom F) (β : Pattern)
    {s : Step} (hs : d s = false) :
    maskedFactor P ρ d f β s =
      if β (sideA s.1) = ∅ ∧ β (sideB s.1) = ∅ then 1 else 0 := by
  have hv (u : ChoicePair F) (m : Mask) :
      maskValue (sampleWord false u) m = if m = ∅ then 1 else 0 := by
    by_cases h : m = ∅
    · simp [h,maskValue]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact prod_eq_zero hi (by simp [sampleWord,pairSignal,signal])
  simp only [maskedFactor,hs,hv,← sum_mul,edge_total,one_mul]
  split_ifs <;> simp_all

theorem masked_support (d : Step → Bool) (f : Node → Atom F) (β : Pattern)
    (h : ∏ s, maskedFactor P ρ d f β s ≠ 0) : Linked β := by
  by_contra hn
  apply (show (∏ s, weightFactor P ρ f β s) ≠ 0 from ?_) (weight_not_linked P ρ f hn)
  apply prod_ne_zero_iff.mpr
  intro s hs
  have he := prod_ne_zero_iff.mp h s hs
  cases hd : d s with
  | true => rwa [masked_on P ρ d f β hd] at he
  | false =>
    rw [masked_off P ρ d f β hd] at he
    split at he
    · rename_i hb
      rw [weightFactor,hb.1,hb.2,edge_empty]
      exact one_ne_zero
    · exact (he rfl).elim

theorem proper_face_sum (d : Step → Bool) (h : ∃ s, d s = false) (f : Node → Atom F) :
    (∑ β : Pattern, ∏ s, maskedFactor P ρ d f β s) = 1 := by
  obtain ⟨t,ht⟩ := h
  rw [sum_eq_single blank]
  · apply prod_eq_one
    intro s _
    cases hs : d s with
    | true =>
      rw [masked_on P ρ d f blank hs,weightFactor]
      exact edge_empty ..
    | false => rw [masked_off P ρ d f blank hs,if_pos ⟨rfl,rfl⟩]
  · intro β _ hb
    by_contra hn
    have hc := (masked_support P ρ d f β hn).all hb (sideA t.1)
    have he := prod_ne_zero_iff.mp hn t (mem_univ t)
    rw [masked_off P ρ d f β ht,if_neg (fun h => hc.ne_empty h.1)] at he
    exact he rfl
  · simp

end
end HG.KNRS.Tetra.Family
