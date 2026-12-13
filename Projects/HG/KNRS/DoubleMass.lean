import Projects.HG.KNRS.HostTests

/-! # Removing the PSD hypothesis from finite transitive testing

A pair of different coordinate classes need not give a good diagonal block.
Concatenate it with its reverse. The new word pair has equal profiles.
-/

namespace HG.KNRS.Regularization
open KNRSKernels KNRSKernels.CoordinateTypes Finset
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]

abbrev Hist (I X : Type) [Fintype I] := X → Fin (Fintype.card I + 1)

def merge (a b : Hist I X) : Hist (I ⊕ I) X := fun x =>
  ⟨(a x).val + (b x).val,by rw [Fintype.card_sum]; have := (a x).isLt; have := (b x).isLt; omega⟩

omit [Fintype X] in
theorem merge_comm (a b : Hist I X) : merge a b = merge b a := by
  funext x
  exact Fin.ext (Nat.add_comm _ _)

omit [Fintype X] in
theorem append_hist (x y : I → X) :
    profile (Sum.elim x y) = merge (profile x) (profile y) := by
  funext a
  apply Fin.ext
  have hb {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ x, if p x then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp only [merge,profile_val,Fintype.card_subtype,hb,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr]
  congr 1

local instance forSum (J : Type) : DecidableEq (J ⊕ J) :=
  fun a b => Classical.propDecidable (a = b)

theorem append_sum (g : (I ⊕ I → X) → ℝ) :
    ∑ f, g f = ∑ x, ∑ y, g (Sum.elim x y) := by
  let e := Equiv.sumArrowEquivProdArrow I I X
  rw [← Equiv.sum_comp e.symm g,Fintype.sum_prod_type]
  rfl

variable (μ : FiniteProbability X) (K : SymmetricKernel X)

theorem append_weight (x y : I → X) :
    (μ.power (I ⊕ I)).weight (Sum.elim x y) = (μ.power I).weight x * (μ.power I).weight y :=
  Fintype.prod_sum_type (fun i => μ.weight (Sum.elim x y i))

omit [Fintype X] in
theorem append_kernel (x y z w : I → X) :
    K.power (I ⊕ I) (Sum.elim x y) (Sum.elim z w) = K.power I x z * K.power I y w :=
  Fintype.prod_sum_type (fun i => K (Sum.elim x y i) (Sum.elim z w i))

theorem reverse_mass {T : Type} (c : X → T) (i j : T) :
    μ.blockMass K c i j = μ.blockMass K c j i := by
  unfold FiniteProbability.blockMass
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [K.symm x y]
  split_ifs <;> first | ring1 | tauto

theorem double_mass (a b : Hist I X) (hn : ∀ x y, 0 ≤ K x y) :
    (μ.power I).blockMass (K.power I) profile a b ^ 2 ≤
    (μ.power (I ⊕ I)).blockMass (K.power (I ⊕ I)) profile (merge a b) (merge a b) := by
  rw [sq]
  conv_lhs =>
    rhs
    rw [reverse_mass]
  conv_lhs => rw [mul_comm]
  unfold FiniteProbability.blockMass
  simp only [sum_mul,mul_sum]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  simp only [append_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  by_cases h : profile x = a ∧ profile z = b
  · rw [if_pos h]
    by_cases h' : profile y = b ∧ profile w = a
    · have hp : profile (Sum.elim x y) = merge a b ∧ profile (Sum.elim z w) = merge a b := by
        rw [append_hist,append_hist,h.1,h.2,h'.1,h'.2,merge_comm b a]
        exact ⟨rfl,rfl⟩
      rw [if_pos h',if_pos hp,append_weight,append_weight,append_kernel]
      exact le_of_eq (by ring)
    rw [if_neg h',zero_mul]
    split
    · exact mul_nonneg (mul_nonneg ((μ.power _).nonneg _) (K.power_nonneg _ hn _ _))
        ((μ.power _).nonneg _)
    · exact le_rfl
  rw [if_neg h,mul_zero]
  split
  · exact mul_nonneg (mul_nonneg ((μ.power _).nonneg _) (K.power_nonneg _ hn _ _))
      ((μ.power _).nonneg _)
  · exact le_rfl

end
end HG.KNRS.Regularization
