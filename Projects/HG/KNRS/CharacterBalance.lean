import Projects.HG.KNRS.DualFlow
import Projects.HG.KNRS.FourierTransition

/-! # Averaging a frequency assignment tests conservation at every vertex -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

omit [Fintype M] in
theorem char_sum {I : Type} (χ : Spatial M) (f : I → M) (s : Finset I) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

omit [Fintype M] in
theorem char_div (a : Step → M) (v : Node) (χ : Spatial M) :
    χ (divergence a v) =
      (∏ s, if src s = v then χ (a s) else 1) *
      (∏ s, if dst s = v then χ (-(a s)) else 1) := by
  rw [divergence,sub_eq_add_neg,← sum_neg_distrib,AddChar.map_add_eq_mul,char_sum,char_sum]
  simp only [exits,enters,prod_filter]

omit [Fintype M] in
theorem collect_nodes (a : Step → M) (x : Node → Spatial M) :
    (∏ s, x (src s) (a s) * x (dst s) (-(a s))) =
      ∏ v, x v (divergence a v) := by
  simp only [char_div,prod_mul_distrib]
  congr 1
  · conv_rhs => rw [prod_comm]
    simp
  · conv_rhs => rw [prod_comm]
    simp

theorem character_mean (m : M) :
    ∑ χ : Spatial M, (uniform.weight χ : ℂ) * χ m = if m = 0 then 1 else 0 :=
  coef_uniform _

theorem average_nodes (a : Step → M) :
    (∑ x : Node → Spatial M, (uniform.assignmentMass x : ℂ) *
      ∏ s, x (src s) (a s) * x (dst s) (-(a s))) = if Conserved a then 1 else 0 := by
  simp only [collect_nodes,assignmentMass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (χ : Spatial M) => (uniform.weight χ : ℂ) * χ (divergence a v))]
  simp only [character_mean]
  by_cases h : Conserved a
  · rw [if_pos h]
    exact prod_eq_one fun v _ => if_pos (h v)
  · rw [if_neg h]
    unfold Conserved at h
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ v) (if_neg hv)

end
end HG.KNRS.Tetra
