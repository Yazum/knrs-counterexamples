import Projects.HG.KNRS.JoinedMixtures

/-! # Independent mixtures on all steps, with unrestricted locations -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset Filter Topology KNRSKernels Biased
open scoped Classical
noncomputable section

namespace Mixtures
variable (θ : ℝ) (μ : Step → Biased.Law)

def select (u : Step → Biased.Sample) (γ : Link) (a : Step) := Biased.word (u a) γ

def probability (u : Step → Biased.Sample) := ∏ a, coeff θ (μ a) (u a)

def integral {X : Type} [Fintype X] (L : Half X) :=
  ∑ x : Node → Link → X, L.coords.assignmentMass x *
    ∏ a, mix (μ a).weight (kernel θ L) (x (src a)) (x (dst a))

theorem finite {X : Type} [Fintype X] (L : Half X) :
    integral θ μ L = ∑ u, probability θ μ u * ∏ γ, test L (select u γ) := by
  have h (x : Node → Link → X) :
      (∏ a, mix (μ a).weight (kernel θ L) (x (src a)) (x (dst a))) =
      ∑ u, probability θ μ u * ∏ γ, sampleProduct L (select u γ) (fun v => x v γ) := by
    simp_rw [mixture]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro u _
    rw [prod_mul_distrib]
    apply congrArg (probability θ μ u * ·)
    rw [Finset.prod_comm]
    rfl
  simp only [integral,h,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← coordinate_test L (select u),mul_sum]
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

def term (β : Pattern) :=
  ∏ a, average θ (μ a) (β (sideA a.1)) (β (sideB a.1))

theorem separate :
    (∑ u, probability θ μ u * ∏ γ, faceProduct (select u γ)) =
      ∑ β, term θ μ β := by
  have he (u : Step → Biased.Sample) := expansion (fun a => Biased.word (u a))
  unfold select
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro β _
  simp only [term,average_formula]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [prod_mul_distrib]
  rfl

theorem linked {β : Pattern} (h : term θ μ β ≠ 0) : Linked β := by
  intro e he
  by_contra hn
  let a : Step := ⟨e,(0 : Fin (internal e+1))⟩
  exact h (prod_eq_zero (mem_univ a) (average_zero θ _ _ _ he hn))

def allFaces (β : Pattern) := ∀ v, (β v).Nonempty

def correction := ∑ β, if allFaces β then term θ μ β else 0

theorem principal : (∑ β, term θ μ β) = 1 + correction θ μ := by
  rw [correction]
  have he (β : Pattern) : term θ μ β =
      (if β = blank then 1 else 0) + (if allFaces β then term θ μ β else 0) := by
    by_cases hb : β = blank
    · subst β
      have hn : ¬ allFaces blank := fun h => (h 0).ne_empty rfl
      rw [if_neg hn,if_pos rfl,add_zero]
      exact prod_eq_one fun _ _ => average_empty _ _
    rw [if_neg hb,zero_add]
    split
    · rfl
    · rename_i hn
      exact not_ne_iff.mp fun h => hn ((linked θ μ h).all hb)
  conv_lhs => arg 2; ext β; rw [he β]
  rw [sum_add_distrib]
  simp

variable {I : Type} {l : Filter I} {X : I → Type} [∀ i, Fintype (X i)]
  (B : ∀ i, Half (X i))
  (ht : ∀ w, Tendsto (fun i => test (B i) w) l (𝓝 (faceProduct w)))

include ht in
theorem labels :
    Tendsto (fun i => integral θ μ (B i)) l (𝓝 (1 + correction θ μ)) := by
  rw [← principal,← separate]
  simp_rw [finite]
  apply tendsto_finsetSum
  intro u _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ (fun γ _ => ht (select u γ))

omit cfg in
theorem point (c : Pick) (ν : Biased.Law) (h : ν.weight c = 1) (s t : Mask) :
    average θ ν s t = array θ c s t := by
  have hm : ∀ a, a ≠ c → ν.weight a = 0 := by
    intro a ha
    have h' := sum_le_sum_of_subset_of_nonneg (f := ν.weight) (s := ({a,c} : Finset Pick))
      (subset_univ _) (fun i _ _ => ν.nonneg i)
    rw [sum_pair ha,h,ν.total] at h'
    linarith [ν.nonneg a]
  rw [average,sum_eq_single c]
  · rw [h,one_mul]
  · exact fun a _ ha => by rw [hm a ha,zero_mul]
  · simp

set_option maxRecDepth 4096 in
include ht in
theorem constant_step {a : Step} (h : (μ a).weight none = 1) :
    Tendsto (fun i => integral θ μ (B i)) l (𝓝 1) := by
  have hz : correction θ μ = 0 := by
    apply sum_eq_zero
    intro β hβ
    split
    case isFalse => rfl
    rename_i hb
    have he := hb (sideA a.1)
    unfold term
    refine prod_eq_zero (mem_univ a) ?_
    rw [point θ none (μ a) h,array,if_neg (fun g => he.ne_empty g.1)]
  simpa only [hz,add_zero] using labels θ μ B ht

end Mixtures
end
end HG.KNRS.Tetra.Family
