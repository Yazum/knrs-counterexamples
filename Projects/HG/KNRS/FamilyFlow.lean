import Projects.HG.KNRS.Incidence
import Projects.HG.KNRS.CharacterBalance

/-! # Pinned potentials for an arbitrary subdivision and orthogonality -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open scoped Classical
variable {M : Type} [AddCommGroup M]

def flow (p : Potentials M) : Step → M := onPath (oriented p)

theorem flow_conserved (p : Potentials M) : Conserved (flow p) := by
  rintro (v|⟨e,j⟩)
  · rw [flow,corner_div]
    fin_cases v <;> simp [oriented]
    abel
  · change divergence (onPath (oriented p)) (inner e j) = 0
    rw [inner_div]
    exact sub_self _

def recoverFlow (a : Step → M) : Potentials M :=
  (-(a (firstStep 1)),a (firstStep 3),-(a (firstStep 5)))

theorem recover_flow (p : Potentials M) : recoverFlow (flow p) = p := by
  simp [recoverFlow,flow,onPath,oriented,firstStep]

theorem flow_recover {a : Step → M} (ha : Conserved a) : flow (recoverFlow a) = a := by
  let b (e : Link) := a (firstStep e)
  have h (v : Corner) := ha (.inl v)
  have hc (v : Corner) : divergence (onPath b) (.inl v) = 0 := by
    rw [← ha.paths]
    exact h v
  have h₀ : b 0 + (b 2 + b 4) = 0 := (corner_div b 0).symm.trans (hc 0)
  have h₁ : b 3 + b 5 - b 0 = 0 := (corner_div b 1).symm.trans (hc 1)
  have h₂ : b 1 - (b 2 + b 5) = 0 := (corner_div b 2).symm.trans (hc 2)
  have he₀ : b 3 - -b 5 = b 0 := by rw [sub_neg_eq_add]; exact sub_eq_zero.mp h₁
  have he₂ : -b 5 - -b 1 = b 2 := by rw [sub_eq_zero.mp h₂]; abel
  have he₄ : -b 1 - b 3 = b 4 := by
    apply sub_eq_zero.mp
    calc
      _ = -(b 0 + (b 2 + b 4)) - (b 3 + b 5 - b 0) - (b 1 - (b 2 + b 5)) := by abel
      _ = 0 := by rw [h₀,h₁,h₂]; simp
  have he : oriented (recoverFlow a) = b := by
    funext e
    fin_cases e
    · exact he₀
    · exact neg_neg _
    · exact he₂
    · rfl
    · exact he₄
    · exact neg_neg _
  exact (congrArg onPath he).trans ha.paths.symm

def flowEquiv : Potentials M ≃ {a : Step → M // Conserved a} where
  toFun p := ⟨flow p,flow_conserved p⟩
  invFun a := recoverFlow a.val
  left_inv := recover_flow
  right_inv a := Subtype.ext (flow_recover a.property)

theorem flow_sum [Fintype M] {R : Type} [AddCommMonoid R] (f : (Step → M) → R) :
    (∑ a, if Conserved a then f a else 0) = ∑ p : Potentials M, f (flow p) := by
  rw [← sum_filter, sum_subtype (p := Conserved) _ (by simp)]
  exact ((flowEquiv (M := M)).sum_comp (fun a => f a.val)).symm

open KNRSKernels FiniteProbability
noncomputable section

theorem char_div (a : Step → M) (v : Node) (χ : Spatial M) :
    χ (divergence a v) =
      (∏ s, if src s = v then χ (a s) else 1) *
      (∏ s, if dst s = v then χ (-(a s)) else 1) := by
  rw [divergence,sub_eq_add_neg,← sum_neg_distrib,AddChar.map_add_eq_mul,char_sum,char_sum]
  simp only [exits,enters,prod_filter]

theorem collect_nodes (a : Step → M) (x : Node → Spatial M) :
    (∏ s, x (src s) (a s) * x (dst s) (-(a s))) =
      ∏ v, x v (divergence a v) := by
  simp only [char_div,prod_mul_distrib]
  congr 1
  · conv_rhs => rw [prod_comm]
    simp
  · conv_rhs => rw [prod_comm]
    simp

variable [Fintype M]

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
end HG.KNRS.Tetra.Family
