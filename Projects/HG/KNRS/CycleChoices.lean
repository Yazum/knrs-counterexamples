import Projects.HG.KNRS.StepDegrees
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Cycles choose entire paths. The seven nonempty possibilities on the tetrahedron. -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph
open scoped Classical
noncomputable section

abbrev Choice := Link → Fin 2

def valency (b : Choice) (v : Corner) : ℕ :=
  ![(b 0).val + ((b 2).val + (b 4).val), (b 3).val + (b 5).val + (b 0).val,
    (b 1).val + ((b 2).val + (b 5).val), (b 1).val + ((b 3).val + (b 4).val)] v

def cost (b : Choice) := L.len 0*((b 0).val+(b 1).val) +
  L.len 1*((b 2).val+(b 3).val) + L.len 2*((b 4).val+(b 5).val)

variable {H : SimpleGraph Node}

theorem degree_zero_two (hc : H.IsCycles) (x : Node) :
    (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2 := by
  by_cases hv : (H.neighborSet x).Nonempty
  · exact Or.inr (hc hv)
  rw [Set.not_nonempty_iff_eq_empty.mp hv,Set.ncard_empty]
  exact Or.inl rfl

theorem paths_used (h : H ≤ graph) (hc : H.IsCycles) :
    ∃ b : Choice, ∀ s, used H s = (b s.1).val := by
  refine ⟨fun e => ⟨used H (firstStep e), by have := used_binary H (firstStep e); omega⟩,?_⟩
  rintro ⟨e,j⟩
  change used H ⟨e,j⟩ = used H (firstStep e)
  change Fin (internal e + 1) at j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hd := degree_zero_two hc (inner e j)
    rw [degree_inner h] at hd
    have := used_binary H ⟨e,j.succ⟩
    have := used_binary H ⟨e,j.castSucc⟩
    omega

theorem valency_eq (h : H ≤ graph) {b : Choice} (hb : ∀ s, used H s = (b s.1).val)
    (v : Corner) : (H.neighborSet (.inl v)).ncard = valency b v := by
  have hf (i j : Link) : firstStep i = firstStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun he => congrArg firstStep he⟩
  have hk (i j : Link) : lastStep i = lastStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun he => congrArg lastStep he⟩
  have f (i : Link) : used H (firstStep i) = (b i).val := hb _
  have k (i : Link) : used H (lastStep i) = (b i).val := hb _
  rw [degree_used h,corner_exits,corner_enters]
  fin_cases v <;> norm_num [hf,hk,f,k,valency,Fin.ext_iff]

theorem card_cost (h : H ≤ graph) {b : Choice} (hb : ∀ s, used H s = (b s.1).val) :
    H.edgeFinset.card = cost b := by
  rw [card_used h, Fintype.sum_sigma]
  simp only [hb,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,length_eq,
    Link,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty]
  change L.len 0*(b 0).val + (L.len 0*(b 1).val + (L.len 1*(b 2).val +
    (L.len 1*(b 3).val + (L.len 2*(b 4).val + (L.len 2*(b 5).val + 0))))) = _
  unfold cost
  ring

def faceBits : Corner → Choice :=
  ![![0,1,0,1,0,1], ![0,1,1,0,1,0], ![1,0,0,1,1,0], ![1,0,1,0,0,1]]
def quadBits : Hue → Choice :=
  ![![0,0,1,1,1,1], ![1,1,0,0,1,1], ![1,1,1,1,0,0]]

omit L in
theorem seven (b : Choice) (h : ∀ v, valency b v = 0 ∨ valency b v = 2) :
    b = ![0,0,0,0,0,0] ∨ (∃ v, b = faceBits v) ∨ (∃ i, b = quadBits i) := by
  have hh : ∀ a b c d e f : Fin 2, (∀ v, valency ![a,b,c,d,e,f] v = 0 ∨
      valency ![a,b,c,d,e,f] v = 2) → ![a,b,c,d,e,f] = ![0,0,0,0,0,0] ∨
      (∃ v, ![a,b,c,d,e,f] = faceBits v) ∨ (∃ i, ![a,b,c,d,e,f] = quadBits i) := by
    decide +kernel
  have he : ![b 0,b 1,b 2,b 3,b 4,b 5] = b := by funext i; fin_cases i <;> rfl
  specialize hh (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  rw [he] at hh
  exact hh h

theorem face_cost (v : Corner) : cost (faceBits v) = girthParam := by
  fin_cases v <;> change L.len 0 * 1 + L.len 1 * 1 + L.len 2 * 1 = _ <;> simp [girthParam]

theorem quad_cost (i : Hue) : cost (quadBits i) + 2*L.len i = 2*girthParam := by
  fin_cases i
  · change L.len 0 * 0 + L.len 1 * 2 + L.len 2 * 2 + 2*L.len 0 = _
    unfold girthParam
    omega
  · change L.len 0 * 2 + L.len 1 * 0 + L.len 2 * 2 + 2*L.len 1 = _
    unfold girthParam
    omega
  · change L.len 0 * 2 + L.len 1 * 2 + L.len 2 * 0 + 2*L.len 2 = _
    unfold girthParam
    omega

omit L in
theorem trail_size {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsTrail) :
    p.toSubgraph.spanningCoe.edgeFinset.card = p.length := by
  have he : p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset,Subgraph.edgeSet_spanningCoe,Walk.mem_edges_toSubgraph,List.mem_toFinset]
  rw [he,List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges]

theorem cycle_choices {x : Node} {p : graph.Walk x x} (hp : p.IsCycle) :
    ∃ b : Choice, (∀ s, edge s ∈ p.edges ↔ b s.1 = 1) ∧ p.length = cost b ∧
    ((∃ v, b = faceBits v) ∨ (∃ i, b = quadBits i)) := by
  have hc := hp.isCycles_spanningCoe_toSubgraph
  have h := p.toSubgraph.spanningCoe_le
  obtain ⟨b,hb⟩ := paths_used h hc
  have hk : p.length = cost b := (trail_size hp.isTrail).symm.trans (card_cost h hb)
  refine ⟨b,?_,hk,?_⟩
  · intro s
    have hh := hb s
    rw [← Walk.mem_edges_toSubgraph,← Subgraph.edgeSet_spanningCoe,Fin.ext_iff,← hh,used]
    split <;> simp_all only [Fin.val_one,Nat.zero_ne_one]
  refine (seven b (fun v => ?_)).resolve_left ?_
  · rw [← valency_eq h hb]
    exact degree_zero_two hc _
  · rintro rfl
    change p.length = L.len 0 * 0 + L.len 1 * 0 + L.len 2 * 0 at hk
    have := hp.three_le_length
    omega

theorem cycle_lower (h : Admissible) {x : Node} {p : graph.Walk x x} (hp : p.IsCycle) :
    girthParam ≤ p.length := by
  obtain ⟨b,_,hk,⟨v,rfl⟩|⟨i,rfl⟩⟩ := cycle_choices hp
  · exact (hk.trans (face_cost v)).symm.le
  have := quad_cost i
  have := h.short i
  omega

end
end HG.KNRS.Tetra.Family
