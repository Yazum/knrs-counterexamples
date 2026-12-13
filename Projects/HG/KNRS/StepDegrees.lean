import Projects.HG.KNRS.NeighbourTally

/-! # Degree and size of an arbitrary subgraph, read on the steps -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph
open scoped Classical
noncomputable section

def used (H : SimpleGraph Node) (s : Step) : ℕ := if edge s ∈ H.edgeSet then 1 else 0

theorem used_binary (H : SimpleGraph Node) (s : Step) : used H s = 0 ∨ used H s = 1 := by
  unfold used
  split <;> simp

theorem used_all (s : Step) : used graph s = 1 := by
  rw [used,if_pos (by rw [edges]; exact ⟨s,rfl⟩)]

theorem edge_sum (f : Sym2 Node → ℕ) :
    ∑ z ∈ graph.edgeFinset, f z = ∑ s : Step, f (edge s) := by
  symm
  apply sum_bij (fun s _ => edge s)
  · exact fun _ _ => mem_edgeFinset.mpr (by rw [edges]; exact ⟨_,rfl⟩)
  · exact fun _ _ _ _ h => edge_injective h
  · intro b hb
    rw [mem_edgeFinset, edges] at hb
    obtain ⟨s,rfl⟩ := hb
    exact ⟨s,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

variable {H : SimpleGraph Node}

theorem restrict_edges (h : H ≤ graph) :
    H.edgeFinset = graph.edgeFinset.filter (fun z => z ∈ H.edgeSet) := by
  ext z
  simp only [mem_edgeFinset,mem_filter]
  exact ⟨fun hz => ⟨edgeSet_mono h hz,hz⟩,fun hz => hz.2⟩

omit L in
theorem sum_filter_nat {ι : Type} (p : ι → Prop) [DecidablePred p] (s : Finset ι) :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
  rw [sum_boole,Nat.cast_id]

theorem card_used (h : H ≤ graph) :
    H.edgeFinset.card = ∑ s, used H s := by
  rw [restrict_edges h,← sum_filter_nat,edge_sum]
  rfl

theorem incident_used (H : SimpleGraph Node) (x : Node) (s : Step) :
    (if edge s ∈ H.edgeSet ∧ x ∈ edge s then 1 else 0) =
    (if src s = x then used H s else 0) + (if dst s = x then used H s else 0) := by
  have hh : x ∈ edge s ↔ src s = x ∨ dst s = x := by simp [edge,Sym2.mem_iff,eq_comm]
  simp only [hh,used]
  have := ends_ne s
  split_ifs <;> simp_all

theorem degree_used (h : H ≤ graph) (x : Node) :
    (H.neighborSet x).ncard =
      (∑ s ∈ exits x, used H s) + ∑ s ∈ enters x, used H s := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,restrict_edges h,filter_filter]
  rw [← sum_filter_nat,edge_sum,exits,enters,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun s _ => incident_used H x s

theorem degree_inner (h : H ≤ graph) (e : Link) (j : Fin (internal e)) :
    (H.neighborSet (inner e j)).ncard = used H ⟨e,j.succ⟩ + used H ⟨e,j.castSucc⟩ := by
  rw [degree_used h,(inner_incidence e j).1,(inner_incidence e j).2,sum_singleton,sum_singleton]

theorem degrees (x : Node) : (graph.neighborSet x).ncard = degree (cls x) := by
  rw [degree_used le_rfl,← readAt_one,readAt_split]
  simp_rw [used_all]

theorem four_junctions :
    {x : Node | (graph.neighborSet x).ncard = 3} = Set.range Sum.inl := by
  ext x
  rw [Set.mem_setOf_eq,degrees]
  rcases x with v|⟨e,j⟩ <;> simp [cls,layer,degree]

theorem card_junctions : {x : Node | (graph.neighborSet x).ncard = 3}.ncard = 4 := by
  rw [four_junctions,Set.ncard_range_of_injective Sum.inl_injective,Nat.card_fin]

end
end HG.KNRS.Tetra.Family
