import Projects.HG.KNRS.CycleChoices
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # Realization of all seven cycles and exact girth -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph
open scoped Classical
noncomputable section

abbrev Circuit := Corner ⊕ Hue
def bits : Circuit → Choice := Sum.elim faceBits quadBits

def circuitGraph (c : Circuit) : SimpleGraph Node :=
  fromEdgeSet (edge '' {s | bits c s.1 = 1})

theorem circuit_le (c : Circuit) : circuitGraph c ≤ graph := by
  intro x y h
  obtain ⟨⟨s,_,he⟩,hne⟩ := (fromEdgeSet_adj _).mp h
  exact (fromEdgeSet_adj _).mpr ⟨⟨s,he⟩,hne⟩

theorem circuit_mem (c : Circuit) (s : Step) :
    edge s ∈ (circuitGraph c).edgeSet ↔ bits c s.1 = 1 := by
  rw [circuitGraph,edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨t,ht,he⟩,_⟩
    exact edge_injective he ▸ (show bits c t.1 = 1 from ht)
  · exact fun h => ⟨⟨s,h,rfl⟩, fun hd => ends_ne s (Sym2.mk_isDiag_iff.mp hd)⟩

theorem circuit_used (c : Circuit) (s : Step) :
    used (circuitGraph c) s = (bits c s.1).val := by
  simp only [used, circuit_mem]
  generalize bits c s.1 = u
  fin_cases u <;> decide

theorem circuit_cycles (c : Circuit) : (circuitGraph c).IsCycles := by
  intro x hx
  have hp := Set.ncard_pos (s := (circuitGraph c).neighborSet x) |>.mpr hx
  rcases x with v|⟨e,i⟩
  · rw [valency_eq (circuit_le c) (circuit_used c)] at hp ⊢
    have h : ∀ d v, 0 < valency (bits d) v → valency (bits d) v = 2 := by decide +kernel
    exact h c v hp
  · change 0 < ((circuitGraph c).neighborSet (inner e i)).ncard at hp
    change ((circuitGraph c).neighborSet (inner e i)).ncard = 2
    rw [degree_inner (circuit_le c),circuit_used,circuit_used] at hp ⊢
    dsimp only at hp ⊢
    omega

omit L in
theorem incomparable : ∀ c d : Circuit, (∀ e, bits c e = 1 → bits d e = 1) → c = d := by
  decide +kernel

theorem realise (c : Circuit) :
    ∃ (x : Node) (p : graph.Walk x x), p.IsCycle ∧
      (∀ s, edge s ∈ p.edges ↔ bits c s.1 = 1) ∧ p.length = cost (bits c) := by
  have hn : ∀ d, ∃ e, bits d e = 1 := by decide +kernel
  obtain ⟨e,he⟩ := hn c
  have ha : (circuitGraph c).Adj (src (firstStep e)) (dst (firstStep e)) :=
    (circuit_mem c (firstStep e)).mpr he
  obtain ⟨x,q,hq,_⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨ha,(circuit_cycles c).reachable_deleteEdges ha⟩
  have hp := hq.mapLe (circuit_le c)
  obtain ⟨b,hb,hk,hd⟩ := cycle_choices hp
  have hex : ∃ d, b = bits d := by
    rcases hd with ⟨v,rfl⟩|⟨i,rfl⟩
    · exact ⟨.inl v,rfl⟩
    · exact ⟨.inr i,rfl⟩
  obtain ⟨d,rfl⟩ := hex
  have heq : d = c := by
    apply incomparable
    intro e he
    have hm := (hb (firstStep e)).mpr he
    rw [Walk.edges_mapLe_eq_edges,← Walk.mem_edges_toSubgraph,← Subgraph.edgeSet_spanningCoe] at hm
    exact (circuit_mem c (firstStep e)).mp (edgeSet_mono q.toSubgraph.spanningCoe_le hm)
  subst d
  exact ⟨x,_,hp,hb,hk⟩

theorem shortest (h : Admissible) : graph.girth = girthParam := by
  obtain ⟨x,p,hp,_,he⟩ := realise (.inl 0)
  have hn : ¬graph.IsAcyclic := fun ha => ha p hp
  obtain ⟨y,q,hq,heq⟩ := exists_girth_eq_length.mpr hn
  exact le_antisymm ((girth_le_length hp).trans_eq (he.trans (face_cost 0)))
    (heq.symm ▸ cycle_lower h hq)

end
end HG.KNRS.Tetra.Family
