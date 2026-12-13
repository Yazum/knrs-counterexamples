import Projects.HG.KNRS.Girth
import Projects.HG.KNRS.FamilyPaths
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Bipartiteness, connectedness and cycle rank of the matching subdivision -/

namespace HG.KNRS

noncomputable def cycleRank {V : Type} [Finite V] (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V

namespace Tetra.Family
open SimpleGraph
variable [L : Layout]

def baseShade : Corner → ℕ := ![0,L.len 0,L.len 1,L.len 2]

def shade : Node → Fin 2
  | .inl v => ⟨baseShade v % 2, Nat.mod_lt _ (by decide)⟩
  | .inr ⟨e,j⟩ => ⟨(baseShade (tail e)+j.val+1) % 2, Nat.mod_lt _ (by decide)⟩

theorem head_shade (hg : Even girthParam) (e : Link) :
    baseShade (head e) % 2 = (baseShade (tail e) + length e) % 2 := by
  rw [length_eq]
  rw [Nat.even_iff,girthParam] at hg
  fin_cases e
  · change (L.len 0)%2 = (0 + L.len 0)%2
    omega
  · change (L.len 2)%2 = (L.len 1 + L.len 0)%2
    omega
  · change (L.len 1)%2 = (0 + L.len 1)%2
    omega
  · change (L.len 2)%2 = (L.len 0 + L.len 1)%2
    omega
  · change (L.len 2)%2 = (0 + L.len 2)%2
    omega
  · change (L.len 1)%2 = (L.len 0 + L.len 2)%2
    omega

theorem src_shade (s : Step) : (shade (src s)).val = (baseShade (tail s.1)+s.2.val)%2 := by
  obtain ⟨e,i⟩ := s
  change Fin (internal e+1) at i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [src_succ]; rfl

theorem dst_shade (hg : Even girthParam) (s : Step) :
    (shade (dst s)).val = (baseShade (tail s.1)+s.2.val+1)%2 := by
  obtain ⟨e,i⟩ := s
  change Fin (internal e+1) at i
  cases i using Fin.lastCases with
  | last =>
    change (shade (dst (lastStep e))).val = (baseShade (tail e) + internal e + 1)%2
    rw [dst_last,add_assoc]
    exact head_shade hg e
  | cast j => rw [dst_cast]; rfl

theorem two_colours (hg : Even girthParam) : graph.IsBipartite := by
  have hstep (s : Step) : shade (src s) ≠ shade (dst s) := by
    rw [Ne,Fin.ext_iff,src_shade,dst_shade hg]
    omega
  refine ⟨Coloring.mk shade ?_⟩
  intro v w h
  obtain ⟨s,hs⟩ := ((fromEdgeSet_adj _).mp h).1
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hstep s
  · exact (hstep s).symm

theorem bipartite_iff : graph.IsBipartite ↔ Even girthParam := by
  refine ⟨fun h => ?_, two_colours⟩
  obtain ⟨x,p,_,_,he⟩ := realise (.inl 0)
  exact (he.trans (face_cost 0)) ▸ two_colorable_iff_forall_loop_even.mp h x p

theorem single_component (x : Node) :
    graph.connectedComponentMk x = graph.connectedComponentMk (.inl 0) := by
  have hed (s : Step) : graph.Adj (src s) (dst s) := by
    change edge s ∈ graph.edgeSet
    rw [edges]
    exact ⟨s,rfl⟩
  have he (e : Link) := constant_path e graph.connectedComponentMk
    (fun i => ConnectedComponent.connectedComponentMk_eq_of_adj (hed ⟨e,i⟩))
  have hc (v : Corner) : graph.connectedComponentMk (.inl v) =
      graph.connectedComponentMk (.inl 0) := by
    fin_cases v
    · rfl
    · exact (he 0).1.symm
    · exact (he 2).1.symm
    · exact (he 4).1.symm
  rcases x with v|⟨e,j⟩
  · exact hc v
  · exact ((he e).2 j).trans (hc _)

theorem connected : graph.Connected := by
  refine ⟨?_⟩
  exact fun x y => ConnectedComponent.exact ((single_component x).trans (single_component y).symm)

theorem rank_three : cycleRank graph = 3 := by
  have hc : Nat.card graph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨connected.preconnected.subsingleton_connectedComponent,
      ⟨graph.connectedComponentMk (.inl 0)⟩⟩
  rw [cycleRank,hc,size,Nat.card_eq_fintype_card,order]
  have := param_pos (L := L)
  omega

end Tetra.Family
end HG.KNRS
