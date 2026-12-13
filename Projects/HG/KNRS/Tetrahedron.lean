import Projects.HG.KNRS.Statements
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation

/-! # The three matching subdivisions of the tetrahedron

Each original edge has its own summand of internal vertices. The colours of
the four corners are 0,1,0,1. The two edges of length four join like colours.
-/

namespace HG.KNRS.Tetra
open SimpleGraph

abbrev Corner := Fin 4
abbrev Link := Fin 6

def tail : Link → Corner := ![0, 2, 0, 1, 0, 1]
def head : Link → Corner := ![1, 3, 2, 3, 3, 2]
def internal : Link → ℕ := ![2, 2, 3, 3, 4, 4]
def length (e : Link) := internal e + 1

abbrev Node := Corner ⊕ Σ e : Link, Fin (internal e)
abbrev Step := Σ e : Link, Fin (length e)

def inner (e : Link) (i : Fin (internal e)) : Node := .inr ⟨e,i⟩
def src (s : Step) : Node :=
  Fin.cons (α := fun _ => Node) (.inl (tail s.1)) (inner s.1) s.2
def dst (s : Step) : Node :=
  Fin.snoc (α := fun _ => Node) (inner s.1) (.inl (head s.1)) s.2

def edge (s : Step) : Sym2 Node := s(src s, dst s)
def graph := fromEdgeSet (Set.range edge)

def colour : Node → Fin 2
  | .inl v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩
  | .inr ⟨e,i⟩ => ⟨((tail e).val + i.val + 1) % 2, Nat.mod_lt _ (by decide)⟩

theorem opposite : ∀ e : Link, ∀ i : Fin (length e),
    colour (src ⟨e,i⟩) ≠ colour (dst ⟨e,i⟩) := by decide

theorem steps_opposite (s : Step) : colour (src s) ≠ colour (dst s) := opposite s.1 s.2

theorem bipartite : graph.IsBipartite := by
  refine ⟨Coloring.mk colour ?_⟩
  intro v w h
  obtain ⟨s,hs⟩ := ((fromEdgeSet_adj _).mp h).1
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact steps_opposite s
  · exact (steps_opposite s).symm

theorem edges : graph.edgeSet = Set.range edge := by
  rw [graph, edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨s,rfl⟩ := h
  exact fun he => steps_opposite s (congrArg colour (Sym2.mk_isDiag_iff.mp he))

set_option maxHeartbeats 4000000 in
theorem edge_injective : Function.Injective edge := by
  have h : ∀ e : Link, ∀ i : Fin (length e), ∀ f : Link, ∀ j : Fin (length f),
      (src ⟨e,i⟩ = src ⟨f,j⟩ ∧ dst ⟨e,i⟩ = dst ⟨f,j⟩ ∨
        src ⟨e,i⟩ = dst ⟨f,j⟩ ∧ dst ⟨e,i⟩ = src ⟨f,j⟩) →
          (⟨e,i⟩ : Step) = ⟨f,j⟩ := by decide +kernel
  exact fun s t ht => h s.1 s.2 t.1 t.2 (Sym2.eq_iff.mp ht)

theorem order : Fintype.card Node = 22 := by
  simp only [Node, Corner, Link, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem steps : Fintype.card Step = 24 := by
  simp only [Step, Link, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

theorem size : graph.edgeSet.ncard = 24 := by
  rw [edges, Set.ncard_range_of_injective edge_injective, Nat.card_eq_fintype_card, steps]

open scoped Classical in
theorem edge_prod {M : Type*} [CommMonoid M] (f : Sym2 Node → M) :
    ∏ z ∈ graph.edgeFinset, f z = ∏ s : Step, f (edge s) := by
  symm
  apply Finset.prod_bij (fun s _ => edge s)
  · exact fun s _ => mem_edgeFinset.mpr (by rw [edges]; exact ⟨s,rfl⟩)
  · exact fun _ _ _ _ h => edge_injective h
  · intro b hb
    rw [mem_edgeFinset, edges] at hb
    obtain ⟨s,rfl⟩ := hb
    exact ⟨s,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

end HG.KNRS.Tetra
