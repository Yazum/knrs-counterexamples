import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.Tuple.Basic

/-! # Edge lists and subdivisions

An edge index labels an unordered edge exactly once. A replacement has one
fresh vertex for each internal position of each path. Zero internal vertices
means an unchanged edge. The target graph is specified up to graph isomorphism.
-/

namespace HG.KNRS
open SimpleGraph
variable {V E W : Type}

structure Ends (V E : Type) where
  a : E → V
  b : E → V

namespace Ends

def pair (A : Ends V E) (e : E) : Sym2 V := s(A.a e,A.b e)
def graph (A : Ends V E) := fromEdgeSet (Set.range A.pair)

structure Simple (A : Ends V E) : Prop where
  diff : ∀ e, A.a e ≠ A.b e
  unique : Function.Injective A.pair

structure Presents (A : Ends V E) (G : SimpleGraph V) : Prop extends A.Simple where
  covers : Set.range A.pair = G.edgeSet

variable {A : Ends V E} {G : SimpleGraph V}

theorem Simple.presents (h : A.Simple) : A.Presents A.graph := by
  refine ⟨h,?_⟩
  rw [graph,edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun hz => ⟨hz,?_⟩,fun hz => hz.1⟩
  obtain ⟨e,rfl⟩ := hz
  exact fun hd => h.diff e (Sym2.mk_isDiag_iff.mp hd)

theorem Presents.graph_eq (h : A.Presents G) : A.graph = G :=
  edgeSet_inj.mp (h.toSimple.presents.covers.symm.trans h.covers)

theorem Presents.adj (h : A.Presents G) (e : E) : G.Adj (A.a e) (A.b e) := by
  change A.pair e ∈ G.edgeSet
  rw [← h.covers]
  exact ⟨e,rfl⟩

variable (V) (r : E → ℕ)

abbrev Vert := V ⊕ Σ e, Fin (r e)
abbrev Part := Σ e, Fin (r e + 1)
variable {V}

def fresh (e : E) (i : Fin (r e)) : Vert V r := .inr ⟨e,i⟩

def split (A : Ends V E) : Ends (Vert V r) (Part r) where
  a s := Fin.cons (α := fun _ => Vert V r) (.inl (A.a s.1)) (fresh r s.1) s.2
  b s := Fin.snoc (α := fun _ => Vert V r) (fresh r s.1) (.inl (A.b s.1)) s.2

variable (A : Ends V E)

theorem start (e : E) : (A.split r).a ⟨e,0⟩ = .inl (A.a e) := rfl
theorem finish (e : E) : (A.split r).b ⟨e,Fin.last (r e)⟩ = .inl (A.b e) := by
  simp [split]
theorem next (e : E) (i : Fin (r e)) :
    (A.split r).a ⟨e,i.succ⟩ = fresh r e i := by simp [split]
theorem prev (e : E) (i : Fin (r e)) :
    (A.split r).b ⟨e,i.castSucc⟩ = fresh r e i := by simp [split]

def walkAt (e : E) (j : ℕ) : Vert V r :=
  if h : j = 0 then .inl (A.a e)
  else if hj : j ≤ r e then fresh r e ⟨j-1,by omega⟩ else .inl (A.b e)

theorem at_zero (e : E) : A.walkAt r e 0 = .inl (A.a e) := by simp [walkAt]
theorem at_last (e : E) : A.walkAt r e (r e+1) = .inl (A.b e) := by simp [walkAt]
theorem at_fresh (e : E) (i : Fin (r e)) :
    A.walkAt r e (i.val+1) = fresh r e i := by
  simp [walkAt,show i.val + 1 ≤ r e from i.isLt]

theorem at_left (e : E) (i : Fin (r e+1)) :
    A.walkAt r e i.val = (A.split r).a ⟨e,i⟩ := by
  cases i using Fin.cases with
  | zero => exact at_zero _ _ _
  | succ i => rw [next]; exact at_fresh _ _ _ _

theorem at_right (e : E) (i : Fin (r e+1)) :
    A.walkAt r e (i.val+1) = (A.split r).b ⟨e,i⟩ := by
  cases i using Fin.lastCases with
  | last => rw [finish]; exact at_last _ _ _
  | cast i => rw [prev]; exact at_fresh _ _ _ _

end Ends

def Subdivision (G : SimpleGraph V) (H : SimpleGraph W) (allowed : ℕ → Prop) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (A : Ends V E) (r : E → ℕ),
    A.Presents G ∧ (∀ e, allowed (r e + 1)) ∧ Nonempty ((A.split r).graph ≃g H)

abbrev UniformSubdivision (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) : Prop :=
  Subdivision G H (· = n)

end HG.KNRS
