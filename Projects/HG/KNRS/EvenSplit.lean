import Projects.HG.KNRS.SimpleSplit
import Projects.HG.KNRS.FlattenIso
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Even replacements and a single subdivision for all positive multipliers -/

namespace HG.KNRS.Ends
open SimpleGraph
variable {V E : Type} (A : Ends V E) (r : E → ℕ)

def parity : Vert V r → Fin 2
  | .inl _ => 0
  | .inr ⟨_,i⟩ => ⟨(i.val+1)%2,Nat.mod_lt _ (by decide)⟩

theorem parity_left (s : Part r) :
    (parity r ((A.split r).a s)).val = s.2.val % 2 := by
  obtain ⟨e,i⟩ := s
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [next]; rfl

theorem parity_right (he : ∀ e, Even (r e+1)) (s : Part r) :
    (parity r ((A.split r).b s)).val = (s.2.val+1)%2 := by
  obtain ⟨e,i⟩ := s
  cases i using Fin.lastCases with
  | last => rw [finish]; exact (Nat.even_iff.mp (he e)).symm
  | cast i => rw [prev]; rfl

theorem bipartite (he : ∀ e, Even (r e+1)) : (A.split r).graph.IsBipartite := by
  have hs (s : Part r) : parity r ((A.split r).a s) ≠ parity r ((A.split r).b s) := by
    rw [Ne,Fin.ext_iff,parity_left,parity_right _ _ he]
    omega
  refine ⟨Coloring.mk (parity r) ?_⟩
  intro x y h
  obtain ⟨s,hp⟩ := ((fromEdgeSet_adj _).mp h).1
  rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs s
  · exact (hs s).symm

def multiple (n : ℕ) (e : E) := (r e+1)*n-1

theorem multiple_length {n : ℕ} (hn : 0 < n) (e : E) :
    multiple r n e + 1 = (r e+1)*n := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hn)

theorem multiplied_bipartite (he : ∀ e, Even (r e+1)) {n : ℕ} (hn : 0 < n) :
    (A.split (multiple r n)).graph.IsBipartite :=
  A.bipartite _ (fun e => by rw [multiple_length _ hn]; exact (he e).mul_right _)

variable [Fintype V] [Fintype E] {A}

theorem uniform (h : A.Simple) {n : ℕ} (hn : 0 < n) :
    UniformSubdivision (A.split r).graph (A.split (multiple r n)).graph n := by
  have ht : ProductLengths r (fun _ => n-1) (multiple r n) := by
    intro e
    rw [multiple_length r hn,Nat.sub_add_cancel hn]
  exact ⟨Part r,inferInstance,A.split r,repeatOn r (fun _ => n-1),
    (h.split r).presents,fun _ => Nat.sub_add_cancel hn,⟨A.flattenIso ht⟩⟩

end HG.KNRS.Ends
