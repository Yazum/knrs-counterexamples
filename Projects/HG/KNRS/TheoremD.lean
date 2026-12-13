import Projects.HG.KNRS.BadMultiples
import Projects.HG.KNRS.Routes

/-! # Theorem D. From a minor to one subdivision with all positive multipliers -/

namespace HG.KNRS.Tetra
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}

namespace Routing
open Ends
variable (T : Routing R)

def mapVertex : Vert Corner T.slots → V
  | .inl v => T.hub v
  | .inr ⟨e,i⟩ => T.inside e i

theorem injective : Function.Injective T.mapVertex := by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) h
  · exact congrArg Sum.inl (T.hub_injective h)
  · exact (T.inside_ne f j v h.symm).elim
  · exact (T.inside_ne e i w h).elim
  · have hf := T.same_link e f i j h
    subst f
    rw [T.inside_inj e (show T.inside e i = T.inside e j from h)]

theorem left (e : Link) (i : Fin (T.slots e + 1)) :
    T.mapVertex ((Family.frame.split T.slots).a ⟨e,i⟩) = (T.route e).getVert i.val := by
  cases i using Fin.cases with
  | zero => rw [start,Fin.val_zero,Walk.getVert_zero]; rfl
  | succ j => rw [Ends.next]; rfl

theorem right (e : Link) (i : Fin (T.slots e + 1)) :
    T.mapVertex ((Family.frame.split T.slots).b ⟨e,i⟩) = (T.route e).getVert (i.val+1) := by
  cases i using Fin.lastCases with
  | last => rw [finish,Fin.val_last,T.size,Walk.getVert_length]; rfl
  | cast j => rw [prev]; rfl

def core : Core R where
  r := T.slots
  j := ⟨T.mapVertex,T.injective⟩
  adj := by
    rintro ⟨e,i⟩
    change R.Adj (T.mapVertex _) (T.mapVertex _)
    rw [T.left,T.right]
    exact (T.route e).adj_getVert_succ (i.isLt.trans_eq (T.size e))

end Routing

theorem HasK4Minor.topological (h : HasK4Minor R) : Nonempty (Core R) :=
  h.routing.map Routing.core

end
end HG.KNRS.Tetra

namespace HG.KNRS
open Tetra
variable {V : Type} [Fintype V] {R : SimpleGraph V}

theorem theoremD (h : HasK4Minor R) (M : ℕ) (hM : 0 < M) : BadMultiples R M := by
  obtain ⟨C⟩ := h.topological
  exact C.all_multiples hM

theorem necessary_minor_exclusion (h :
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      Subdivision R G (fun k => 1 ≤ k) → G.IsBipartite →
      Bound G false ∨ Bound G true ∨ Sidorenko G) : ¬HasK4Minor R := by
  classical
  intro hm
  obtain ⟨C⟩ := hm.topological
  obtain ⟨ho,hr,hs,_⟩ := (C.base_failure one_pos).failures
  rcases h _ (C.Base 1) (C.base_subdivision one_pos) (C.base_bipartite one_pos) with h|h|h
  · exact ho h
  · exact hr h
  · exact hs h

end HG.KNRS
