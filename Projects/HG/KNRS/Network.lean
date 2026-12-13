import Projects.HG.KNRS.TwoColours

/-! # Path networks for stripping a bipartite pattern of cycle rank at most two

Multiplicity matters. Suppressing a vertex can introduce a parallel path
or a returning path. The bound on induced edges survives these operations.
-/

namespace HG.KNRS.Paths
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

structure Arc (V : Type) where
  u : V
  v : V
  n : ℕ

abbrev Net (V : Type) := Multiset (Arc V)

def Arc.inside (S : Finset V) (e : Arc V) : Prop := e.u ∈ S ∧ e.v ∈ S
def Arc.hit (w : V) (e : Arc V) : Prop := w = e.u ∨ w = e.v
def Arc.other (w : V) (e : Arc V) : V := if w = e.u then e.v else e.u
def Arc.valid (c : V → Fin 2) (e : Arc V) : Prop :=
  0 < e.n ∧ (Even e.n ↔ c e.u = c e.v)

def arcs (G : Net V) (S : Finset V) := (G.filter (Arc.inside S)).card
def inc (G : Net V) (w : V) := G.filter (Arc.hit w)
def Sparse (G : Net V) := ∀ S : Finset V, arcs G S ≤ S.card + 1
def Valid (G : Net V) (c : V → Fin 2) := ∀ e ∈ G, e.valid c

variable {G : Net V} {c : V → Fin 2} {e f : Arc V} {w : V}

theorem Arc.ends (hw : e.hit w) :
    (e.u = w ∧ e.v = e.other w) ∨ (e.v = w ∧ e.u = e.other w) := by
  unfold Arc.hit at hw
  unfold Arc.other
  split <;> grind

theorem Arc.valid_at (hw : e.hit w) (h : e.valid c) :
    0 < e.n ∧ (Even e.n ↔ c w = c (e.other w)) := by
  rcases Arc.ends hw with ⟨ha,hb⟩|⟨ha,hb⟩
  · have ht := h.2
    rw [ha,hb] at ht
    exact ⟨h.1,ht⟩
  · have := h.2.trans (eq_comm (a := c e.u))
    rw [ha,hb] at this
    exact ⟨h.1,this⟩

theorem Arc.inside_at (hw : e.hit w) {S : Finset V} (hs : w ∈ S) :
    e.inside S ↔ e.other w ∈ S := by
  unfold Arc.inside
  rcases Arc.ends hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,hs]

theorem arcs_cons (G : Net V) (e : Arc V) (S : Finset V) :
    arcs (e ::ₘ G) S = (if e.inside S then 1 else 0) + arcs G S := by
  by_cases he : e.inside S <;> simp [arcs,he,add_comm]

theorem Sparse.tail (h : Sparse (e ::ₘ G)) : Sparse G := by
  intro S
  have := h S
  rw [arcs_cons] at this
  omega

theorem valid_cons : Valid (e ::ₘ G) c ↔ e.valid c ∧ Valid G c := by
  simp [Valid]

def joinArc (w : V) (e f : Arc V) : Arc V := ⟨e.other w,f.other w,e.n + f.n⟩

theorem join_valid (he : e.hit w) (hf : f.hit w) (hv : Valid (e ::ₘ f ::ₘ G) c) :
    Valid (joinArc w e f ::ₘ G) c := by
  rw [valid_cons,valid_cons] at hv
  obtain ⟨ha,hb⟩ := Arc.valid_at he hv.1
  obtain ⟨hc,hd⟩ := Arc.valid_at hf hv.2.1
  refine valid_cons.mpr ⟨⟨add_pos ha hc,?_⟩,hv.2.2⟩
  have ht : ∀ a b d : Fin 2, ((a = b ↔ a = d) ↔ b = d) := by decide
  change Even (e.n + f.n) ↔ c (e.other w) = c (f.other w)
  rw [Nat.even_add,hb,hd,ht]

theorem arcs_mono (G : Net V) {S T : Finset V} (h : S ⊆ T) : arcs G S ≤ arcs G T := by
  induction G using Multiset.induction_on with
  | empty => exact le_rfl
  | cons e G ih =>
    rw [arcs_cons,arcs_cons]
    exact add_le_add (by
      by_cases he : e.inside S
      · have ht : e.inside T := ⟨h he.1,h he.2⟩
        rw [if_pos he,if_pos ht]
      · rw [if_neg he]
        exact Nat.zero_le _) ih

theorem join_sparse (he : e.hit w) (hf : f.hit w) (hs : Sparse (e ::ₘ f ::ₘ G)) :
    Sparse (joinArc w e f ::ₘ G) := by
  intro S
  rw [arcs_cons]
  by_cases h : (joinArc w e f).inside S
  · rw [if_pos h]
    have hw := hs (insert w S)
    have h₁ : e.inside (insert w S) :=
      (Arc.inside_at he (mem_insert_self _ _)).mpr (mem_insert_of_mem h.1)
    have h₂ : f.inside (insert w S) :=
      (Arc.inside_at hf (mem_insert_self _ _)).mpr (mem_insert_of_mem h.2)
    rw [arcs_cons,arcs_cons,if_pos h₁,if_pos h₂] at hw
    have := arcs_mono G (subset_insert w S)
    have := card_insert_le w S
    omega
  rw [if_neg h,zero_add]
  exact hs.tail.tail S

end
end HG.KNRS.Paths
