import Projects.HG.KNRS.FamilyEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Minor models and the three terminals in a branch set -/

namespace HG.KNRS.Tetra
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}

/-- Connectedness inside S. Paths of length zero are allowed. -/
def JoinedIn (R : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : R.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ S

/-- Branch-set definition of a K₄ minor. Extra edges are allowed. -/
structure MinorModel (R : SimpleGraph V) where
  bag : Corner → Set V
  inhabited : ∀ i, (bag i).Nonempty
  joined : ∀ i, JoinedIn R (bag i)
  unique : ∀ {i j x}, x ∈ bag i → x ∈ bag j → i = j
  adjacent : ∀ i j, i ≠ j → ∃ x ∈ bag i, ∃ y ∈ bag j, R.Adj x y

def HasK4Minor (R : SimpleGraph V) := Nonempty (MinorModel R)

theorem first_contact {x y : V} (p : R.Walk x y) (hp : p.IsPath)
    (T : Set V) (hy : y ∈ T) :
    ∃ z ∈ T, ∃ q : R.Walk x z, q.IsPath ∧ q.support ⊆ p.support ∧
    ∀ w ∈ q.support, w ∈ T → w = z := by
  induction p with
  | nil => exact ⟨_,hy,.nil,hp,by simp,by simp⟩
  | @cons u v t h p ih =>
    by_cases hu : u ∈ T
    · exact ⟨u,hu,.nil,by simp,by simp,by simp⟩
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨z,hz,q,hq,hsub,hc⟩ := ih hp.1 hy
    refine ⟨z,hz,.cons h q,(Walk.cons_isPath_iff _ _).mpr
      ⟨hq,fun h => hp.2 (hsub h)⟩,?_,?_⟩
    · rw [Walk.support_cons,Walk.support_cons]
      exact List.cons_subset_cons _ hsub
    · intro w hw ht
      rw [Walk.support_cons,List.mem_cons] at hw
      exact hc w (hw.resolve_left (by rintro rfl; contradiction)) ht

theorem tripod {S : Set V} (hs : JoinedIn R S) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ∃ z ∈ S, ∃ (p : R.Walk z a) (q : R.Walk z b) (r : R.Walk z c),
    p.IsPath ∧ q.IsPath ∧ r.IsPath ∧
    (∀ w ∈ p.support, w ∈ S) ∧ (∀ w ∈ q.support, w ∈ S) ∧ (∀ w ∈ r.support, w ∈ S) ∧
    (∀ w ∈ p.support, w ∈ q.support → w = z) ∧
    (∀ w ∈ p.support, w ∈ r.support → w = z) ∧
    (∀ w ∈ q.support, w ∈ r.support → w = z) := by
  obtain ⟨s,hp,h₁⟩ := hs a ha b hb
  obtain ⟨t,ht,h₂⟩ := hs c hc a ha
  obtain ⟨z,hz,r,hr,hsu,hc'⟩ := first_contact t ht {x | x ∈ s.support} s.start_mem_support
  have hz' : z ∈ s.support := hz
  obtain ⟨p,q,hpa,hqb,rfl⟩ := hp.mem_support_iff_exists_append.mp hz'
  have pl (w : V) (hw : w ∈ p.support) := (Walk.mem_support_append_iff p q).mpr (Or.inl hw)
  have qr (w : V) (hw : w ∈ q.support) := (Walk.mem_support_append_iff p q).mpr (Or.inr hw)
  refine ⟨z,h₁ _ hz',p.reverse,q,r.reverse,hpa.reverse,hqb,hr.reverse,?_,?_,?_,?_,?_,?_⟩
  · exact fun w h => h₁ w (pl w (by simpa using h))
  · exact fun w h => h₁ w (qr w h)
  · exact fun w h => h₂ w (hsu (by simpa using h))
  · intro w h k
    by_contra hne
    exact hp.ne_of_mem_support_of_append hne (by simpa using h) k rfl
  · exact fun w h k => hc' w (by simpa using k) (pl w (by simpa using h))
  · exact fun w h k => hc' w (by simpa using k) (qr w h)

end
end HG.KNRS.Tetra
