import Projects.HG.KNRS.FamilyMiddle
import Projects.HG.KNRS.Signs

/-! # A unique marked incidence for every role translation -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open scoped Classical
noncomputable section

def marked {F : Type} (a : Atom F) (i : Hue) : Bool :=
  match a with
  | .inl x => decide (x.1 = 0 ∧ i = 0)
  | .inr _ => false

def markAt (b : Corner) (x : Node) (i : Hue) : Bool :=
  match x with
  | .inl v => decide (translate b v = 0 ∧ i = 0)
  | .inr _ => false

def stepMark (b : Corner) (s : Step) : Bool :=
  xor (markAt b (src s) (hue s.1)) (markAt b (dst s) (hue s.1))

omit L in
theorem marked_corner : ∀ b : Corner, ∃ e : Link, ∃ d : Bool, ∀ f : Link,
    ((translate b (tail f) = 0 ∧ hue f = 0) ↔ f = e ∧ d = true) ∧
    ((translate b (head f) = 0 ∧ hue f = 0) ↔ f = e ∧ d = false) := by decide +kernel

theorem first_ne_last (e f : Link) : firstStep e ≠ lastStep f := by
  intro h
  have he := congrArg src h
  rw [src0,src_last] at he
  cases he

theorem single_mark (b : Corner) : ∃ s : Step, ∀ t : Step, stepMark b t = true ↔ t = s := by
  obtain ⟨e,d,he⟩ := marked_corner b
  refine ⟨if d then firstStep e else lastStep e,?_⟩
  rintro ⟨f,i⟩
  have h₁ : firstStep f = firstStep e ↔ f = e :=
    ⟨fun h => congrArg Sigma.fst h,congrArg firstStep⟩
  have h₂ : lastStep f = lastStep e ↔ f = e :=
    ⟨fun h => congrArg Sigma.fst h,congrArg lastStep⟩
  obtain ⟨hs,ht⟩ := he f
  rcases step_cases ⟨f,i⟩ with h|h|⟨j,k,h,g,_⟩
  · change (⟨f,i⟩ : Step) = firstStep f at h
    rw [h,stepMark,src0,dst_first]
    change (xor (decide (translate b (tail f) = 0 ∧ hue f = 0)) false = true ↔ _)
    cases d <;> simp [hs,h₁,first_ne_last]
  · change (⟨f,i⟩ : Step) = lastStep f at h
    rw [h,stepMark,dst_last,src_last]
    change (xor false (decide (translate b (head f) = 0 ∧ hue f = 0)) = true ↔ _)
    cases d <;> simp [ht,h₂,(first_ne_last e f).symm]
  · have hu : src ⟨f,i⟩ = inner f j := (src_inner _ f j).mpr (congrArg (Sigma.mk f) h)
    have hv : dst ⟨f,i⟩ = inner f k := (dst_inner _ f k).mpr (congrArg (Sigma.mk f) g)
    rw [stepMark,hu,hv]
    refine iff_of_false (by simp [markAt,inner]) ?_
    intro h'
    split at h'
    · rw [h',src0] at hu; cases hu
    · rw [h',dst_last] at hv; cases hv

theorem product_mark (b : Corner) : ∏ s, sign (stepMark b s) = -1 := by
  obtain ⟨s,hs⟩ := single_mark b
  simp [sign,hs]

theorem no_two_cores (e : Link) (j : Fin (length e)) :
    cls (src ⟨e,j⟩) ≠ none ∨ cls (dst ⟨e,j⟩) ≠ none := by
  obtain ⟨i,h⟩ := touches_inner ⟨e,j⟩
  rcases Sym2.mem_iff.mp h with he|he
  · left; rw [← he]; exact layer_ne _ _
  · right; rw [← he]; exact layer_ne _ _

variable {F : Type} [Field F]

theorem Good.edge_owner {f : Node → Atom F} (h : Good f) (s : Step) {t : Tag F}
    (ht : common (f (src s)) (f (dst s)) t) :
    owner t = (readWire (hue s.1) (f (.inl (tail s.1)))).1 := by
  have he := common_owner ht (hue s.1)
    (by rw [h.1]; exact (serves_step s).1) (by rw [h.1]; exact (serves_step s).2)
    (by rw [h.1,h.1]; exact no_two_cores s.1 s.2)
  rw [he]
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨ha,_⟩|⟨_,j,ha,_⟩|⟨j,_,ha,_⟩
  · rw [ha]
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)

theorem live_owner (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    owner t = move u.1 s.1 := (live_good u).edge_owner s ht

theorem mark_live (u : Live F) (x : Node) (i : Hue) :
    marked (liveMap u x) i = markAt u.1 x i := by
  rcases x with v|⟨e,j⟩
  · rfl
  · change marked (place (layer e j) (along _ _ e)) i = false
    rfl

def pole (a : Atom F) (t : Tag F) := marked a (hue (owner t))

theorem live_pair (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    sign (pole (liveMap u (src s)) t) * sign (pole (liveMap u (dst s)) t) =
      sign (stepMark u.1 s) := by
  simp only [pole, live_owner u s ht, move_hue,mark_live,sign_pair,stepMark]

end
end HG.KNRS.Tetra.Family
