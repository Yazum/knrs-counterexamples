import Projects.HG.KNRS.Network

/-! # A sparse reduced network consists of three parallel paths -/

namespace HG.KNRS.Paths
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

variable [Fintype V] {G : Net V}

def active (G : Net V) : Finset V := univ.filter (fun w => 0 < (inc G w).card)

theorem active_iff {w : V} : w ∈ active G ↔ ∃ e ∈ G, e.hit w := by
  simp only [active,mem_filter,mem_univ,true_and,inc,Multiset.card_pos,Ne,Multiset.filter_eq_nil]
  push Not
  rfl

theorem endpoints {e : Arc V} (he : e ∈ G) : e.inside (active G) :=
  ⟨active_iff.mpr ⟨e,he,Or.inl rfl⟩,active_iff.mpr ⟨e,he,Or.inr rfl⟩⟩

theorem all_active (G : Net V) : arcs G (active G) = G.card := by
  rw [arcs, Multiset.filter_eq_self.mpr (fun _ he => endpoints he)]

def OpenPaths (G : Net V) := ∀ e ∈ G, e.u ≠ e.v

theorem total_inc (ho : OpenPaths G) : ∑ w, (inc G w).card = 2 * G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [inc]
  | cons e G ih =>
    have hne := ho e (by simp)
    have hi := ih (fun f hf => ho f (by simp [hf]))
    have he (w : V) : (inc (e ::ₘ G) w).card =
        (if w = e.u then 1 else 0) + (if w = e.v then 1 else 0) + (inc G w).card := by
      by_cases h : w = e.u
      · subst w
        simp [inc,Arc.hit,hne,add_comm]
      by_cases k : w = e.v
      · subst w
        simp [inc,Arc.hit,h,add_comm]
      simp [inc,Arc.hit,h,k]
    simp only [he,sum_add_distrib,hi,Multiset.card_cons]
    simp
    omega

theorem reduced {x : Arc V} (hx : x ∈ G) (hs : Sparse G) (ho : OpenPaths G)
    (hmin : ∀ w ∈ active G, 3 ≤ (inc G w).card) :
    G.card = 3 ∧ active G = {x.u,x.v} := by
  have h₁ : 3 * (active G).card ≤ 2 * G.card := by
    rw [← total_inc ho]
    calc
      _ = ∑ _ ∈ active G, 3 := by simp [mul_comm]
      _ ≤ ∑ w ∈ active G, (inc G w).card := sum_le_sum hmin
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h₂ := hs (active G)
  rw [all_active] at h₂
  have hsub : ({x.u,x.v} : Finset V) ⊆ active G := by
    simp [insert_subset_iff,(endpoints hx).1,(endpoints hx).2]
  have hcard : ({x.u,x.v} : Finset V).card = 2 := by simp [ho x hx]
  have := card_le_card hsub
  exact ⟨by omega,(eq_of_subset_of_card_le hsub (by omega)).symm⟩

omit [Fintype V] in
theorem peel {w : V} (h : (inc G w).card = 1) :
    ∃ e R, G = e ::ₘ R ∧ e.hit w ∧ ∀ f ∈ R, ¬f.hit w := by
  obtain ⟨e,he⟩ := Multiset.card_eq_one.mp h
  have ha := (Multiset.mem_filter.mp (show e ∈ inc G w by rw [he]; simp)).2
  refine ⟨e,G.filter (fun f => ¬f.hit w),?_,ha,fun f hf => (Multiset.mem_filter.mp hf).2⟩
  simpa using (show G = inc G w + G.filter (fun f => ¬f.hit w) from
    (Multiset.filter_add_not _ _).symm).trans (congrArg (· + G.filter (fun f => ¬f.hit w)) he)

omit [Fintype V] in
theorem splice {w : V} (h : (inc G w).card = 2) :
    ∃ e f R, G = e ::ₘ f ::ₘ R ∧ e.hit w ∧ f.hit w ∧ ∀ g ∈ R, ¬g.hit w := by
  obtain ⟨e,f,he⟩ := Multiset.card_eq_two.mp h
  have ha := (Multiset.mem_filter.mp (show e ∈ inc G w by rw [he]; simp)).2
  have hb := (Multiset.mem_filter.mp (show f ∈ inc G w by rw [he]; simp)).2
  refine ⟨e,f,G.filter (fun g => ¬g.hit w),?_,ha,hb,fun g hg => (Multiset.mem_filter.mp hg).2⟩
  have hd : G = inc G w + G.filter (fun g => ¬g.hit w) := (Multiset.filter_add_not _ _).symm
  rw [he] at hd
  simpa using hd

end
end HG.KNRS.Paths
