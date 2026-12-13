import Projects.HG.KNRS.Triple

/-! # Complete the low-rank network inequality by elimination -/

namespace HG.KNRS.Paths
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

open KNRSKernels
variable {X : Type} [Fintype X] {μ : FiniteProbability X} {P : SymmetricKernel X}
local notation "W" => kernelPower μ P
variable (h : PositiveMarkov μ P) {G : Net V} {w : V} {e f : Arc V}
include h
variable [Fintype V] [Nonempty X]

theorem sparse_count {c : V → Fin 2} (hs : Sparse G) (hv : Valid G c) : 1 ≤ count μ P G := by
  induction G using WellFounded.induction (measure (fun T : Net V => T.card)).wf with
  | h G ih =>
    by_cases hz : G = 0
    · subst G
      simp [count,average,weight]
    by_cases ho : OpenPaths G
    swap
    · unfold OpenPaths at ho
      push Not at ho
      obtain ⟨e,he,hloop⟩ := ho
      obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem he
      rw [valid_cons] at hv
      have hr : R.card < (e ::ₘ R).card := by simp
      exact (ih R hr hs.tail hv.2).trans (drop_return h hloop hv.1)
    by_cases hmin : ∀ w ∈ active G, 3 ≤ (inc G w).card
    · obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hz
      obtain ⟨he,_⟩ := reduced hi hs ho hmin
      obtain ⟨e,f,j,rfl⟩ := Multiset.card_eq_three.mp he
      exact triple h hv ho (reduced (x := e) (by simp) hs ho hmin).2
    push Not at hmin
    obtain ⟨w,hw,hlt⟩ := hmin
    have hp := (Finset.mem_filter.mp hw).2
    rcases (show (inc G w).card = 1 ∨ (inc G w).card = 2 by omega) with hd|hd
    · obtain ⟨e,R,rfl,he,hR⟩ := peel hd
      rw [leaf h he (ho e (by simp)) hR]
      exact ih R (show R.card < (e ::ₘ R).card by simp) hs.tail (valid_cons.mp hv).2
    · obtain ⟨e,f,R,rfl,he,hf,hR⟩ := splice hd
      rw [through h he hf (ho e (by simp)) (ho f (by simp)) hR]
      exact ih _ (show (joinArc w e f ::ₘ R).card < (e ::ₘ f ::ₘ R).card by simp)
        (join_sparse he hf hs) (join_valid he hf hv)

end
end HG.KNRS.Paths
