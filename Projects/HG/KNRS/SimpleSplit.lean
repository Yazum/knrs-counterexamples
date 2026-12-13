import Projects.HG.KNRS.Subdivision

/-! # Distinct edges of a subdivision, including unaltered edges -/

namespace HG.KNRS.Ends
open SimpleGraph
variable {V E : Type} {A : Ends V E} (r : E → ℕ)
open scoped Classical
noncomputable section

def position (A : Ends V E) (e : E) : Vert V r → ℕ
  | .inl x => if x = A.a e then 0 else r e + 1
  | .inr ⟨_,j⟩ => j.val+1

theorem pos_left (A : Ends V E) (s : Part r) :
    A.position r s.1 ((A.split r).a s) = s.2.val := by
  obtain ⟨e,i⟩ := s
  cases i using Fin.cases with
  | zero => rw [start]; simp [position]
  | succ j => rw [next]; rfl

theorem pos_right (h : A.Simple) (s : Part r) :
    A.position r s.1 ((A.split r).b s) = s.2.val+1 := by
  obtain ⟨e,i⟩ := s
  cases i using Fin.lastCases with
  | last => rw [finish]; simp [position,(h.diff e).symm]
  | cast j => rw [prev]; rfl

theorem owns (A : Ends V E) (s : Part r) {e : E} {j : Fin (r e)}
    (h : fresh r e j ∈ (A.split r).pair s) : e = s.1 := by
  obtain ⟨f,i⟩ := s
  rcases Sym2.mem_iff.mp h with h|h
  · cases i using Fin.cases with
    | zero => rw [start] at h; cases h
    | succ k => rw [next] at h; cases h; rfl
  · cases i using Fin.lastCases with
    | last => rw [finish] at h; cases h
    | cast k => rw [prev] at h; cases h; rfl

theorem has_fresh (A : Ends V E) (s : Part r) (h : 0 < r s.1) :
    ∃ j, fresh r s.1 j ∈ (A.split r).pair s := by
  obtain ⟨e,i⟩ := s
  cases i using Fin.cases with
  | zero =>
    let j : Fin (r e) := ⟨0,h⟩
    exact ⟨j,Sym2.mem_iff.mpr (Or.inr (A.prev r e j).symm)⟩
  | succ k => exact ⟨k,Sym2.mem_iff.mpr (Or.inl (A.next r e k).symm)⟩

theorem untouched (A : Ends V E) (s : Part r) (h : r s.1 = 0) :
    (A.split r).pair s = Sym2.map Sum.inl (A.pair s.1) := by
  obtain ⟨e,i⟩ := s
  have ha : i = 0 := Fin.ext (by simp only [Fin.val_zero]; dsimp only at h; omega)
  have hb : i = Fin.last (r e) := Fin.ext (by simp only [Fin.val_last]; dsimp only at h; omega)
  have hu : (A.split r).a ⟨e,i⟩ = .inl (A.a e) := by rw [ha,start]
  have hv : (A.split r).b ⟨e,i⟩ = .inl (A.b e) := by rw [hb,finish]
  rw [pair,hu,hv]
  rfl

theorem same_owner (h : A.Simple) {s t : Part r}
    (he : (A.split r).pair s = (A.split r).pair t) : s.1 = t.1 := by
  by_cases hs : 0 < r s.1
  · obtain ⟨j,hj⟩ := A.has_fresh r s hs
    rw [he] at hj
    exact A.owns r t hj
  by_cases ht : 0 < r t.1
  · obtain ⟨j,hj⟩ := A.has_fresh r t ht
    rw [← he] at hj
    exact (A.owns r s hj).symm
  rw [A.untouched r s (by omega),A.untouched r t (by omega)] at he
  exact h.unique (Sym2.map.injective Sum.inl_injective he)

theorem Simple.split (h : A.Simple) : (A.split r).Simple := by
  constructor
  · intro s he
    have hp := A.pos_left r s
    rw [he,pos_right r h] at hp
    omega
  rintro ⟨e,i⟩ ⟨f,j⟩ he
  have hf : e = f := same_owner r h he
  subst f
  have hl := A.pos_left r ⟨e,i⟩
  have hr := pos_right r h ⟨e,i⟩
  rcases Sym2.eq_iff.mp he with ⟨ha,_⟩|⟨ha,hb⟩
  · rw [ha] at hl
    exact congrArg (Sigma.mk e) (Fin.ext (hl.symm.trans (A.pos_left r ⟨e,j⟩)))
  rw [ha] at hl
  rw [hb] at hr
  have ht : i.val = j.val+1 := hl.symm.trans (pos_right r h ⟨e,j⟩)
  have hu : i.val+1 = j.val := hr.symm.trans (A.pos_left r ⟨e,j⟩)
  omega

end
end HG.KNRS.Ends
