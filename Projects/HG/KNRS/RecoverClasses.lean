import Projects.HG.KNRS.NeighbourTally

/-! # Neighbour counts distinguish every path class -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

theorem ordered (i : Hue) (j : Fin (height i)) :
    j.val+1 ≤ L.len i - (j.val+1) := by
  have h := j.isLt
  unfold height at h
  omega

theorem records {a b : Class} {n : ℕ} (hn : n ≤ girthParam+2)
    (h : ∀ i : Round, i.val < n → tally i a = tally i b) :
    ∀ k : ℕ, k < n → mark k a = mark k b := by
  intro k hk
  have he : degree a = degree b := h ⟨0,by omega⟩ (by simp; omega)
  rcases a with _ | ⟨i,x⟩ <;> rcases b with _ | ⟨j,y⟩
  · rfl
  · cases he
  · cases he
  change pulse k (x.val+1) (L.len i-(x.val+1)) = pulse k (y.val+1) (L.len j-(y.val+1))
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have ha := ordered i x
      have hb := ordered j y
      unfold pulse hit
      split_ifs <;> omega
    | succ k =>
      refine recover_next (by omega) (by omega) (ordered i x) (ordered j y)
        (fun m hm => ih m (by omega) (by omega)) ?_
      have hc := h ⟨k+1,by omega⟩ hk
      simpa [tally,count] using hc

theorem flag_determined (i : Round) (a b : Class)
    (h : ∀ j : Round, j < i → tally j a = tally j b) : flag i a = flag i b := by
  by_cases hi : i.val = 0
  · simp [flag,hi]
  simp only [flag,if_neg hi]
  exact records (n := i.val) i.isLt.le h _ (by omega)

theorem tally_separates (hl : Admissible) (a b : Class)
    (h : ∀ i : Round, tally i a = tally i b) : a = b := by
  have he : degree a = degree b := h ⟨0,by omega⟩
  rcases a with _ | ⟨i,x⟩ <;> rcases b with _ | ⟨j,y⟩
  · rfl
  · cases he
  · cases he
  have hp := records le_rfl (fun r _ => h r)
  obtain ⟨ha,hb⟩ := pulse_inj (N := girthParam) (ordered i x) (ordered j y)
    ((Nat.sub_le _ _).trans (len_le i)) (fun k hk => hp k (by omega))
  have hi : i = j := hl.distinct (by
    have := ordered i x
    have := ordered j y
    omega)
  subst j
  have hx : x = y := Fin.ext (by omega)
  rw [hx]

end HG.KNRS.Tetra.Family
