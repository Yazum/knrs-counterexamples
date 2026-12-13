import Projects.HG.KNRS.Tetrahedron

/-! # The four refining questions for the 3,4,5 subdivision

The six classes, in order, are corners, the interiors of 3-paths, the
outside and middle of 4-paths, and the outside and middle of 5-paths.
Count all neighbours, then corner neighbours, then neighbours next to
corners, then neighbours at the middle of a 4-path.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Class := Fin 6
abbrev Round := Fin 4

def layer (e : Link) (i : Fin (internal e)) : Class :=
  if e.val < 2 then 1 else if e.val < 4 then (if i.val = 1 then 3 else 2)
    else if i.val = 0 ∨ i.val = 3 then 4 else 5

def cls : Node → Class
  | .inl _ => 0
  | .inr ⟨e,i⟩ => layer e i

def flag : Round → Class → ℕ :=
  ![![1,1,1,1,1,1], ![1,0,0,0,0,0], ![0,1,1,0,1,0], ![0,0,0,1,0,0]]

def tally : Round → Class → ℕ :=
  ![![3,2,2,2,2,2], ![0,1,1,0,1,0], ![3,1,0,2,0,1], ![0,0,1,0,0,0]]

def readAt (f : Node → ℕ) (x : Node) :=
  ∑ s : Step, ((if src s = x then f (dst s) else 0) +
                (if dst s = x then f (src s) else 0))

set_option maxHeartbeats 4000000 in
theorem tally_correct : ∀ (i : Round) (x : Node),
    readAt (fun y => flag i (cls y)) x = tally i (cls x) := by decide +kernel

theorem flag_determined : ∀ (i : Round) (a b : Class),
    (∀ j : Round, j < i → tally j a = tally j b) → flag i a = flag i b := by decide +kernel

theorem tally_separates : ∀ a b : Class,
    (∀ i, tally i a = tally i b) → a = b := by decide +kernel

theorem tally_bound : ∀ (i : Round) (a : Class), tally i a ≤ 3 := by decide

theorem flag_bound : ∀ (i : Round) (a : Class), flag i a ≤ 1 := by decide

theorem readAt_duality (f : Node → ℕ) (g : Node → ℝ) :
    (∑ s : Step, (g (src s) * f (dst s) + g (dst s) * f (src s))) =
      ∑ x, g x * readAt f x := by
  simp only [readAt,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [mul_add,mul_ite,sum_add_distrib]

end HG.KNRS.Tetra
