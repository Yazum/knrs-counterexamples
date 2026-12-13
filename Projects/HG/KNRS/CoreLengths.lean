import Projects.HG.KNRS.Core

/-! # Fix all lengths before choosing the multiplier

A common multiple of the six chain sizes lets us give equal even lengths
to the steps within each chain. All other edges are longer than the girth.
-/

namespace HG.KNRS.Tetra
open SimpleGraph Ends Finset
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}
namespace Core
variable (C : Core R) (M : ℕ)

def scale := 2*M * ∏ e, (C.r e + 1)

theorem scale_pos (hM : 0 < M) : 0 < C.scale M := by
  unfold scale
  exact Nat.mul_pos (by omega) (prod_pos fun _ _ => Nat.succ_pos _)

def chunk (e : Link) :=
  2*M * (Family.exampleA.len (hue e) * ∏ f ∈ univ.erase e, (C.r f+1))

theorem chunk_min (e : Link) : M ≤ C.chunk M e := by
  have h : 0 < Family.exampleA.len (hue e) := lt_of_lt_of_le (by decide) (Family.exampleA.long _)
  have hp := Nat.mul_pos h (show 0 < ∏ f ∈ univ.erase e, (C.r f+1) from
    prod_pos fun _ _ => Nat.succ_pos _)
  exact (show M ≤ 2*M by omega).trans (Nat.le_mul_of_pos_right _ hp)

theorem chunk_total (e : Link) :
    (C.r e + 1) * C.chunk M e = C.scale M * Family.exampleA.len (hue e) := by
  rw [chunk,scale,← prod_erase_mul _ _ (mem_univ e)]
  ring

def otherLength := 2 * (12*C.scale M + M)
def replacement : C.Labels → ℕ := Sum.elim (fun s => C.chunk M s.1 - 1)
  (fun _ => C.otherLength M - 1)

theorem on_core (hM : 0 < M) (s : Part C.r) :
    C.replacement M (.inl s) + 1 = C.chunk M s.1 :=
  Nat.sub_add_cancel (hM.trans_le (C.chunk_min M s.1))

theorem on_extra (hM : 0 < M) (s : C.Extra) :
    C.replacement M (.inr s) + 1 = C.otherLength M :=
  Nat.sub_add_cancel (show 0 < C.otherLength M by unfold otherLength; omega)

theorem even_all (hM : 0 < M) (s : C.Labels) : Even (C.replacement M s + 1) := by
  rcases s with s|s
  · rw [C.on_core M hM,chunk,mul_assoc]
    exact even_two_mul _
  rw [C.on_extra M hM,otherLength]
  exact even_two_mul _

theorem long_all (hM : 0 < M) (s : C.Labels) : M ≤ C.replacement M s + 1 := by
  rcases s with s|s
  · rw [C.on_core M hM]
    exact C.chunk_min M _
  rw [C.on_extra M hM,otherLength]
  omega

variable {M} {n : ℕ} (hM : 0 < M) (hn : 0 < n)

def stretched (M n : ℕ) (e : Link) := C.chunk M e * n - 1

abbrev lengths (hM : 0 < M) (hn : 0 < n) : Family.Layout :=
  Family.multiple (C.scale M * n) (Nat.mul_pos (C.scale_pos M hM) hn)

theorem eligible : @Family.Admissible (C.lengths hM hn) :=
  @Family.Admissible.scaled_ok Family.exampleA Family.example_ok _ (Nat.mul_pos (C.scale_pos M hM) hn)

theorem circumference : @Family.girthParam (C.lengths hM hn) = C.scale M * n * 12 :=
  @Family.scaled_param Family.exampleA _ (Nat.mul_pos (C.scale_pos M hM) hn)

theorem total_lengths : ProductLengths C.r (C.stretched M n) (@Family.internal (C.lengths hM hn)) := by
  intro e
  change @Family.length (C.lengths hM hn) e = _
  rw [@Family.length_eq (C.lengths hM hn),stretched,Nat.sub_add_cancel
    (Nat.mul_pos (hM.trans_le (C.chunk_min M e)) hn),← mul_assoc,C.chunk_total]
  change C.scale M * n * Family.exampleA.len (hue e) = _
  ring

theorem extra_long : @Family.girthParam (C.lengths hM hn) < C.otherLength M * n := by
  rw [circumference,otherLength]
  have h := Nat.mul_pos hM hn
  nlinarith [Nat.zero_le (C.scale M * n)]

end Core
end
end HG.KNRS.Tetra
