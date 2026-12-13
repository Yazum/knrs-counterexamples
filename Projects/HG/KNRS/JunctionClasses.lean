import Projects.HG.KNRS.Incidence

/-! # Distances to junctions on the matching subdivision -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

def height (i : Hue) := L.len i / 2

theorem height_pos (i : Hue) : 0 < height i := by
  unfold height
  have := L.long i
  omega

abbrev Class := Option (Σ i : Hue, Fin (height i))

def outerClass (i : Hue) : Class := some ⟨i,⟨0,height_pos i⟩⟩

def depth (e : Link) (j : Fin (internal e)) : Fin (height (hue e)) :=
  ⟨min j.val (internal e - 1 - j.val),by
    have := j.isLt
    unfold internal at *
    unfold height
    omega⟩

def layer (e : Link) (j : Fin (internal e)) : Class := some ⟨hue e,depth e j⟩

def cls : Node → Class
  | .inl _ => none
  | .inr ⟨e,j⟩ => layer e j

theorem layer_initial (e : Link) : layer e (initial e) = outerClass (hue e) := by
  simp [layer,initial,depth,outerClass]

theorem layer_final (e : Link) : layer e (finalPos e) = outerClass (hue e) := by
  simp [layer,finalPos,depth,outerClass]

theorem layer_ne (e : Link) (j : Fin (internal e)) : layer e j ≠ none := by
  simp [layer]

theorem cls_src (e : Link) : cls (src (firstStep e)) = none := by rw [src0]; rfl
theorem cls_dst (e : Link) : cls (dst (lastStep e)) = none := by rw [dst_last]; rfl

theorem cls_first (e : Link) : cls (dst (firstStep e)) = outerClass (hue e) := by
  rw [dst_first]; exact layer_initial e
theorem cls_last (e : Link) : cls (src (lastStep e)) = outerClass (hue e) := by
  rw [src_last]; exact layer_final e

theorem step_shape (e : Link) (i : Fin (length e)) :
    (src ⟨e,i⟩ = .inl (tail e) ∧
      ∃ j, dst ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (dst ⟨e,i⟩ = .inl (head e) ∧
      ∃ j, src ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (∃ j k, src ⟨e,i⟩ = inner e j ∧ dst ⟨e,i⟩ = inner e k ∧ k.val = j.val+1) := by
  rcases step_cases ⟨e,i⟩ with h|h|⟨j,k,h,h',hk⟩
  · exact Or.inl ⟨(congrArg src h).trans (src0 e),initial e,
      (congrArg dst h).trans (dst_first e),layer_initial e⟩
  · exact Or.inr (Or.inl ⟨(congrArg dst h).trans (dst_last e),finalPos e,
      (congrArg src h).trans (src_last e),layer_final e⟩)
  · exact Or.inr (Or.inr ⟨j,k, (src_inner _ e _).mpr (congrArg (Sigma.mk e) h),
      (dst_inner _ e _).mpr (congrArg (Sigma.mk e) h'),hk⟩)

def readAt (f : Node → ℕ) (x : Node) :=
  ∑ s : Step, ((if src s = x then f (dst s) else 0) +
                (if dst s = x then f (src s) else 0))

theorem readAt_split (f : Node → ℕ) (x : Node) : readAt f x =
    (∑ s ∈ exits x, f (dst s)) + ∑ s ∈ enters x, f (src s) := by
  rw [readAt,sum_add_distrib,exits,enters,sum_filter,sum_filter]

theorem readAt_inner (f : Node → ℕ) (e : Link) (j : Fin (internal e)) :
    readAt f (inner e j) = f (dst ⟨e,j.succ⟩) + f (src ⟨e,j.castSucc⟩) := by
  rw [readAt_split,(inner_incidence e j).1,(inner_incidence e j).2,sum_singleton,sum_singleton]

theorem readAt_corner (f : Class → ℕ) (v : Corner) :
    readAt (fun x => f (cls x)) (.inl v) =
      f (outerClass 0) + f (outerClass 1) + f (outerClass 2) := by
  have h (i j : Link) : firstStep i = firstStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg firstStep h⟩
  have k (i j : Link) : lastStep i = lastStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg lastStep h⟩
  rw [readAt_split,corner_exits,corner_enters]
  fin_cases v <;> norm_num [h,k,cls_first,cls_last,Fin.ext_iff] <;>
    simp only [show hue 0 = 0 by rfl, show hue 1 = 0 by rfl, show hue 2 = 1 by rfl,
      show hue 3 = 1 by rfl, show hue 4 = 2 by rfl, show hue 5 = 2 by rfl] <;> omega

theorem readAt_duality (f : Node → ℕ) (g : Node → ℝ) :
    (∑ s : Step, (g (src s) * f (dst s) + g (dst s) * f (src s))) =
      ∑ x, g x * readAt f x := by
  simp only [readAt,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [mul_add,mul_ite,sum_add_distrib]

end HG.KNRS.Tetra.Family
