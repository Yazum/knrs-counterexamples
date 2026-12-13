import Projects.HG.KNRS.Pulse

/-! # Exact neighbour responses at junctions and in all path positions -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

abbrev Round := Fin (girthParam+2)

def mark (k : ℕ) : Class → ℕ
  | none => hit k 0
  | some ⟨i,j⟩ => pulse k (j.val+1) (L.len i - (j.val+1))

def count (k : ℕ) : Class → ℕ
  | none => mark k (outerClass 0) + mark k (outerClass 1) + mark k (outerClass 2)
  | some ⟨i,j⟩ => around k (j.val+1) (L.len i - (j.val+1))

def degree : Class → ℕ
  | none => 3
  | some _ => 2

def flag (i : Round) (c : Class) := if i.val = 0 then 1 else mark (i.val-1) c
def tally (i : Round) (c : Class) := if i.val = 0 then degree c else count (i.val-1) c

theorem distances (e : Link) (j : Fin (internal e)) :
    let d := (depth e j).val+1
    let r := L.len (hue e) - d
    d = j.val+1 ∧ r = internal e-j.val ∨ r = j.val+1 ∧ d = internal e-j.val := by
  have hj := j.isLt
  simp only [depth,internal] at *
  omega

theorem mark_inner (e : Link) (j : Fin (internal e)) (k : ℕ) :
    mark k (cls (inner e j)) = pulse k (j.val+1) (internal e-j.val) := by
  change pulse k ((depth e j).val+1) (L.len (hue e)-((depth e j).val+1)) = _
  rcases distances e j with ⟨h,g⟩|⟨h,g⟩
  · rw [g,h]
  · rw [h,g,pulse_swap]

theorem count_inner (e : Link) (j : Fin (internal e)) (k : ℕ) :
    count k (cls (inner e j)) = around k (j.val+1) (internal e-j.val) := by
  change around k ((depth e j).val+1) (L.len (hue e)-((depth e j).val+1)) = _
  rcases distances e j with ⟨h,g⟩|⟨h,g⟩
  · rw [g,h]
  · rw [h,g,around_swap]

theorem mark_prev (e : Link) (j : Fin (internal e)) (k : ℕ) :
    mark k (cls (src ⟨e,j.castSucc⟩)) = toward k (j.val+1) (internal e-j.val) := by
  by_cases h : j.val = 0
  · have he : (⟨e,j.castSucc⟩ : Step) = firstStep e :=
      congrArg (Sigma.mk e) (Fin.ext h)
    rw [he,cls_src,h,toward,if_pos rfl,mark]
  · let i : Fin (internal e) := ⟨j.val-1,by omega⟩
    have he : j.castSucc = i.succ := Fin.ext (by simp [i]; omega)
    rw [he,src_succ,mark_inner,toward,if_neg (by omega)]
    congr 1 <;> simp only [i] <;> omega

theorem mark_next (e : Link) (j : Fin (internal e)) (k : ℕ) :
    mark k (cls (dst ⟨e,j.succ⟩)) = toward k (internal e-j.val) (j.val+1) := by
  by_cases h : j.val + 1 = internal e
  · have he : (⟨e,j.succ⟩ : Step) = lastStep e := congrArg (Sigma.mk e) (Fin.ext h)
    rw [he,cls_dst,toward,if_pos (by omega),mark]
  · let i : Fin (internal e) := ⟨j.val+1,by omega⟩
    have he : j.succ = i.castSucc := rfl
    rw [he,dst_cast,mark_inner,toward,if_neg (by omega),pulse_swap]
    rfl

theorem readAt_mark (k : ℕ) (x : Node) :
    readAt (fun y => mark k (cls y)) x = count k (cls x) := by
  rcases x with v|⟨e,j⟩
  · exact readAt_corner (mark k) v
  · change readAt _ (inner e j) = count k (cls (inner e j))
    rw [readAt_inner,count_inner,mark_prev,mark_next,around,add_comm]

theorem readAt_one (x : Node) : readAt (fun _ => 1) x = degree (cls x) := by
  rcases x with v|⟨e,j⟩
  · exact readAt_corner (fun _ => 1) v
  · rw [show Sum.inr ⟨e,j⟩ = inner e j by rfl,readAt_inner]
    rfl

theorem tally_correct (i : Round) (x : Node) :
    readAt (fun y => flag i (cls y)) x = tally i (cls x) := by
  by_cases h : i.val = 0
  · simp only [flag,tally,if_pos h]; exact readAt_one _
  · simp only [flag,tally,if_neg h]; exact readAt_mark _ _

end HG.KNRS.Tetra.Family
