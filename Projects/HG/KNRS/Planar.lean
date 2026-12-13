import Projects.HG.KNRS.Drawing

/-! # Subdivide each straight segment without changing the embedding -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph
noncomputable section

def atStep (e : Link) (j : ℕ) : ℝ := (j : ℝ) / length e

theorem step_pos (e : Link) : (0:ℝ) < length e := by
  exact_mod_cast (show 0 < length e from Nat.succ_pos _)

theorem step_strict (e : Link) : StrictMono (atStep e) :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (step_pos e)

theorem at_start (e : Link) : atStep e 0 = 0 := by simp [atStep]
theorem at_end (e : Link) : atStep e (length e) = 1 := div_self (step_pos e).ne'

theorem interior (e : Link) (i : Fin (internal e)) :
    atStep e (i.val+1) ∈ Set.Ioo (0:ℝ) 1 := by
  rw [Set.mem_Ioo,← at_start e,← at_end e]
  exact ⟨step_strict e (Nat.succ_pos _), step_strict e (Nat.succ_lt_succ i.isLt)⟩

def drawing : Node → Point
  | .inl v => dot v
  | .inr ⟨e,i⟩ => line e (atStep e (i.val+1))

theorem distinct_nodes : Function.Injective drawing := by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) he
  · exact congrArg Sum.inl (distinct_dots he)
  · exact (no_dot f v (interior f j) he.symm).elim
  · exact (no_dot e w (interior e i) he).elim
  · obtain ⟨rfl,h⟩ := separate e f (interior e i) (interior f j) he
    have hi : i = j := Fin.ext (Nat.succ.inj ((step_strict e).injective h))
    rw [hi]

theorem draw_src (s : Step) : drawing (src s) = line s.1 (atStep s.1 s.2.val) := by
  obtain ⟨e,j⟩ := s
  change Fin (internal e + 1) at j
  cases j using Fin.cases with
  | zero =>
    change dot (tail e) = line e (atStep e 0)
    rw [at_start]
    simp [line,between]
  | succ i => rw [src_succ]; rfl

theorem draw_dst (s : Step) : drawing (dst s) = line s.1 (atStep s.1 (s.2.val+1)) := by
  obtain ⟨e,j⟩ := s
  change Fin (internal e + 1) at j
  cases j using Fin.lastCases with
  | last =>
    change drawing (dst (lastStep e)) = line e (atStep e (length e))
    rw [dst_last,at_end,drawing]
    simp [line,between]
  | cast i => rw [dst_cast]; rfl

theorem on_step (s : Step) {x : Point}
    (hx : OpenSegment (drawing (src s)) (drawing (dst s)) x) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, x = line s.1 t ∧
      atStep s.1 s.2.val < t ∧ t < atStep s.1 (s.2.val+1) := by
  rw [draw_src,draw_dst] at hx
  obtain ⟨u,⟨hu,hv⟩,rfl⟩ := hx
  rw [interpolate]
  have hl := step_strict s.1 (Nat.lt_succ_self s.2.val)
  have h0 := (step_strict s.1).monotone (Nat.zero_le s.2.val)
  have h1 := (step_strict s.1).monotone (show s.2.val + 1 ≤ length s.1 from s.2.isLt)
  rw [at_start] at h0
  rw [at_end] at h1
  refine ⟨_,?_,rfl,?_,?_⟩
  · constructor <;> nlinarith
  · nlinarith
  · nlinarith

theorem clear_step (s : Step) (w : Node) :
    ¬ OpenSegment (drawing (src s)) (drawing (dst s)) (drawing w) := by
  intro hx
  obtain ⟨t,ht,he,hl,hu⟩ := on_step s hx
  rcases w with v|⟨f,j⟩
  · exact no_dot _ v ht he.symm
  obtain ⟨e,i⟩ := s
  obtain ⟨rfl,rfl⟩ := separate f e (interior f j) ht he
  have h₁ := (step_strict f).lt_iff_lt.mp hl
  have h₂ := (step_strict f).lt_iff_lt.mp hu
  omega

theorem same_step (s r : Step) (x : Point)
    (hx : OpenSegment (drawing (src s)) (drawing (dst s)) x)
    (hy : OpenSegment (drawing (src r)) (drawing (dst r)) x) : s = r := by
  obtain ⟨e,i⟩ := s
  obtain ⟨f,j⟩ := r
  obtain ⟨t,ht,rfl,hl,hu⟩ := on_step _ hx
  obtain ⟨u,hv,he,ha,hb⟩ := on_step _ hy
  obtain ⟨rfl,rfl⟩ := separate e f ht hv he
  have h₁ := (step_strict e).lt_iff_lt.mp (hl.trans hb)
  have h₂ := (step_strict e).lt_iff_lt.mp (ha.trans hu)
  exact congrArg (Sigma.mk e) (Fin.ext (by dsimp only at h₁ h₂; omega))

theorem drawing_edge {a b : Node} (ha : graph.Adj a b) {x : Point}
    (h : OpenSegment (drawing a) (drawing b) x) :
    ∃ s, edge s = s(a,b) ∧ OpenSegment (drawing (src s)) (drawing (dst s)) x := by
  obtain ⟨s,hs⟩ := ((fromEdgeSet_adj _).mp ha).1
  refine ⟨s,hs,?_⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem planar : StraightDrawing graph drawing := by
  refine ⟨distinct_nodes,?_,?_⟩
  · intro a b ha w h
    obtain ⟨s,_,hx⟩ := drawing_edge ha h
    exact clear_step s w hx
  · intro a b c d ha hb x hx hy
    obtain ⟨s,hs,h₁⟩ := drawing_edge ha hx
    obtain ⟨r,hr,h₂⟩ := drawing_edge hb hy
    rw [← hs,← hr,same_step s r x h₁ h₂]

end
end HG.KNRS.Tetra.Family
