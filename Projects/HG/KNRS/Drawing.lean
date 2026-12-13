import Projects.HG.KNRS.FamilyEdges

/-! # A straight-line plane drawing of the tetrahedron and the open-segment test -/

namespace HG.KNRS
open SimpleGraph
noncomputable section

abbrev Point := ℝ × ℝ

def between (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1 + t*b.1, (1-t)*a.2 + t*b.2)

def OpenSegment (a b x : Point) : Prop := ∃ t ∈ Set.Ioo (0:ℝ) 1, x = between a b t

theorem OpenSegment.symm {a b x : Point} (h : OpenSegment a b x) : OpenSegment b a x := by
  obtain ⟨t,⟨ht,hu⟩,rfl⟩ := h
  refine ⟨1-t,⟨by linarith,by linarith⟩,?_⟩
  ext <;> simp [between] <;> ring

structure StraightDrawing {V : Type} (G : SimpleGraph V) (p : V → Point) : Prop where
  injective : Function.Injective p
  clear : ∀ {u v}, G.Adj u v → ∀ w, ¬ OpenSegment (p u) (p v) (p w)
  disjoint : ∀ {u v w z}, G.Adj u v → G.Adj w z → ∀ x,
    OpenSegment (p u) (p v) x → OpenSegment (p w) (p z) x → s(u,v) = s(w,z)

namespace Tetra.Family
def dot (v : Corner) : Point :=
  if v = 0 then (0,0) else if v = 1 then (3,0) else if v = 2 then (0,3) else (1,1)
def line (e : Link) (t : ℝ) := between (dot (tail e)) (dot (head e)) t

theorem distinct_dots : Function.Injective dot := by
  intro v w he
  fin_cases v <;> fin_cases w <;> first | rfl | norm_num [dot,Fin.ext_iff] at he

theorem no_dot (e : Link) (v : Corner) {t : ℝ} (h : t ∈ Set.Ioo (0:ℝ) 1) :
    line e t ≠ dot v := by
  obtain ⟨ht,hu⟩ := h
  intro he
  fin_cases e <;> fin_cases v <;> norm_num [line,between,dot,tail,head,Fin.ext_iff] at he <;> linarith

theorem separate (e f : Link) {t u : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (he : line e t = line f u) : e = f ∧ t = u := by
  obtain ⟨ha,hb⟩ := ht
  obtain ⟨hc,hd⟩ := hu
  fin_cases e <;> fin_cases f <;> norm_num [line,between,dot,tail,head,Fin.ext_iff] at he ⊢ <;> linarith

theorem interpolate (e : Link) (u v t : ℝ) :
    between (line e u) (line e v) t = line e ((1-t)*u+t*v) := by
  ext <;> simp [line,between] <;> ring

end Tetra.Family
end
end HG.KNRS
