import Projects.HG.KNRS.Types

/-! # The two possible roles and one free field element at a prescribed port -/

namespace HG.KNRS.Tetra.Family
variable {F : Type} [Field F]

def fill (i : Hue) (z y : F) : F × F := ![(z,y),(y,z),(y,-y-z)] i
def spare (i : Hue) (p : F × F) : F := if i = 0 then p.2 else p.1

theorem current_fill (i : Hue) (z y : F) : current (fill i z y) i = z := by
  fin_cases i <;> simp [current,fill]

theorem spare_fill (i : Hue) (z y : F) : spare i (fill i z y) = y := by
  fin_cases i <;> rfl

theorem fill_current (i : Hue) (p : F × F) : fill i (current p i) (spare i p) = p := by
  fin_cases i <;> simp [fill,current,spare,Fin.ext_iff]

def spinAt (w : Wire F) (b : Bool × F) : Spin F :=
  if b.1 then (tail w.1,fill (hue w.1) w.2 b.2)
  else (head w.1,fill (hue w.1) (-w.2) b.2)

theorem spin_outlet (w : Wire F) (b : Bool × F) :
    outlet (spinAt w b) (hue w.1) = w := by
  rcases b with ⟨_|_,y⟩ <;>
    simp [outlet,spinAt,label,outgoing,port_head,port_tail,port_distinct,current_fill]

theorem spin_exists (w : Wire F) (x : Spin F) (h : outlet x (hue w.1) = w) :
    ∃ b, spinAt w b = x := by
  have he : port x.1 (hue w.1) = w.1 := congrArg Prod.fst h
  have hx : label x.1 x.2 (hue w.1) = w.2 := congrArg Prod.snd h
  rcases port_ends x.1 (hue w.1) with ha|ha <;> rw [he] at ha
  · simp [label,ha,outgoing,port_tail] at hx
    refine ⟨(true,spare (hue w.1) x.2),Prod.ext ha.symm ?_⟩
    exact (congrArg (fun z => fill (hue w.1) z (spare (hue w.1) x.2)) hx.symm).trans
      (fill_current _ _)
  · simp only [label,ha,outgoing,port_head,port_distinct,decide_false,Bool.false_eq_true,
      if_false] at hx
    refine ⟨(false,spare (hue w.1) x.2),Prod.ext ha.symm ?_⟩
    exact (congrArg (fun z => fill (hue w.1) z (spare (hue w.1) x.2))
      (neg_eq_iff_eq_neg.mpr hx.symm)).trans (fill_current _ _)

theorem spin_inj (w : Wire F) : Function.Injective (spinAt w) := by
  rintro ⟨_|_,a⟩ ⟨_|_,b⟩ h <;> simp [spinAt,port_distinct w.1,(port_distinct w.1).symm] at h ⊢
  all_goals simpa only [spare_fill] using congrArg (spare (hue w.1)) h

end HG.KNRS.Tetra.Family
