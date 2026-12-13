import Projects.HG.KNRS.Savings

/-! # The sharpened coefficient of u in the revised Section 5.4 -/

namespace HG.KNRS.Tetra.Four
noncomputable section

namespace Shape

theorem main_term_bound {s : Shape} (h : s.Valid) :
    s.mainTerm - 2*s.d ≤ s.data.boundary s.size - s.data.countExp s.size := by
  rw [boundary_identity h]
  have hr : 0 ≤ s.remainderTerm := by unfold remainderTerm; positivity
  linarith [loss_le h]

theorem main_term_pos (s : Shape) : 0 ≤ s.mainTerm := by unfold mainTerm; positivity

def excess (s : Shape) := 3*s.w+s.i+s.j+s.k+s.x+s.y+s.z

theorem main_sum (s : Shape) :
    (s.d:ℝ)^2/44 + (s.u:ℝ)*s.excess ≤ s.mainTerm+s.rot.mainTerm+s.rot.rot.mainTerm := by
  have h := Shape.total_gain {s with u := 0}
  simp only [d,gain,excess,mainTerm,rot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_zero,zero_mul] at h ⊢
  linarith only [h,sq_nonneg (s.a:ℝ),sq_nonneg (s.b:ℝ),sq_nonneg (s.c:ℝ),
    sq_nonneg (s.i:ℝ),sq_nonneg (s.j:ℝ),sq_nonneg (s.k:ℝ),sq_nonneg (s.w:ℝ)]

end Shape

theorem Weights.paper_gain (l : Weights) {s : Shape} (h : s.Valid) :
    l.slack * ((s.d:ℝ)^2/44 + (s.u:ℝ)*s.excess) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size := by
  have h₂ := Shape.main_term_bound h.rot
  have h₃ := Shape.main_term_bound h.rot.rot
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at h₂ h₃
  exact (sub_le_sub (mul_le_mul_of_nonneg_left s.main_sum l.slack_pos.le) le_rfl).trans
    (l.weighted_gain (Shape.main_term_bound h) h₂ h₃
      s.main_term_pos s.rot.main_term_pos s.rot.rot.main_term_pos)

end
end HG.KNRS.Tetra.Four
