import Projects.HG.KNRS.BoundarySaving

/-! # The three boundary weights span all strict triangle weights -/

namespace HG.KNRS.Tetra.Four
noncomputable section

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  total : a+b+c = 1
  short_a : 2*a < 1
  short_b : 2*b < 1
  short_c : 2*c < 1

namespace Weights

variable (l : Weights)

def price (p : Profile) (D : ℕ) :=
  (D:ℝ)*(l.a*p.pairSum D + l.b*p.rot.pairSum D + l.c*p.rot.rot.pairSum D)

def slack := min (1-2*l.a) (min (1-2*l.b) (1-2*l.c))

theorem slack_pos : 0 < l.slack :=
  lt_min (sub_pos.mpr l.short_a) (lt_min (sub_pos.mpr l.short_b) (sub_pos.mpr l.short_c))

theorem convex (p : Profile) (D : ℕ) (e : ℝ) :
    l.price p D - e = (1-2*l.a)*(p.boundary D-e) +
      (1-2*l.b)*(p.rot.boundary D-e) + (1-2*l.c)*(p.rot.rot.boundary D-e) := by
  have hc : l.c = 1-l.a-l.b := by linarith [l.total]
  have hr : p.rot.rot.rot = p := rfl
  rw [price,Profile.boundary,Profile.boundary,Profile.boundary,hr,hc]
  ring

theorem weighted_gain {p : Profile} {D : ℕ} {g₁ g₂ g₃ z : ℝ}
    (ha : g₁ - z ≤ p.boundary D - p.countExp D)
    (hb : g₂ - z ≤ p.rot.boundary D - p.rot.countExp D)
    (hc : g₃ - z ≤ p.rot.rot.boundary D - p.rot.rot.countExp D)
    (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) (h₃ : 0 ≤ g₃) :
    l.slack*(g₁+g₂+g₃) - z ≤ l.price p D - p.best D := by
  have hm₁ : l.slack ≤ 1-2*l.a := min_le_left _ _
  have hm₂ : l.slack ≤ 1-2*l.b := min_le_of_right_le (min_le_left _ _)
  have hm₃ : l.slack ≤ 1-2*l.c := min_le_of_right_le (min_le_right _ _)
  have hu₁ : p.best D ≤ p.countExp D := min_le_left _ _
  have hu₂ : p.best D ≤ p.rot.countExp D := min_le_of_right_le (min_le_left _ _)
  have hu₃ : p.best D ≤ p.rot.rot.countExp D := min_le_of_right_le (min_le_right _ _)
  rw [l.convex]
  have hsum : (1-2*l.a)+(1-2*l.b)+(1-2*l.c) = 1 := by linarith [l.total]
  linarith only [congrArg (· * z) hsum,
    mul_le_mul_of_nonneg_left (ha.trans (sub_le_sub_left hu₁ _)) (sub_pos.mpr l.short_a).le,
    mul_le_mul_of_nonneg_left (hb.trans (sub_le_sub_left hu₂ _)) (sub_pos.mpr l.short_b).le,
    mul_le_mul_of_nonneg_left (hc.trans (sub_le_sub_left hu₃ _)) (sub_pos.mpr l.short_c).le,
    mul_le_mul_of_nonneg_right hm₁ h₁, mul_le_mul_of_nonneg_right hm₂ h₂,
    mul_le_mul_of_nonneg_right hm₃ h₃]

theorem three_gains {s : Shape} (h : s.Valid) :
    l.slack*(s.gain+s.rot.gain+s.rot.rot.gain) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size := by
  have h₂ := Shape.boundary_saving h.rot
  have h₃ := Shape.boundary_saving h.rot.rot
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at h₂ h₃
  exact l.weighted_gain (Shape.boundary_saving h) h₂ h₃
    s.gain_nonneg s.rot.gain_nonneg s.rot.rot.gain_nonneg

end Weights
end
end HG.KNRS.Tetra.Four
