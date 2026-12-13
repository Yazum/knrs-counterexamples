import Projects.HG.KNRS.Savings

/-! # Exact cost of the centred types and identification of surviving dimensions -/

namespace HG.KNRS.Tetra.Four
noncomputable section

def central (u v a b c : ℕ) : Shape := ⟨u,v,0,a,b,c,0,0,0,0,0,0⟩

theorem central_of_noise {s : Shape} (h : s.noise = 0) :
    s = central s.u s.v s.a s.b s.c := by
  cases s
  simp only [Shape.noise] at h
  unfold central
  simp only
  congr 1 <;> omega

theorem central_rot (u v a b c : ℕ) :
    (central u v a b c).rot = central u v b c a := rfl

theorem central_pair (u v a b c : ℕ) :
    (central u v a b c).data.pairSum (central u v a b c).size =
      ((central u v a b c).d : ℝ) := by
  simp only [Profile.pairSum,Shape.data,Shape.size,Shape.d,central,Nat.sub_zero,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def pairs (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => simp [pairs]
  | succ n => simp [pairs]; positivity

theorem pairs_pos {n : ℕ} (h : 1 < n) : 0 < pairs n := by
  have h' : (1:ℝ) < n := by exact_mod_cast h
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h')) (by norm_num)

theorem central_boundary {s : Shape} (h : s.noise = 0) :
    s.data.boundary s.size = (s.size:ℝ) * s.d := by
  have hp (z : Shape) (hz : z.noise = 0) : z.data.pairSum z.size = (z.d : ℝ) := by
    rw [central_of_noise hz]
    exact central_pair _ _ _ _ _
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := hp _ h₁
  have hb := hp _ h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  rw [Profile.boundary,ha,hb]
  ring

theorem central_gap {s : Shape} (h : s.noise = 0) :
    (s.size:ℝ) * s.d - s.data.countExp s.size =
      pairs s.a + pairs s.b + pairs s.c + pairs s.v := by
  have hv : s.Valid := by unfold Shape.noise at h; unfold Shape.Valid; omega
  rw [← central_boundary h,Shape.boundary_identity hv,central_of_noise h]
  simp only [Shape.mainTerm,Shape.remainderTerm,Shape.loss,central,pairs,Nat.cast_zero]
  ring

theorem central_price (l : Weights) {s : Shape} (h : s.noise = 0) :
    l.price s.data s.size = (s.size:ℝ)*s.d := by
  have h₁ : s.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have h₂ : s.rot.rot.noise = 0 := by unfold Shape.noise at *; simp only [Shape.rot]; omega
  have ha := central_boundary h₁
  have hb := central_boundary h₂
  simp only [Shape.rot_data,Shape.rot_d,Shape.rot_size] at ha hb
  have he := l.convex s.data s.size 0
  rw [central_boundary h,ha,hb] at he
  linarith [congrArg (· * ((s.size:ℝ)*s.d)) l.total]

def Shape.Small (s : Shape) := s.noise = 0 ∧ s.v ≤ 1 ∧ s.a ≤ 1 ∧ s.b ≤ 1 ∧ s.c ≤ 1

theorem Weights.survivor (l : Weights) {s : Shape} (h : s.Valid)
    (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.Small := by
  have hn := l.centred h hd hbad
  have hh : l.price s.data s.size ≤ s.data.countExp s.size := hbad.trans (min_le_left _ _)
  rw [central_price l hn] at hh
  have hp := central_gap hn
  refine ⟨hn,?_,?_,?_,?_⟩ <;> by_contra! hg <;>
    linarith [pairs_pos hg,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,pairs_nonneg s.v]

end
end HG.KNRS.Tetra.Four
