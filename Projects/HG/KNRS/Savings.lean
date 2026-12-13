import Projects.HG.KNRS.TriangleWeights

/-! # Only centred configurations can have a nonvanishing contribution -/

namespace HG.KNRS.Tetra.Four
noncomputable section

namespace Shape

def noise (s : Shape) := s.w + s.i + s.j + s.k + s.x + s.y + s.z

private theorem square_bound (a b c i j k v w : ℝ) :
    (a+b+c+i+j+k+v+2*w)^2 ≤
      11*(a^2+b^2+c^2+i^2+j^2+k^2+v^2+w^2) := by
  let r := a+b+c+i+j+k+v+2*w
  have h : 0 ≤ (11*a-r)^2+(11*b-r)^2+(11*c-r)^2+(11*i-r)^2+
      (11*j-r)^2+(11*k-r)^2+(11*v-r)^2+(11*w-2*r)^2 := by positivity
  unfold r at h
  linarith only [h]

theorem total_gain (s : Shape) :
    (s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2 ≤ s.gain+s.rot.gain+s.rot.rot.gain := by
  have h := square_bound s.a s.b s.c s.i s.j s.k s.v s.w
  simp only [d,noise,gain,rot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h, sq_nonneg (s.v:ℝ),sq_nonneg (s.w:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.w),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.i),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.j),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.k)]

end Shape

namespace Weights
variable (l : Weights) {s : Shape}

theorem saving (h : s.Valid) :
    l.slack * ((s.d:ℝ)^2/44 + (s.u:ℝ)*s.noise/2) - 2*s.d ≤
      l.price s.data s.size - s.data.best s.size :=
  (sub_le_sub (mul_le_mul_of_nonneg_left s.total_gain l.slack_pos.le) le_rfl).trans
    (l.three_gains h)

def threshold := 88 / l.slack + 352 / l.slack ^ 2

theorem centred (h : s.Valid) (hd : l.threshold < s.size)
    (hbad : l.price s.data s.size ≤ s.data.best s.size) : s.noise = 0 := by
  have hs := l.saving h
  have hs0 : 0 < l.slack := l.slack_pos
  have ha : l.slack * (s.d:ℝ)^2 ≤ 88 * (s.d:ℝ) := by
    linarith [mul_nonneg hs0.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.noise))]
  have hb : (s.d:ℝ) ≤ 88 / l.slack := by
    rw [le_div_iff₀ hs0]
    rcases (Nat.cast_nonneg (α := ℝ) s.d).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; norm_num
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha]
  by_contra hn
  have h1 : (1:ℝ) ≤ s.noise := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hu : l.slack * s.u ≤ 4 * (s.d:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left h1
      (mul_nonneg hs0.le (Nat.cast_nonneg (α := ℝ) s.u)), mul_nonneg hs0.le (sq_nonneg (s.d:ℝ))]
  have hc : (s.u:ℝ) ≤ 352 / l.slack ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hs0] at hb
    linarith [mul_le_mul_of_nonneg_right hu hs0.le]
  rw [threshold,Shape.size,Nat.cast_add] at hd
  linarith

end Weights
end
end HG.KNRS.Tetra.Four
