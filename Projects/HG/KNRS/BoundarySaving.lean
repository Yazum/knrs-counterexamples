import Projects.HG.KNRS.Shape
import Projects.HG.KNRS.PatternBound

/-! # A sum-of-squares identity at a boundary weight

In the matrix chart we can keep the same pattern for the equal and
boundary weights. The two charged inverse forms correspond to the two
opposite-edge pairs of weight one half.
-/

namespace HG.KNRS.Tetra.Four
noncomputable section

theorem tri_real (n : ℕ) : (tri n : ℝ) = (n:ℝ)*(n+1)/2 := by
  have h : (2:ℝ) * tri n = (n:ℝ)*(n+1) := by exact_mod_cast twice_tri n
  linarith

def Profile.pairSum (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) - p.a + ((D:ℝ) - p.bc - p.t₁)

def Profile.boundary (p : Profile) (D : ℕ) : ℝ :=
  (D:ℝ) * (p.rot.pairSum D + p.rot.rot.pairSum D) / 2

namespace Shape
variable {s : Shape}

def mainTerm (s : Shape) : ℝ :=
  ((s.a:ℝ)^2 + (s.b:ℝ)^2 + (s.c:ℝ)^2)/2 + (s.v:ℝ)^2/4 +
  3*(s.w:ℝ)^2/2 + (s.i:ℝ)^2 +
  (s.u:ℝ)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2)

def remainderTerm (s : Shape) : ℝ :=
  ((s.j:ℝ)-s.k)^2/4 +
  ((2*(s.y:ℝ)-s.v-s.j+s.k)^2+(2*(s.z:ℝ)-s.v-s.k+s.j)^2)/8 +
  ((s.a:ℝ)+s.b+s.c)*(s.w + (s.i:ℝ) + ((s.y:ℝ)+s.z)/2) +
  2*(s.w:ℝ)*s.i + (2*(s.w:ℝ)+s.i)*((s.y:ℝ)+s.z)/2

def loss (s : Shape) : ℝ :=
  ((s.a:ℝ)+s.b+s.c+s.i+s.j+s.k+s.i+3*s.w+s.v+s.y+s.z)/2

set_option maxHeartbeats 2400000 in
theorem boundary_identity (h : s.Valid) :
    s.data.boundary s.size - s.data.countExp s.size = s.mainTerm + s.remainderTerm - s.loss := by
  have h₁ : s.data.a ≤ s.size := by simp only [data,size,d]; omega
  have h₂ : s.data.b ≤ s.size := by simp only [data,size,d]; omega
  have h₃ : s.data.c ≤ s.size := by simp only [data,size,d]; omega
  have h₄ : s.data.u ≤ s.data.ca + s.data.ab := by simp only [data]; omega
  have h₅ : s.data.u ≤ s.data.ab + s.data.bc := by simp only [data]; omega
  have h₆ : s.data.u ≤ s.data.bc + s.data.ca := by simp only [data]; omega
  simp only [Profile.boundary,Profile.pairSum,Profile.rot,Profile.countExp,Profile.positionExp,
    Profile.formExp,Profile.pairExp,Profile.lastExp,spaceExp,tri_real,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub h₅,Nat.cast_sub h₆]
  simp only [data,size,d,mainTerm,remainderTerm,loss,Nat.cast_sub h.2.1,Nat.cast_sub h.2.2,
    Nat.cast_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def gain (s : Shape) : ℝ :=
  ((s.a:ℝ)^2+(s.i:ℝ)^2+(s.v:ℝ)^2+(s.w:ℝ)^2)/4 +
    (s.u:ℝ)*((s.w:ℝ)+s.i+s.y/2)

theorem gain_nonneg (s : Shape) : 0 ≤ s.gain := by unfold gain; positivity

theorem gain_le (s : Shape) : s.gain ≤ s.mainTerm := by
  unfold gain mainTerm
  linarith [sq_nonneg (s.a:ℝ),sq_nonneg (s.b:ℝ),sq_nonneg (s.c:ℝ),sq_nonneg (s.w:ℝ),
    sq_nonneg (s.i:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) s.u) (Nat.cast_nonneg s.z)]

theorem loss_le (h : s.Valid) : s.loss ≤ 2*(s.d:ℝ) := by
  have h₁ : (s.y:ℝ) ≤ s.v + (s.j:ℝ) := by exact_mod_cast h.2.1
  have h₂ : (s.z:ℝ) ≤ s.v + (s.k:ℝ) := by exact_mod_cast h.2.2
  unfold loss d
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) s.a,Nat.cast_nonneg (α := ℝ) s.b,
    Nat.cast_nonneg (α := ℝ) s.c,Nat.cast_nonneg (α := ℝ) s.i,Nat.cast_nonneg (α := ℝ) s.j,
    Nat.cast_nonneg (α := ℝ) s.k,Nat.cast_nonneg (α := ℝ) s.v,Nat.cast_nonneg (α := ℝ) s.w]

theorem boundary_saving (h : s.Valid) :
    s.gain - 2*(s.d:ℝ) ≤ s.data.boundary s.size - s.data.countExp s.size := by
  rw [boundary_identity h]
  have hr : 0 ≤ s.remainderTerm := by unfold remainderTerm; positivity
  linarith [gain_le s,loss_le h]

end Shape
end
end HG.KNRS.Tetra.Four
