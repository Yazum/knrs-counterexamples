import Projects.HG.KNRS.Feasible

/-! # Nonnegative parameters for the rank distances -/

namespace HG.KNRS.Tetra.Four

structure Shape where
  u : ℕ
  v : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Profile.shape (p : Profile) (D : ℕ) : Shape where
  u := p.u
  v := D - p.spanDim
  w := p.a+p.b+p.c+p.u - (p.spanDim+p.ab+p.bc+p.ca)
  a := p.bc - p.u
  b := p.ca - p.u
  c := p.ab - p.u
  i := p.spanDim + p.bc - (p.b+p.c)
  j := p.spanDim + p.ca - (p.c+p.a)
  k := p.spanDim + p.ab - (p.a+p.b)
  x := D + p.bc - (p.b+p.c+p.t₁)
  y := D + p.ca - (p.c+p.a+p.t₂)
  z := D + p.ab - (p.a+p.b+p.t₃)

namespace Shape

def d (s : Shape) := s.a+s.b+s.c+s.i+s.j+s.k+s.v+2*s.w
def size (s : Shape) := s.u+s.d
def Valid (s : Shape) := s.x ≤ s.v+s.i ∧ s.y ≤ s.v+s.j ∧ s.z ≤ s.v+s.k

def data (s : Shape) : Profile where
  u := s.u
  spanDim := s.u+s.a+s.b+s.c+s.i+s.j+s.k+2*s.w
  a := s.u+s.b+s.c+s.w+s.i
  b := s.u+s.c+s.a+s.w+s.j
  c := s.u+s.a+s.b+s.w+s.k
  bc := s.u+s.a
  ca := s.u+s.b
  ab := s.u+s.c
  t₁ := s.v+s.i-s.x
  t₂ := s.v+s.j-s.y
  t₃ := s.v+s.k-s.z

def rot (s : Shape) : Shape :=
  ⟨s.u,s.v,s.w,s.b,s.c,s.a,s.j,s.k,s.i,s.y,s.z,s.x⟩

theorem rot_data (s : Shape) : s.rot.data = s.data.rot := by
  unfold data rot Profile.rot
  simp only
  congr 1
  omega

theorem rot_d (s : Shape) : s.rot.d = s.d := by
  unfold rot d
  simp only
  omega

theorem rot_size (s : Shape) : s.rot.size = s.size := by rw [size,rot_d]; rfl

theorem Valid.rot {s : Shape} (h : s.Valid) : s.rot.Valid := ⟨h.2.1,h.2.2,h.1⟩

end Shape

namespace Feasible
variable {p : Profile} {D : ℕ}

theorem valid (h : Feasible p D) : (p.shape D).Valid := by
  obtain ⟨_,_,_,h4,_,h6,h7,h8,h9,h10,h11⟩ := h
  simp only [Shape.Valid,Profile.shape]
  exact ⟨by omega,by omega,by omega⟩

theorem size_eq (h : Feasible p D) : (p.shape D).size = D := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_,_,_⟩ := h
  simp only [Shape.size,Shape.d,Profile.shape]
  omega

theorem data_eq (h : Feasible p D) : (p.shape D).data = p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  cases p
  simp only [Shape.data, Profile.shape] at *
  congr 1 <;> omega

end Feasible
end HG.KNRS.Tetra.Four
