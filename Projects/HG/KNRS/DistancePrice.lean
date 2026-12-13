import Projects.HG.KNRS.RankDistances

/-! # Price and uniqueness of the surviving rank patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Weights.exponent (l : Weights) (D : ℕ) (k : Distances) : ℝ :=
  (D:ℝ) * (l.a * ((k 0:ℝ)+k 1) + l.b * ((k 2:ℝ)+k 3) + l.c * ((k 4:ℝ)+k 5))

theorem profile_exponent [Fintype V] (l : Weights) (A : Potentials (Sym K V)) :
    l.exponent (finrank K V) (dist A) = l.price (info A) (finrank K V) := by
  rw [dist_info]
  have h (B C : Sym K V) : excess B C + finrank K ↥(rad B ⊓ rad C) ≤ finrank K V := by
    rw [excess_sum]
    exact (LinearMap.ker _).finrank_le
  have h' (B : Sym K V) : nullity B ≤ finrank K V := (LinearMap.ker _).finrank_le
  have he (B C E : Sym K V) :
      ((finrank K V - (excess C E + finrank K ↥(rad C ⊓ rad E)) : ℕ) : ℝ) +
        ((finrank K V - nullity B : ℕ) : ℝ) = (pattern B C E).pairSum (finrank K V) := by
    rw [Nat.cast_sub (h C E),Nat.cast_sub (h' B),Nat.cast_add,Profile.pairSum]
    simp only [pattern]
    ring
  rw [Weights.exponent,Weights.price]
  apply congrArg (fun x => (finrank K V:ℝ)*x)
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · exact congrArg (fun x => l.a * x) (he A.1 A.2.1 A.2.2)
    · exact congrArg (fun x => l.b * x) (he A.2.1 A.2.2 A.1)
  · exact congrArg (fun x => l.c * x) (he A.2.2 A.1 A.2.1)

theorem radial_exponent (l : Weights) (D : ℕ) (r : Radii) :
    l.exponent D (radial r) = ((D*mass r:ℕ) : ℝ) := by
  have h₁ : radial r 2 + radial r 3 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 3) + (bit (r 0) + bit (r 2)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  have h₂ : radial r 4 + radial r 5 = mass r := by
    rw [mass,Fin.sum_univ_four]
    change bit (r 1) + bit (r 2) + (bit (r 0) + bit (r 3)) =
      bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
    omega
  rw [Weights.exponent,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,radial_mass,h₁,h₂,
    ← add_mul,← add_mul,l.total,one_mul,Nat.cast_mul]

def candidate (D : ℕ) (r : Radii) : Profile :=
  (central (D-mass r) (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))).data

theorem bit_eq {n : ℕ} (h : n ≤ 1) : bit (decide (n = 1)) = n := by
  interval_cases n <;> rfl

theorem central_distances (u : ℕ) (r : Radii) :
    let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
    s.data.distances s.size = radial r := by
  dsimp only
  funext e
  let s := central u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3))
  fin_cases e
  · change s.size - (s.data.t₁ + s.data.bc) = bit (r 2) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.a = bit (r 0) + bit (r 1)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₂ + s.data.ca) = bit (r 1) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.b = bit (r 0) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - (s.data.t₃ + s.data.ab) = bit (r 1) + bit (r 2)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega
  · change s.size - s.data.c = bit (r 0) + bit (r 3)
    simp only [s,Shape.data,Shape.size,Shape.d,central]; omega

theorem small_candidate {s : Shape} (h : s.Small) :
    ∃ r : Radii, s.data.distances s.size = radial r ∧ s.data = candidate s.size r := by
  let r : Radii := ![decide (s.v=1),decide (s.a=1),decide (s.b=1),decide (s.c=1)]
  have h0 : bit (r 0) = s.v := bit_eq h.2.1
  have h1 : bit (r 1) = s.a := bit_eq h.2.2.1
  have h2 : bit (r 2) = s.b := bit_eq h.2.2.2.1
  have h3 : bit (r 3) = s.c := bit_eq h.2.2.2.2
  have hc : central s.u (bit (r 0)) (bit (r 1)) (bit (r 2)) (bit (r 3)) = s := by
    rw [h0,h1,h2,h3,← central_of_noise h.1]
  have hd : s.size - mass r = s.u := by
    rw [mass,Fin.sum_univ_four,h0,h1,h2,h3,Shape.size,Shape.d]
    have hn := h.1
    unfold Shape.noise at hn
    omega
  have he := central_distances s.u r
  dsimp only at he
  rw [hc] at he
  exact ⟨r,he,by rw [candidate,hd,hc]⟩

end Four
end
end HG.KNRS.Tetra
