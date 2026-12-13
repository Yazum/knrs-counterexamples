import Projects.HG.KNRS.CentredProfiles
import Projects.HG.KNRS.PinnedIncrements

/-! # The six distances in dual-edge order -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Distances := Link → ℕ

def dist (A : Potentials (Sym K V)) : Distances := fun e => rk (oriented A e)
def radial (r : Radii) : Distances := fun e => bit (r (sideA e)) + bit (r (sideB e))
def Profile.distances (p : Profile) (D : ℕ) : Distances :=
  ![D-(p.t₁+p.bc),D-p.a,D-(p.t₂+p.ca),D-p.b,D-(p.t₃+p.ab),D-p.c]

def info (A : Potentials (Sym K V)) : Profile := pattern A.1 A.2.1 A.2.2

theorem oriented_rank (A : Potentials (Sym K V)) (e : Link) :
    dist A e = rk (potential A (sideA e) - potential A (sideB e)) := by
  unfold dist
  rcases oriented_eq A e with h|h
  · rw [h]
  · rw [h,rk_neg]

theorem distinct_sides : ∀ e, sideA e ≠ sideB e := by decide +kernel

theorem dist_pin [FiniteDimensional K V] (w : Draw K V) (r : Radii) :
    dist (pin (chip w r)) = radial r := by
  funext e
  rw [oriented_rank,potential_pin,potential_pin,sub_sub_sub_cancel_right]
  exact rank_diff w r (distinct_sides e)

theorem rank_null [FiniteDimensional K V] (A : Sym K V) :
    rk A = finrank K V - nullity A := Nat.eq_sub_of_add_eq (rk_nullity A)

theorem dist_info [Fintype V] (A : Potentials (Sym K V)) :
    dist A = (info A).distances (finrank K V) := by
  have h (B C : Sym K V) :
      rk (B-C) = finrank K V - (excess B C + finrank K ↥(rad B ⊓ rad C)) := by
    rw [rank_null,excess_sum]
  funext e
  fin_cases e
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)
  · exact h _ _
  · exact rank_null _
  · exact h _ _
  · exact (rk_neg _).trans (rank_null _)

theorem radial_inj : Function.Injective radial := by
  have h : ∀ r s : Radii, radial r = radial s → r = s := by decide +kernel
  exact fun r s => h r s

theorem radial_mass (r : Radii) : radial r 0 + radial r 1 = mass r := by
  rw [mass,Fin.sum_univ_four]
  change bit (r 2) + bit (r 3) + (bit (r 0) + bit (r 1)) =
    bit (r 0) + bit (r 1) + bit (r 2) + bit (r 3)
  omega

end Four
end
end HG.KNRS.Tetra
