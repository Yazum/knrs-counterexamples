import Projects.HG.KNRS.LeadingPatterns
import Projects.HG.KNRS.Expansion

/-! # The four-point limit for arbitrary real edge markers, including zero -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]

def monomial (w : Link → ℝ) (k : Distances) : ℝ := ∏ e, w e ^ k e

def rankSum (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (w : Link → ℝ) : ℝ :=
  ∑ A : Potentials (Sym K V), monomial w (dist A) /
    (Fintype.card K : ℝ)^(l.exponent (finrank K V) (dist A))

theorem rankSum_eq (l : Weights) (w : Link → ℝ) :
    rankSum K V l w = ∑ k ∈ distances (finrank K V), monomial w k * weighted K V l k := by
  let c (k : Distances) := monomial w k / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)
  have hf (k : Distances) : monomial w k * weighted K V l k =
      ∑ A : Potentials (Sym K V), if dist A = k then c k else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,weighted,Matches,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    unfold c
    ring
  simp_rw [hf]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by simp only [sum_ite_eq,if_pos (dist_mem A),c]

theorem radial_expansion (w : Link → ℝ) :
    ∑ r : Radii, monomial w (radial r) = ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  let g (v : Corner) (b : Bool) := ∏ e : Link, if e ∈ boundary v then w e ^ bit b else 1
  have hg (v : Corner) : 1 + ∏ e ∈ boundary v, w e = ∑ b : Bool, g v b := by
    simp [g,bit,add_comm]
  simp_rw [hg]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  unfold g
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [boundary_prod e (fun v => w e ^ bit (r v)),← pow_add]
  rfl

theorem expected_sum {D : ℕ} (hd : 2 ≤ D) (w : Link → ℝ) :
    ∑ k ∈ distances D, monomial w k * expected k =
      ∏ v : Corner, (1 + ∏ e ∈ boundary v, w e) := by
  simp only [expected,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,← radial_expansion]
  symm
  apply sum_bij (fun r _ => radial r)
  · exact fun r _ => mem_filter.mpr ⟨radial_mem hd r,r,rfl⟩
  · exact fun _ _ _ _ h => radial_inj h
  · intro k hk
    obtain ⟨r,hr⟩ := (mem_filter.mp hk).2
    exact ⟨r,mem_univ _,hr.symm⟩
  · exact fun _ _ => rfl

open Filter Topology

theorem four_point {ι : Type} {f : Filter ι} (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    {l : Weights} {D : ℕ} (hdim : ∀ i, finrank (F i) (W i) = D) (hD : 4 ≤ D)
    (hd : l.threshold < D) (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop)
    (w : Link → ℝ) :
    Tendsto (fun i => rankSum (F i) (W i) l w) f
      (𝓝 (∏ v : Corner, (1 + ∏ e ∈ boundary v, w e))) := by
  simp_rw [rankSum_eq,hdim]
  rw [← expected_sum (D := D) (by omega) w]
  exact tendsto_finsetSum _ fun k _ => (weighted_limit F W hdim hD hd hq k).const_mul _

end Four
end
end HG.KNRS.Tetra
