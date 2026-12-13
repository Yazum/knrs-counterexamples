import Projects.HG.KNRS.FinitePatterns
import Projects.HG.KNRS.DistancePrice
import Projects.HG.KNRS.RadialLower

/-! # A finite envelope for each weighted distance class -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def eligible (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : Prop :=
  Feasible p D ∧ p.distances D = k ∧ l.price p D = l.exponent D k

def entry (l : Weights) (D : ℕ) (k : Distances) (p : Profile) (q : ℕ) : ℝ :=
  if eligible l D k p then budget q (10*D) (p.best D - l.exponent D k) else 0

def cover (l : Weights) (D : ℕ) (k : Distances) (q : ℕ) : ℝ :=
  ∑ p : ↥(profiles D), entry l D k p q

variable [Fintype K] [Fintype V]
local notation "D" => finrank K V
local notation "q" => Fintype.card K

def weighted (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    (l : Weights) (k : Distances) : ℝ :=
  (Nat.card (Matches K V k) : ℝ) / (Fintype.card K : ℝ)^(l.exponent (finrank K V) k)

def record {k : Distances} (x : Matches K V k) : ↥(profiles D) :=
  ⟨info x.val, info_mem x.val⟩

theorem class_upper (k : Distances) (p : ↥(profiles D)) :
    AtMost q {x : Matches K V k // record x = p} (10*D) (p.val.best D) := by
  let X := {x : Matches K V k // record x = p}
  let L : Batch K V p.val X := {
    a x := x.val.val.1
    b x := x.val.val.2.1
    c x := x.val.val.2.2
    inj := fun x y h₁ h₂ h₃ => Subtype.ext (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))
    pat := fun x => congrArg Subtype.val x.property }
  exact L.best_upper

theorem entry_upper (l : Weights) (k : Distances) (p : ↥(profiles D)) :
    (Nat.card {x : Matches K V k // record x = p} : ℝ) / (q:ℝ)^(l.exponent D k) ≤
      entry l D k p q := by
  rw [entry]
  split
  · have hu := class_upper (K := K) k p
    have hq : 0 < (q:ℝ) := by positivity
    refine (div_le_div_of_nonneg_right hu (Real.rpow_nonneg hq.le _)).trans ?_
    rw [budget,budget,Real.rpow_sub hq,div_right_comm]
  · rename_i h
    haveI : IsEmpty {x : Matches K V k // record x = p} := by
      constructor
      intro x
      apply h
      have hr : info x.val.val = p.val := congrArg Subtype.val x.property
      rw [eligible,← hr]
      exact ⟨pattern_feasible _ _ _, (dist_info x.val.val).symm.trans x.val.property,
        (profile_exponent l x.val.val).symm.trans (congrArg (l.exponent D) x.val.property)⟩
    simp

theorem weighted_upper (l : Weights) (k : Distances) :
    weighted K V l k ≤ cover l D k q := by
  rw [weighted,cover,← Nat.card_congr (Equiv.sigmaFiberEquiv (record (K := K) (V := V)
    (k := k))),Nat.card_sigma,Nat.cast_sum,sum_div]
  exact sum_le_sum fun p _ => entry_upper l k p

theorem weighted_lower (l : Weights) (h : 4 ≤ D) (r : Radii) :
    margin q ^ 8 ≤ weighted K V l (radial r) := by
  rw [weighted,radial_exponent,Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact radial_count_lower h r

end Four
end
end HG.KNRS.Tetra
