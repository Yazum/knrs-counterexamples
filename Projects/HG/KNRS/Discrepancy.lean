import Projects.HG.KNRS.Statements
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A deterministic fourth moment bound for all cuts at once -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section
variable {U : Type} [Fintype U]

def adj (G : SimpleGraph U) (x y : U) : ℝ := if G.Adj x y then 1 else 0

theorem adj_row (G : SimpleGraph U) (x : U) :
    ∑ y, adj G x y = ((G.neighborSet x).ncard : ℝ) := by
  have he : univ.filter (fun y => G.Adj x y) = (G.neighborSet x).toFinset := by
    ext y
    simp
  simp only [adj, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

theorem adj_square (G : SimpleGraph U) (S : Set U) :
    ∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, adj G x y =
      2 * ((G.induce S).edgeSet.ncard : ℝ) := by
  rw [← sum_set_coe, Set.ncard_eq_toFinset_card']
  change _ = 2 * ((G.induce S).edgeFinset.card : ℝ)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_set_coe, ← SimpleGraph.card_neighborSet_eq_degree]
  have he : ∑ y : S, adj G x y = ∑ y : S, adj (G.induce S) x y := by
    apply sum_congr rfl
    intro y _
    simp [adj]
  rw [he, adj_row, Set.ncard_eq_toFinset_card', Set.toFinset_card]

def fourth (R : U → U → ℝ) : ℝ := ∑ x, ∑ y, (∑ z, R x z * R y z)^2

theorem fourth_nonneg (R : U → U → ℝ) : 0 ≤ fourth R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem square_partial (s : Finset U) (f : U → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (Fintype.card U : ℝ) * ∑ x, (f x)^2 := by
  have h : (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  exact h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

private theorem square_rectangle (s : Finset U) (F : U → U → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, F x y)^2 ≤
      (Fintype.card U : ℝ)^2 * ∑ x, ∑ y, (F x y)^2 := by
  refine (square_partial s (fun x => ∑ y ∈ s, F x y)).trans ?_
  rw [sq (Fintype.card U : ℝ), mul_assoc, mul_sum (f := fun x => ∑ y, (F x y)^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => square_partial s (F x)) (by positivity)

theorem fourth_controls (R : U → U → ℝ) (A B : Finset U) :
    (∑ x ∈ A, ∑ z ∈ B, R x z)^4 ≤ (Fintype.card U : ℝ)^4 * fourth R := by
  have he : (∑ z, (∑ x ∈ A, R x z)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z, R x z * R y z := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm]
  rw [sum_comm, show 4 = 2*2 from rfl, pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (square_partial B (fun z => ∑ x ∈ A, R x z)) 2).trans ?_
  rw [mul_pow,he,sq ((Fintype.card U : ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (square_rectangle A (fun x y => ∑ z, R x z * R y z))
    (sq_nonneg _)

def CutBound (R : U → U → ℝ) (τ : ℝ) : Prop :=
  ∀ A B : Finset U, |∑ x ∈ A, ∑ y ∈ B, R x y| ≤ τ * (Fintype.card U : ℝ)^2

theorem cutBound_of_fourth {R : U → U → ℝ} {τ : ℝ} (ht : 0 ≤ τ)
    (h : fourth R ≤ τ^4 * (Fintype.card U : ℝ)^4) : CutBound R τ := by
  intro A B
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [Even.pow_abs (by decide : Even 4)]
  refine (fourth_controls R A B).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card U : ℝ)^4)).trans ?_
  exact le_of_eq (by ring)

end
end HG.KNRS
