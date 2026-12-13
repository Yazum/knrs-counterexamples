import Projects.HG.KNRS.RecoverClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # An exact square loss for each distinguishing question

A constant bonus on matching old flags pays for any negative diagonal gap.
-/

namespace HG.KNRS.Tetra.Family
variable [L : Layout]
open Finset
open scoped Classical
noncomputable section

structure Score where
  vertex : Class → ℝ
  pair : Class → Class → ℝ
  symm : ∀ a b, pair a b = pair b a
  diag : ∀ a b, 2 * pair a b ≤ pair a a + pair b b

def Score.total (L : Score) (f : Node → Class) :=
  ∑ x, L.vertex (f x) + ∑ s : Step, L.pair (f (src s)) (f (dst s))

def cross (i : Round) (a b : Class) :=
  2*(tally i a * flag i b + tally i b * flag i a)

def reward (i : Round) := ∑ a, ∑ b, cross i a b

theorem cross_le (i : Round) (a b : Class) : cross i a b ≤ reward i :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)).trans
    (single_le_sum (f := fun x => ∑ b, cross i x b) (fun _ _ => Nat.zero_le _) (mem_univ a))

def pairNat (i : Round) (a b : Class) :=
  (if flag i a = flag i b then reward i else 0) + cross i a b

theorem pair_sym (i : Round) (a b : Class) : pairNat i a b = pairNat i b a := by
  unfold pairNat cross
  simp only [eq_comm (a := flag i a) (b := flag i b),add_comm (tally i a * flag i b)]

theorem pair_diag (i : Round) (a b : Class) :
    2 * pairNat i a b ≤ pairNat i a a + pairNat i b b := by
  simp only [pairNat,if_true]
  by_cases h : flag i a = flag i b
  · rw [if_pos h]
    unfold cross
    rw [h]
    omega
  · rw [if_neg h]
    have := cross_le i a b
    omega

def question (i : Round) : Score where
  vertex a := -(tally i a : ℝ)^2
  pair a b := pairNat i a b
  symm a b := congrArg Nat.cast (pair_sym i a b)
  diag a b := by exact_mod_cast pair_diag i a b

def agrees (n : ℕ) (f : Node → Class) : Prop :=
  ∀ x, ∀ i : Round, i.val < n → tally i (f x) = tally i (cls x)

theorem same_flag (i : Round) {f : Node → Class} (hf : agrees i.val f) (x : Node) :
    flag i (f x) = flag i (cls x) :=
  flag_determined i _ _ fun j hj => hf x j hj

def bonus (i : Round) := ∑ s : Step,
  if flag i (cls (src s)) = flag i (cls (dst s)) then (reward i:ℝ) else 0

theorem question_total (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total f =
      (∑ x, -(tally i (f x) : ℝ)^2) + (bonus i +
        2 * ∑ x, (tally i (f x) : ℝ) * tally i (cls x)) := by
  have hd := readAt_duality (fun x => flag i (cls x)) (fun x => (tally i (f x) : ℝ))
  simp only [tally_correct] at hd
  unfold Score.total
  rw [← hd]
  simp only [question,pairNat,cross,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_ofNat,same_flag i hf,bonus,sum_add_distrib,mul_sum,mul_add]

theorem question_loss (i : Round) {f : Node → Class} (hf : agrees i.val f) :
    (question i).total cls - (question i).total f =
      ∑ x, ((tally i (f x) : ℝ) - tally i (cls x))^2 := by
  rw [question_total i (f := cls) (fun _ _ _ => rfl), question_total i hf]
  simp only [sub_sq, sum_add_distrib,sum_sub_distrib, ← mul_sum, sum_neg_distrib,
    mul_assoc, ← sq]
  ring

theorem question_refines (i : Round) {f : Node → Class} (hf : agrees i.val f)
    (hn : ¬agrees (i.val + 1) f) : (question i).total f < (question i).total cls := by
  rw [← sub_pos,question_loss i hf]
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_contra! hh
  apply hn
  intro x j hj
  by_cases hj' : j.val < i.val
  · exact hf x j hj'
  have he : j = i := Fin.ext (by omega)
  subst j
  have hz := hh x (mem_univ x)
  have h0 := le_antisymm hz (sq_nonneg _)
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))

end
end HG.KNRS.Tetra.Family
