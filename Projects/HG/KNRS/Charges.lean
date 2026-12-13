import Projects.HG.KNRS.Pinning
import Projects.HG.KNRS.Activation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Splitting the score deficit between the two ends

The endpoint in class 1 or 5 pays no penalty. Its equal-type middle
step therefore has precisely the same exponential factor as predicted by
the vertex and edge scores.
-/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def central (c : Class) := c = 1 ∨ c = 5

variable {F : Type} [Field F] (P : Score)

theorem not_both_central (t : Tag F) :
    ¬ (central (kind (left t)) ∧ central (kind (right t))) := by
  rcases t with ⟨x,i⟩|w
  · exact fun h => (by decide : ¬ ((0:Class) = 1 ∨ (0:Class) = 5)) h.1
  · have he : ∀ i, i ≠ (0 : Hue) → ¬ (outerClass i = 1 ∨ outerClass i = 5) := by decide
    exact fun h => he _ w.1.property h.1

def gap (t : Tag F) := P.pair (kind (left t)) (kind (left t)) +
    P.pair (kind (right t)) (kind (right t)) - 2 * P.pair (kind (left t)) (kind (right t))

def charge (a : Atom F) (t : Tag F) :=
  if central (kind a) then 0
  else if central (kind (left t)) ∨ central (kind (right t)) then gap P t else gap P t / 2

theorem charge_nonneg (a : Atom F) (t : Tag F) : 0 ≤ charge P a t := by
  have h : 0 ≤ gap P t := sub_nonneg.mpr (P.diag _ _)
  unfold charge
  split_ifs <;> linarith

theorem charge_sum (t : Tag F) : charge P (left t) t + charge P (right t) t = gap P t := by
  have h := not_both_central t
  unfold charge
  by_cases ha : central (kind (left t)) <;> by_cases hb : central (kind (right t)) <;>
    simp_all

def topScore := ∑ c : Class, |P.pair c c|

theorem diagonal_le (c : Class) : P.pair c c ≤ topScore P :=
  (le_abs_self _).trans (single_le_sum (fun i _ => abs_nonneg (P.pair i i)) (mem_univ c))

def power (a : Atom F) (t : Tag F) := (P.pair (kind a) (kind a) - topScore P - charge P a t)/2

def rate (ρ : ℝ) (a : Atom F) (t : Tag F) :=
  if incident a t then Real.exp (ρ * power P a t) else 0

def attenuation (ρ : ℝ) (a b : Atom F) (t : Tag F) :=
  if a = b then Real.exp (-(ρ * charge P a t)) else 1

theorem rate_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    rate P ρ a t ∈ Set.Icc (0:ℝ) 1 := by
  have h : power P a t ≤ 0 := by
    unfold power
    linarith [diagonal_le P (kind a),charge_nonneg P a t]
  unfold rate
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hρ h)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem attenuation_range {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Atom F) (t : Tag F) :
    attenuation P ρ a b t ∈ Set.Icc (0:ℝ) 1 := by
  unfold attenuation
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hρ (charge_nonneg P a t)))⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem attenuation_pinned (ρ : ℝ) {f : Node → Atom F} (hf : Pinned f)
    (s : Step) (t : Tag F) : attenuation P ρ (f (src s)) (f (dst s)) t = 1 := by
  unfold attenuation
  split
  next he =>
    have hx := (hf _).symm.trans ((congrArg kind he).trans (hf _))
    have ha : central (kind (f (src s))) := by
      rw [hf]
      exact same_kind s.1 s.2 hx
    simp [charge,ha]
  · rfl

theorem power_sum {a b : Atom F} {t : Tag F} (ht : joins a b t) :
    power P a t + power P b t = P.pair (kind a) (kind b) - topScore P := by
  have he := charge_sum P t
  unfold gap at he
  unfold power
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linarith
  · rw [P.symm (kind (right t)) (kind (left t))]
    linarith

theorem rate_product (ρ : ℝ) {a b : Atom F} {t : Tag F} (ht : common a b t) :
    rate P ρ a t * rate P ρ b t =
      Real.exp (ρ * (P.pair (kind a) (kind b) - topScore P)) * attenuation P ρ a b t := by
  rw [rate,rate,if_pos ht.1,if_pos ht.2,← Real.exp_add,← mul_add]
  unfold attenuation
  by_cases he : a = b
  · subst b
    rw [if_pos rfl,← Real.exp_add]
    unfold power
    congr 1
    ring
  · rw [if_neg he, mul_one,power_sum P (common_joins ht he)]

end
end HG.KNRS.Tetra
