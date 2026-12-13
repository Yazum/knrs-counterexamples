import Projects.HG.KNRS.Network
import Projects.HG.KNRS.Theta

/-! # Exposing one coordinate of a weighted assignment and evaluating a path network -/

namespace HG.KNRS.Paths
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

open KNRSKernels
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (P : SymmetricKernel X)
local notation "W" => kernelPower μ P

def Arc.eval (f : V → X) (e : Arc V) := W e.n (f e.u) (f e.v)

def weight (G : Net V) (f : V → X) := (G.map (Arc.eval μ P f)).prod

theorem weight_cons (G : Net V) (e : Arc V) (f : V → X) :
    weight μ P (e ::ₘ G) f = Arc.eval μ P f e * weight μ P G f := by simp [weight]

theorem independent {G : Net V} (w : V) (h : ∀ e ∈ G, ¬e.hit w) (f : V → X) (x : X) :
    weight μ P G (Function.update f w x) = weight μ P G f := by
  induction G using Multiset.induction_on with
  | empty => rfl
  | cons e G ih =>
    have he := h e (by simp)
    rw [weight_cons,weight_cons,ih (fun z hz => h z (by simp [hz]))]
    have hu : e.u ≠ w := fun ha => he (Or.inl ha.symm)
    have hv : e.v ≠ w := fun ha => he (Or.inr ha.symm)
    rw [Arc.eval,Arc.eval,Function.update_of_ne hu,Function.update_of_ne hv]

omit [Fintype X] in
def exchange (w : V) : ((V → X) × X) ≃ ((V → X) × X) where
  toFun z := (Function.update z.1 w z.2,z.1 w)
  invFun z := (Function.update z.1 w z.2,z.1 w)
  left_inv z := by simp
  right_inv z := by simp

variable [Fintype V]

def average (F : (V → X) → ℝ) := ∑ f, μ.assignmentMass f * F f

def count (G : Net V) := average μ (weight μ P G)

theorem exchange_mass (w : V) (f : V → X) (x : X) :
    μ.assignmentMass f * μ.weight x =
      μ.assignmentMass (Function.update f w x) * μ.weight (f w) := by
  unfold FiniteProbability.assignmentMass
  rw [← prod_erase_mul _ _ (mem_univ w),← prod_erase_mul _ (fun v => μ.weight
    (Function.update f w x v)) (mem_univ w),Function.update_self,mul_right_comm]
  have he : (∏ v ∈ univ.erase w, μ.weight (f v)) =
      ∏ v ∈ univ.erase w, μ.weight (Function.update f w x v) := by
    exact prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [he]

theorem resample (F : (V → X) → ℝ) (w : V) :
    average μ F = average μ (fun f => ∑ x, μ.weight x * F (Function.update f w x)) := by
  let A (z : (V → X) × X) := μ.assignmentMass z.1 * μ.weight z.2 * F z.1
  have he := Equiv.sum_comp (exchange (X := X) w) A
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  calc
    _ = ∑ f, ∑ x, A (f,x) := by
      simp only [A,← sum_mul,← mul_sum,μ.total,mul_one,average]
    _ = _ := by
      rw [← he,average]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change μ.assignmentMass (Function.update f w x) * μ.weight (f w) * _ = _
      rw [← exchange_mass,mul_assoc]
      rfl

theorem average_le {F G : (V → X) → ℝ} (h : ∀ f, F f ≤ G f) :
    average μ F ≤ average μ G :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h _) (μ.assignmentMass_nonneg f)

theorem avg_one : average μ (fun _ : V → X => 1) = 1 := by
  simp [average]

end
end HG.KNRS.Paths
