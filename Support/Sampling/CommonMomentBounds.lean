import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Finite weighted expectations -/

open scoped BigOperators Classical

namespace KNRSCounts

variable {Ω I : Type*} [Fintype Ω]

/-- Expectation with respect to finite real weights. Probability assumptions are
stated on the lemmas, rather than included in a new probability structure. -/
def finiteExpectation (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

theorem finiteExpectation_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hfg : ∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)

@[simp] theorem finiteExpectation_const (w : Ω → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    finiteExpectation w (fun _ => c) = c := by
  simp only [finiteExpectation, ← Finset.sum_mul, hw, one_mul]

theorem finiteExpectation_add (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x + g x) =
      finiteExpectation w f + finiteExpectation w g := by
  simp only [finiteExpectation, mul_add, Finset.sum_add_distrib]

theorem finiteExpectation_const_mul (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => c * f x) = c * finiteExpectation w f := by
  simp only [finiteExpectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteExpectation_sum [Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ i, f i x) = ∑ i, finiteExpectation w (f i) := by
  simp only [finiteExpectation, Finset.mul_sum]
  exact Finset.sum_comm

end KNRSCounts
