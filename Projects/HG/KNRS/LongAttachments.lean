import Projects.HG.KNRS.CoreIntegral
import Projects.HG.KNRS.TheoremB

/-! # Long attached paths do not alter the limiting density -/

namespace HG.KNRS.Tetra
open SimpleGraph Ends Finset
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}
namespace Core
open KNRSKernels
variable [Fintype V] (C : Core R) {M n : ℕ} (hM : 0 < M) (hn : 0 < n)

open Filter Topology

def lower (t : ℝ) := max (1-t) 0

theorem exterior_bounds (A : Factor) (M n : ℕ) (x : V → A.X) :
    C.exterior A M n x ∈
      Set.Icc (lower (A.error (C.otherLength M*n)) ^ Fintype.card C.Extra)
        ((1+A.error (C.otherLength M*n)) ^ Fintype.card C.Extra) := by
  let s := C.otherLength M * n
  have hnn : 0 ≤ A.error s := norm_nonneg _
  have he (z y : A.X) := (A.error_le s hnn).mp le_rfl z y
  have hp (z y : A.X) : 0 ≤ kernelPower A.μ A.P s z y := by
    generalize s = k
    cases k with
    | zero =>
      simp only [kernelPower]
      split
      · exact inv_nonneg.mpr (A.μ.nonneg _)
      · exact le_rfl
    | succ k => exact power_nonnegative A.μ A.P A.normalized.nonneg_gram _ _ _
  have hl (z y : A.X) : lower (A.error s) ≤ kernelPower A.μ A.P s z y :=
    max_le (by linarith [(abs_le.mp (he z y)).1]) (hp z y)
  have hu (z y : A.X) : kernelPower A.μ A.P s z y ≤ 1+A.error s := by
    linarith [(abs_le.mp (he z y)).2]
  unfold exterior
  constructor
  · rw [← card_univ,← prod_const]
    exact prod_le_prod (fun _ _ => le_max_right _ _) (fun _ _ => hl _ _)
  · rw [← card_univ,← prod_const]
    exact prod_le_prod (fun _ _ => hp _ _) (fun _ _ => hu _ _)

theorem trapped (A : Factor) :
    A.density (C.Expanded M n) ∈ Set.Icc
      (A.density (@Family.graph (C.lengths hM hn)) *
        lower (A.error (C.otherLength M*n)) ^ Fintype.card C.Extra)
      (A.density (@Family.graph (C.lengths hM hn)) *
        (1+A.error (C.otherLength M*n)) ^ Fintype.card C.Extra) := by
  rw [C.expanded_density hM hn,← C.core_density hM hn,sum_mul,sum_mul]
  exact ⟨sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (C.exterior_bounds A M n x).1
      (C.weight_nonneg A M n x),
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (C.exterior_bounds A M n x).2
      (C.weight_nonneg A M n x)⟩

include hM hn in
theorem limit :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∃ A : ℕ → Factor,
      Tendsto (fun i => (A i).density (C.Expanded M n)) atTop (𝓝 (1-η)) := by
  obtain ⟨η,A,⟨hη,ht,_⟩,hu⟩ := @Family.theoremB (C.lengths hM hn) (C.eligible hM hn)
  have he := hu _ (C.extra_long hM hn)
  have hl := ht.mul (((he.const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))).pow
    (Fintype.card C.Extra))
  have hh := ht.mul ((he.const_add 1).pow (Fintype.card C.Extra))
  simp only [sub_zero,max_eq_left zero_le_one,one_pow,mul_one,add_zero] at hl hh
  exact ⟨η,hη,A,tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh
    (fun i => (C.trapped hM hn (A i)).1) (fun i => (C.trapped hM hn (A i)).2)⟩

include hM hn in
theorem witness : StrictGram (C.Expanded M n) := by
  obtain ⟨η,hη,A,ht⟩ := C.limit hM hn
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (show 1-η < 1 by linarith [hη.1]))).exists
  exact (A i).strict hi

end Core
end
end HG.KNRS.Tetra
