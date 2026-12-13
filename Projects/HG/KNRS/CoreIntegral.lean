import Projects.HG.KNRS.CoreLengths
import Projects.HG.KNRS.EmbeddingIntegral

/-! # Integrate every replacement path, keeping all attachment points -/

namespace HG.KNRS.Tetra
open SimpleGraph Ends Finset
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}
namespace Core
open KNRSKernels
variable [Fintype V] (C : Core R) {M n : ℕ} (hM : 0 < M) (hn : 0 < n)

abbrev Base (M : ℕ) := (C.indexed.split (C.replacement M)).graph
abbrev Expanded (M n : ℕ) := (C.indexed.split (Ends.multiple (C.replacement M) n)).graph

include hM in
theorem base_subdivision : Subdivision R (C.Base M) (fun k => M ≤ k) :=
  ⟨C.Labels,inferInstance,C.indexed,C.replacement M,C.presents,C.long_all M hM,⟨Iso.refl⟩⟩

include hn in
theorem uniform_subdivision : UniformSubdivision (C.Base M) (C.Expanded M n) n :=
  Ends.uniform _ C.presents.toSimple hn

omit [Fintype V] in
include hM in
theorem base_bipartite : (C.Base M).IsBipartite := C.indexed.bipartite _ (C.even_all M hM)

omit [Fintype V] in
include hM hn in
theorem expanded_bipartite : (C.Expanded M n).IsBipartite :=
  C.indexed.multiplied_bipartite _ (C.even_all M hM) hn

variable (A : Factor)

def coreWeight (M n : ℕ) (x : V → A.X) :=
  A.μ.assignmentMass x * ∏ s : Part C.r,
    kernelPower A.μ A.P (C.stretched M n s.1 + 1)
      (x (C.indexed.a (.inl s))) (x (C.indexed.b (.inl s)))

def exterior (M n : ℕ) (x : V → A.X) :=
  ∏ s : C.Extra, kernelPower A.μ A.P (C.otherLength M * n)
      (x (C.indexed.a (.inr s))) (x (C.indexed.b (.inr s)))

theorem weight_nonneg (M n : ℕ) (x : V → A.X) : 0 ≤ C.coreWeight A M n x :=
  mul_nonneg (A.μ.assignmentMass_nonneg _)
    (prod_nonneg fun _ _ => power_nonnegative A.μ A.P A.normalized.nonneg_gram _ _ _)

theorem core_density :
    (∑ x, C.coreWeight A M n x) = A.density (@Family.graph (C.lengths hM hn)) := by
  let N := Family.frame.split C.r
  let d := C.stretched M n
  let F (f : Vert Corner C.r → A.X) :=
    ∏ i : Part C.r, kernelPower A.μ A.P (d i.1 + 1) (f (N.a i)) (f (N.b i))
  let iso := Family.frame.flattenIso (C.total_lengths hM hn)
  have hi : finiteDensity (N.split (repeatOn C.r d)).graph A.μ A.P =
      A.density (@Family.graph (C.lengths hM hn)) :=
    finiteDensity_graphIso iso A.μ A.P
  rw [← hi, (Family.frame_simple.split C.r).split_density]
  exact integrate_embedding A.μ C.j F

include hM hn in
theorem expanded_density :
    A.density (C.Expanded M n) = ∑ x, C.coreWeight A M n x * C.exterior A M n x := by
  rw [Factor.density,Expanded,C.presents.toSimple.split_density,contract]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum_type,coreWeight,exterior,mul_assoc]
  congr 1
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i _
    rw [multiple_length _ hn,C.on_core _ hM,stretched,Nat.sub_add_cancel
      (Nat.mul_pos (hM.trans_le (C.chunk_min _ i.1)) hn)]
  · apply prod_congr rfl
    intro i _
    rw [multiple_length _ hn,C.on_extra _ hM]

end Core
end
end HG.KNRS.Tetra
