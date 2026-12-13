import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Diagonal mass retained by a finite PSD compression

The coordinate-type argument only needs the following elementary matrix
estimate. We obtain it from positivity on differences of two coordinate
vectors, avoiding any choice of square roots.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem twice_entry_le_diagonal_sum {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (i j : ι) : 2 * A i j ≤ A i i + A j j := by
  have h := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -1]
  have hs : A j i = A i j := by simpa using hA.isHermitian.apply i j
  simp [dotProduct, Matrix.mulVec, Matrix.submatrix, Fin.sum_univ_two, hs] at h
  linarith

/-- Some diagonal entry retains at least the square-of-cardinality fraction
of the total matrix mass. This does not require entrywise nonnegativity. -/
theorem exists_diagonal_mass [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ i, (∑ j, ∑ k, A j k) ≤ (Fintype.card ι : ℝ) ^ 2 * A i i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => A j j)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    (∑ j, ∑ k, A j k) ≤ ∑ _j : ι, ∑ _k : ι, A i i := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have hj := hi j (Finset.mem_univ j)
      have hk := hi k (Finset.mem_univ k)
      have hjk := twice_entry_le_diagonal_sum hA j k
      linarith
    _ = (Fintype.card ι : ℝ) ^ 2 * A i i := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The selected type has strictly positive internal mass whenever the
total mass is positive, including in the presence of empty/null classes. -/
theorem exists_positive_diagonal_mass {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hpos : 0 < ∑ j, ∑ k, A j k) :
    ∃ i, 0 < A i i ∧
      (∑ j, ∑ k, A j k) / (Fintype.card ι : ℝ) ^ 2 ≤ A i i := by
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at hpos
  obtain ⟨i, hi⟩ := exists_diagonal_mass hA
  have hc : 0 < (Fintype.card ι : ℝ) ^ 2 := by positivity
  refine ⟨i, ?_, (div_le_iff₀ hc).2 ?_⟩
  · exact (mul_pos_iff_of_pos_left hc).1 (lt_of_lt_of_le hpos hi)
  · simpa only [mul_comm] using hi

end KNRSKernels
