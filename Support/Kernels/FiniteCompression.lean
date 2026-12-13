import Support.Kernels.FinitePositivity
import Support.Kernels.FiniteMass
import Support.Kernels.FiniteReweighting

/-!
# Finite partition compression

The block matrix records unnormalized edge mass. Empty cells and cells of
zero probability are allowed throughout.
-/

open scoped BigOperators Classical
open Matrix

namespace KNRSKernels
namespace FiniteProbability

variable {Ω T : Type*} [Fintype Ω]

/-- Indicator matrix of the cells of a finite partition map. -/
noncomputable def indicatorMatrix (c : Ω → T) : Matrix T Ω ℝ :=
  fun i x => if c x = i then 1 else 0

/-- Total kernel mass between two cells of a finite partition. -/
noncomputable def blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : Matrix T T ℝ :=
  fun i j => ∑ x, ∑ y,
    if c x = i ∧ c y = j then μ.weight x * K x y * μ.weight y else 0

theorem blockMass_eq_compression (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) :
    μ.blockMass K c = indicatorMatrix c * μ.weightedMatrix K * (indicatorMatrix c)ᴴ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [blockMass, Matrix.mul_apply, Matrix.conjTranspose_apply,
    indicatorMatrix, weightedMatrix, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : c x = i
  · by_cases hy : c y = j <;> simp [hx, hy]
  · simp [hx]

/-- Compression by a partition preserves operator PSD. -/
theorem blockMass_posSemidef [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) :
    (μ.blockMass K c).PosSemidef := by
  rw [μ.blockMass_eq_compression K c]
  exact (show (μ.weightedMatrix K).PosSemidef from hK).mul_mul_conjTranspose_same
    (indicatorMatrix c)

theorem blockMass_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (hK : ∀ x y, 0 ≤ K x y) (i j : T) :
    0 ≤ μ.blockMass K c i j := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hxy : c x = i ∧ c y = j
  · simp only [if_pos hxy]
    exact mul_nonneg (mul_nonneg (μ.nonneg x) (hK x y)) (μ.nonneg y)
  · simp only [if_neg hxy, le_refl]

/-- The compression retains all edge mass, including mass in cross-cell entries. -/
theorem sum_blockMass [Fintype T] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : ∑ i, ∑ j, μ.blockMass K c i j = μ.mean K := by
  unfold blockMass mean
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset T))
    (t := (Finset.univ : Finset Ω))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_and, mul_assoc, mul_left_comm, mul_comm]

theorem blockMass_eq_sum_filter (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i j : T) :
    μ.blockMass K c i j =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = j),
          μ.weight x * μ.weight y * K x y := by
  simp only [blockMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : c x = i
  · simp only [hx, true_and, if_true]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : c y = j
    · simp only [hy, if_true]
      ring
    · simp only [hy, if_false]
  · simp [hx]

theorem blockMass_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) :
    μ.blockMass K c i i =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = i),
          μ.weight x * μ.weight y * K x y :=
  μ.blockMass_eq_sum_filter K c i i

/-- Positive internal kernel mass implies positive probability mass of the cell.
No sign condition on the kernel is needed. -/
theorem mass_pos_of_blockMass_pos (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) (hpos : 0 < μ.blockMass K c i i) :
    0 < μ.mass (Finset.univ.filter (fun x => c x = i)) := by
  by_contra h
  have hzero : μ.mass (Finset.univ.filter (fun x => c x = i)) = 0 :=
    le_antisymm (le_of_not_gt h) (μ.mass_nonneg _)
  have hweights : ∀ x ∈ Finset.univ.filter (fun x => c x = i), μ.weight x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).1 hzero
  have hblock : μ.blockMass K c i i = 0 := by
    rw [μ.blockMass_diagonal K c i]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [hweights x hx, zero_mul, Finset.sum_const_zero]
  exact (ne_of_gt hpos) hblock

/-- The conditional mean equals internal mass divided by the square of cell mass. -/
theorem condition_mean_eq_blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T)
    (hs : 0 < μ.mass (Finset.univ.filter (fun x => c x = i))) :
    μ.mass (Finset.univ.filter (fun x => c x = i)) ^ 2 *
        (μ.condition (Finset.univ.filter (fun x => c x = i)) hs).mean
          (K.restrict (Finset.univ.filter (fun x => c x = i))) =
      μ.blockMass K c i i := by
  let s := Finset.univ.filter (fun x => c x = i)
  change μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) = μ.blockMass K c i i
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) =
            (μ.mass s / μ.mass s) ^ 2 *
              (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)
    _ = μ.blockMass K c i i := (μ.blockMass_diagonal K c i).symm

/-- A positive total edge mass yields a positive internal cell retaining at
least the square-of-cell-count fraction. No cell-mass positivity is assumed. -/
theorem exists_positive_block [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) (hq : 0 < μ.mean K) :
    ∃ i, 0 < μ.blockMass K c i i ∧
      μ.mean K / (Fintype.card T : ℝ) ^ 2 ≤ μ.blockMass K c i i := by
  have htotal : 0 < ∑ i, ∑ j, μ.blockMass K c i j := by
    rwa [μ.sum_blockMass K c]
  simpa only [μ.sum_blockMass K c] using
    exists_positive_diagonal_mass (μ.blockMass_posSemidef K c hK) htotal

end FiniteProbability

#print axioms FiniteProbability.blockMass_posSemidef
#print axioms FiniteProbability.sum_blockMass
#print axioms FiniteProbability.exists_positive_block
#print axioms FiniteProbability.mass_pos_of_blockMass_pos
#print axioms FiniteProbability.condition_mean_eq_blockMass

end KNRSKernels
