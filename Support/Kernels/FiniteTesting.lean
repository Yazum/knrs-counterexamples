import Support.Kernels.TypeClassTests
import Support.Kernels.TypeLimit

/-!
# Finite kernel testing predicates

These are explicitly finite-space statements. They do not define the
source's regular-KNRS property, which is a property of graphons on `[0,1]`.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

/-- The finite uniform vertex-transitive Markov tests for finite kernels. -/
def FiniteTransitiveTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] [Nonempty Ω] (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → FiniteProbability.uniform.IsPSD K →
    FiniteProbability.uniform.IsMarkov K → K.IsTransitive →
    1 ≤ finiteDensity H FiniteProbability.uniform K

/-- All finite weighted nonnegative PSD kernels, without Markov normalization. -/
def FinitePSDTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K →
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K

/-- All finite weighted nonnegative PSD Markov kernels. -/
def FiniteMarkovTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K → μ.IsMarkov K →
    1 ≤ finiteDensity H μ K

theorem FinitePSDTesting.markov {H : SimpleGraph V} (hH : FinitePSDTesting.{u} H) :
    FiniteMarkovTesting.{u} H := by
  intro Ω _ μ K hnonneg hpsd hmarkov
  simpa only [μ.mean_eq_one K hmarkov, one_pow] using hH Ω μ K hnonneg hpsd

theorem FiniteMarkovTesting.transitive {H : SimpleGraph V} (hH : FiniteMarkovTesting.{u} H) :
    FiniteTransitiveTesting.{u} H := by
  intro Ω _ _ K hnonneg hpsd hmarkov _
  exact hH Ω FiniteProbability.uniform K hnonneg hpsd hmarkov

/-- A transitive Markov test yields the mean-power bound on the corresponding
unnormalized transitive kernel. Zero mean is handled without division. -/
theorem FiniteTransitiveTesting.mean_lower_bound {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (K : SymmetricKernel Ω) (hnonneg : ∀ x y, 0 ≤ K x y)
    (hpsd : FiniteProbability.uniform.IsPSD K) (htrans : K.IsTransitive) :
    FiniteProbability.uniform.mean K ^ H.edgeSet.ncard ≤
      finiteDensity H FiniteProbability.uniform K := by
  let μ : FiniteProbability Ω := FiniteProbability.uniform
  change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
  have hm : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hz : μ.mean K = 0
  · by_cases he : H.edgeSet.ncard = 0
    · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
        ((Set.ncard_eq_zero (Set.toFinite _)).mp he)
      simp [hbot]
    · simpa only [hz, zero_pow he] using finiteDensity_nonneg H μ K hnonneg
  · have hp : 0 < μ.mean K := lt_of_le_of_ne hm (Ne.symm hz)
    have hscaled : ∀ x y, 0 ≤ K.scale (μ.mean K)⁻¹ x y :=
      fun x y => mul_nonneg (inv_nonneg.mpr hm) (hnonneg x y)
    have ht := hH Ω (K.scale (μ.mean K)⁻¹) hscaled
      (μ.isPSD_scale K hpsd _ (inv_nonneg.mpr hm))
      (htrans.normalize_isMarkov hz) (htrans.scale _)
    rw [finiteDensity_scale] at ht
    change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
    calc
      μ.mean K ^ H.edgeSet.ncard = μ.mean K ^ H.edgeSet.ncard * 1 := (mul_one _).symm
      _ ≤ μ.mean K ^ H.edgeSet.ncard *
          ((μ.mean K)⁻¹ ^ H.edgeSet.ncard * finiteDensity H μ K) :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg hm _)
      _ = finiteDensity H μ K := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hp), one_pow, one_mul]

end KNRSKernels
