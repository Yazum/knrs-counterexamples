import Projects.HG.KNRS.KernelWitness
import Support.Kernels.FiniteTensor

/-! # The two probability spaces for the completely positive factorization

The two sides may have different sizes and different probability weights.
All rows and columns are normalized, even at states with zero weight.
-/

namespace HG.KNRS
open Finset KNRSKernels
noncomputable section

variable {X Y I J V : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype V]

structure BiMarkov (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ B x y
  row : ∀ x, ∑ y, ν.weight y * B x y = 1
  col : ∀ y, ∑ x, μ.weight x * B x y = 1

def gram (ν : FiniteProbability Y) (B : X → Y → ℝ) : SymmetricKernel X where
  val x y := ∑ z, ν.weight z * (B x z * B y z)
  symm x y := sum_congr rfl fun z _ => by rw [mul_comm (B x z)]

variable {μ : FiniteProbability X} {ν : FiniteProbability Y} {B : X → Y → ℝ}

theorem BiMarkov.nonneg_gram (h : BiMarkov μ ν B) (x y : X) : 0 ≤ gram ν B x y :=
  sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (mul_nonneg (h.nonneg x z) (h.nonneg y z))

theorem BiMarkov.markov_gram (h : BiMarkov μ ν B) : μ.IsMarkov (gram ν B) := by
  intro x _
  simp only [gram, mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (h.row x)
  apply sum_congr rfl
  intro z _
  calc
    _ = ν.weight z * B x z * ∑ y, μ.weight y * B y z := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h.col, mul_one]

theorem gram_energy (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) (f : X → ℝ) :
    μ.bilinear (gram ν B) f f = ∑ z, ν.weight z * (∑ x, μ.weight x * f x * B x z)^2 := by
  simp only [FiniteProbability.bilinear, gram, sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem gram_psd (μ : FiniteProbability X) (ν : FiniteProbability Y) (B : X → Y → ℝ) :
    μ.IsPSD (gram ν B) := by
  apply (μ.isPSD_iff_bilinear_nonneg _).mpr
  intro f
  rw [gram_energy]
  exact sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (sq_nonneg _)

theorem BiMarkov.strict {H : SimpleGraph V} (h : BiMarkov μ ν B)
    (hl : finiteDensity H μ (gram ν B) < 1) : StrictKernel H :=
  ⟨X,inferInstance,μ,gram ν B,h.nonneg_gram,gram_psd _ _ _,h.markov_gram,hl⟩

def dilute (r : ℝ) (B : X → Y → ℝ) (x : X) (y : Y) := 1 + r*(B x y - 1)

theorem BiMarkov.dilution {r : ℝ} (h : BiMarkov μ ν B) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    BiMarkov μ ν (dilute r B) := by
  constructor
  · intro x y
    unfold HG.KNRS.dilute
    linarith [hr.2,mul_nonneg hr.1 (h.nonneg x y)]
  · intro x
    have he (y : Y) : ν.weight y * HG.KNRS.dilute r B x y =
        ν.weight y + r*(ν.weight y * B x y - ν.weight y) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,ν.total,h.row]
    ring
  · intro y
    have he (x : X) : μ.weight x * HG.KNRS.dilute r B x y =
        μ.weight x + r*(μ.weight x * B x y - μ.weight x) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,μ.total,h.col]
    ring

def block (B : I → J → X → Y → ℝ) (u : I × X) (v : J × Y) :=
  B u.1 v.1 u.2 v.2

theorem BiMarkov.blocks (π : FiniteProbability I) (ρ : FiniteProbability J)
    {B : I → J → X → Y → ℝ} (h : ∀ i j, BiMarkov μ ν (B i j)) :
    BiMarkov (π.prod μ) (ρ.prod ν) (block B) := by
  constructor
  · exact fun u v => (h _ _).nonneg u.2 v.2
  · intro u
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun j => (h u.1 j).row u.2,mul_one] using
      (show ∑ j, ρ.weight j * 1 = 1 by simp [ρ.total])
  · intro v
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun i => (h i v.1).col v.2,mul_one] using
      (show ∑ i, π.weight i * 1 = 1 by simp [π.total])

def overlap (ν : FiniteProbability Y) (B C : X → Y → ℝ) (x y : X) :=
  ∑ z, ν.weight z * (B x z * C y z)

theorem BiMarkov.overlap_dilute {C : X → Y → ℝ} (h : BiMarkov μ ν B)
    (k : BiMarkov μ ν C) (r s : ℝ) (x y : X) :
    overlap ν (dilute r B) (dilute s C) x y =
      1 + r*s*(overlap ν B C x y - 1) := by
  have he (z : Y) : ν.weight z * (HG.KNRS.dilute r B x z * HG.KNRS.dilute s C y z) =
      ν.weight z + r * (ν.weight z * B x z - ν.weight z) +
      s * (ν.weight z * C y z - ν.weight z) + r*s*(ν.weight z*(B x z*C y z) -
        ν.weight z*B x z - ν.weight z*C y z + ν.weight z) := by
    unfold HG.KNRS.dilute
    ring
  simp only [overlap, he, sum_add_distrib, ← mul_sum, sum_sub_distrib,ν.total,h.row,k.row]
  ring

omit [Fintype X] [Fintype I] in
theorem gram_block (ρ : FiniteProbability J) (ν : FiniteProbability Y)
    (B : I → J → X → Y → ℝ) (u v : I × X) :
    gram (ρ.prod ν) (block B) u v =
      ∑ j, ρ.weight j * overlap ν (B u.1 j) (B v.1 j) u.2 v.2 := by
  simp only [gram, Fintype.sum_prod_type, block, FiniteProbability.prod_weight, overlap,
    mul_sum,mul_assoc]

end
end HG.KNRS
