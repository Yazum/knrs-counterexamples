import Support.Kernels.TypeClasses
import Support.Kernels.FinitePowers
import Support.Kernels.FiniteReweighting
import Support.Kernels.FiniteSymmetries

/-!
# Uniform transitive kernels on coordinate types

The conditional product probability is uniform on a positive-mass type.
Coordinate permutations are actual automorphisms of the restricted tensor
kernel; normalization by its positive mean then gives a Markov test.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

theorem ext_weights {μ ν : FiniteProbability Ω} (h : ∀ x, μ.weight x = ν.weight x) :
    μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem eq_uniform_of_weights_eq [Nonempty Ω] (μ : FiniteProbability Ω)
    (h : ∀ x y, μ.weight x = μ.weight y) : μ = uniform := by
  apply ext_weights
  intro x
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card Ω : ℝ) * μ.weight x = 1 := by
    calc
      (Fintype.card Ω : ℝ) * μ.weight x = ∑ _y : Ω, μ.weight x := by simp
      _ = ∑ y, μ.weight y := Finset.sum_congr rfl (fun y _ => h x y)
      _ = 1 := μ.total
  change μ.weight x = (Fintype.card Ω : ℝ)⁻¹
  rw [← one_div]
  exact (eq_div_iff hc).2 (by simpa only [mul_comm] using ht)

theorem nonempty_of_mass_pos (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : Nonempty s := by
  have hne : s.Nonempty := by
    by_contra h
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [mass, hz] at hs
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩⟩

theorem isPSD_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (c : ℝ) (hc : 0 ≤ c) : μ.IsPSD (K.scale c) := by
  have heq : μ.weightedMatrix (K.scale c) = c • μ.weightedMatrix K := by
    ext x y
    simp only [weightedMatrix, SymmetricKernel.scale_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (μ.weightedMatrix (K.scale c)).PosSemidef
  rw [heq]
  exact hK.smul hc

end FiniteProbability

namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- All words realizing one specified profile; unrealized profiles give the empty set. -/
noncomputable def typeClass (c : Ω → Fin (Fintype.card I + 1)) : Finset (I → Ω) :=
  Finset.univ.filter (fun x => profile x = c)

@[simp] theorem mem_typeClass (c : Ω → Fin (Fintype.card I + 1)) (x : I → Ω) :
    x ∈ typeClass c ↔ profile x = c := by simp [typeClass]

/-- Precomposition by a coordinate permutation on the full word space. -/
def permuteWords (e : Equiv.Perm I) : (I → Ω) ≃ (I → Ω) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [Fintype I] [Fintype Ω] in
@[simp] theorem permuteWords_apply (e : Equiv.Perm I) (x : I → Ω) (i : I) :
    permuteWords e x i = x (e i) := rfl

/-- The same permutation restricted to a type class. -/
noncomputable def permuteClass (c : Ω → Fin (Fintype.card I + 1)) (e : Equiv.Perm I) :
    typeClass c ≃ typeClass c :=
  (permuteWords e).subtypeEquiv (fun x => by simp [permuteWords, profile_comp_perm])

theorem typeClass_isTransitive (K : SymmetricKernel Ω)
    (c : Ω → Fin (Fintype.card I + 1)) :
    ((K.power I).restrict (typeClass c)).IsTransitive := by
  intro x y
  have hxy : profile x.val = profile y.val :=
    (mem_typeClass c x.val).1 x.property |>.trans ((mem_typeClass c y.val).1 y.property).symm
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq hxy
  refine ⟨permuteClass c e, ?_, ?_⟩
  · apply Subtype.ext
    exact funext he
  · intro a b
    change (∏ i, K (a.val (e i)) (b.val (e i))) = ∏ i, K (a.val i) (b.val i)
    exact Equiv.prod_comp e (fun i => K (a.val i) (b.val i))

theorem condition_typeClass_eq_uniform (μ : FiniteProbability Ω)
    (c : Ω → Fin (Fintype.card I + 1))
    (hc : 0 < (μ.power I).mass (typeClass c)) :
    letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
    (μ.power I).condition (typeClass c) hc = FiniteProbability.uniform := by
  letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
  apply FiniteProbability.eq_uniform_of_weights_eq
  intro x y
  apply congrArg (fun a => a / (μ.power I).mass (typeClass c))
  change (∏ i, μ.weight (x.val i)) = ∏ i, μ.weight (y.val i)
  exact prod_eq_of_profile_eq μ.weight
    (((mem_typeClass c x.val).1 x.property).trans ((mem_typeClass c y.val).1 y.property).symm)

end CoordinateTypes
end KNRSKernels
