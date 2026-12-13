import Projects.HG.KNRS.TransitiveBlock

/-! # Symmetric regularization by doubled types for arbitrary finite hosts -/

namespace HG.KNRS.Regularization
open KNRSKernels KNRSKernels.CoordinateTypes Finset
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]
variable {V : Type} [Fintype V] {H : SimpleGraph V}

theorem rectangle (ht : TransitiveTest H) (hv : Fintype.card V ≤ 2 * H.edgeSet.ncard)
    (μ : FiniteProbability X) (K : SymmetricKernel X) (hn : ∀ x y, 0 ≤ K x y)
    (a b : Hist I X) (hp : 0 < (μ.power I).blockMass (K.power I) profile a b) :
    (μ.power I).blockMass (K.power I) profile a b ^ H.edgeSet.ncard ≤
      finiteDensity H μ K ^ Fintype.card I := by
  have hm := double_mass μ K a b hn
  have hh := retained ht hv μ K hn (merge a b) ((sq_pos_of_pos hp).trans_le hm)
  have he := (pow_le_pow_left₀ (sq_nonneg _) hm H.edgeSet.ncard).trans hh
  rw [Fintype.card_sum,← two_mul,mul_comm 2 (Fintype.card I),pow_mul,← pow_mul,
    mul_comm 2 H.edgeSet.ncard,pow_mul] at he
  exact le_of_sq_le_sq he (pow_nonneg (finiteDensity_nonneg H μ K hn) _)

theorem remove_types (ht : TransitiveTest H) (hv : Fintype.card V ≤ 2 * H.edgeSet.ncard)
    (μ : FiniteProbability X) (K : SymmetricKernel X) (hn : ∀ x y, 0 ≤ K x y) :
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K := by
  apply le_of_pow_le_polynomial_mul_pow (finiteDensity_nonneg H μ K hn)
    (2 * Fintype.card X * H.edgeSet.ncard)
  intro n _
  let I := Fin n
  letI : DecidableEq I := fun x y => Classical.propDecidable (x = y)
  have hq := μ.mean_nonneg K hn
  let L := K.power I
  let R := μ.power I
  obtain ⟨a,b,he⟩ := largest R L profile
  have htcard : Fintype.card (Hist I X) = (n+1) ^ Fintype.card X := by simp [Hist,I]
  have hm : R.mean L = μ.mean K ^ n := by
    simp only [R,L,I,FiniteProbability.mean_power,Fintype.card_fin]
  have hmass : μ.mean K ^ n ≤ (Fintype.card (Hist I X) : ℝ) ^ 2 * R.blockMass L profile a b :=
    hm.symm.trans_le he
  have hret : R.blockMass L profile a b ^ H.edgeSet.ncard ≤ finiteDensity H μ K ^ n := by
    by_cases hp : 0 < R.blockMass L profile a b
    · simpa only [I,Fintype.card_fin] using rectangle ht hv μ K hn a b hp
    have hz := le_antisymm (le_of_not_gt hp) (R.blockMass_nonneg L profile (K.power_nonneg I hn) a b)
    by_cases hed : H.edgeSet.ncard = 0
    · have hb : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hed)
      simp [hb]
    rw [hz,zero_pow hed]
    exact pow_nonneg (finiteDensity_nonneg H μ K hn) _
  rw [← pow_mul,mul_comm H.edgeSet.ncard,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hq n) hmass _).trans ?_
  rw [mul_pow,htcard,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    ← pow_mul,← pow_mul,← mul_assoc (Fintype.card X) 2,mul_comm (Fintype.card X) 2]
  exact mul_le_mul_of_nonneg_left hret (by positivity)

theorem all_kernels (ht : TransitiveTest H)
    (μ : FiniteProbability X) (K : SymmetricKernel X) (hn : ∀ x y, 0 ≤ K x y) :
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K := by
  have ht' : TransitiveTest (H.induce H.support) := by
    intro Y fy ny L hL htrans
    rw [ncard_edges_induce_support,finiteDensity_induce_support]
    exact ht Y L hL htrans
  have hv : Fintype.card H.support ≤ 2 * (H.induce H.support).edgeSet.ncard := by
    rw [ncard_edges_induce_support]
    exact card_vertices_induce_support_le H
  simpa only [ncard_edges_induce_support,finiteDensity_induce_support] using
    remove_types ht' hv μ K hn

theorem sidorenko (ht : TransitiveTest H) : Sidorenko H :=
  sidorenko_of_kernels H fun _ _ μ K hn => all_kernels ht μ K hn

end
end HG.KNRS.Regularization
