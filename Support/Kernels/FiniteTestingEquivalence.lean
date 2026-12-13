import Support.Kernels.FiniteTesting
import Support.Kernels.FiniteCompression
import Support.Kernels.IsolatedVertices

/-!
# The finite-space testing equivalence

Uniform transitive
Markov tests imply every finite weighted PSD test. Passing to arbitrary
probability spaces and identifying graphon regular-KNRS remain separate.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

theorem FiniteTransitiveTesting.psd_of_card_le_twice_edges {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H)
    (hvertices : Fintype.card V ≤ 2 * H.edgeSet.ncard) :
    FinitePSDTesting.{u} H := by
  classical
  intro Ω _ μ K hnonneg hpsd
  have hq : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hm : H.edgeSet.ncard = 0
  · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
      ((Set.ncard_eq_zero (Set.toFinite _)).mp hm)
    simp [hbot]
  by_cases hzero : μ.mean K = 0
  · simpa only [hzero, zero_pow hm] using finiteDensity_nonneg H μ K hnonneg
  have hqpos : 0 < μ.mean K := lt_of_le_of_ne hq (Ne.symm hzero)
  apply le_of_pow_le_polynomial_mul_pow (finiteDensity_nonneg H μ K hnonneg)
    (2 * Fintype.card Ω * H.edgeSet.ncard)
  intro r _hr
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let μr := μ.power (Fin r)
  let L := K.power (Fin r)
  let T := Ω → Fin (Fintype.card (Fin r) + 1)
  letI : DecidableEq T := fun a b => Classical.propDecidable (a = b)
  let c : (Fin r → Ω) → T := CoordinateTypes.profile
  have hL : μr.IsPSD L := μ.isPSD_power K (Fin r) hpsd
  have hLnonneg : ∀ x y, 0 ≤ L x y := K.power_nonneg (Fin r) hnonneg
  have hLmean : μr.mean L = μ.mean K ^ r := by
    simp only [μr, L, FiniteProbability.mean_power, Fintype.card_fin]
  obtain ⟨i, hEi, hmass⟩ := μr.exists_positive_block L c hL
    (hLmean.symm ▸ pow_pos hqpos r)
  let s := CoordinateTypes.typeClass i
  have hcell : s = Finset.univ.filter (fun x => c x = i) := by
    ext x
    simp [s, CoordinateTypes.typeClass, c]
  have hs' := μr.mass_pos_of_blockMass_pos L c i hEi
  have hs : 0 < μr.mass s := by simpa only [← hcell] using hs'
  letI : Nonempty s := μr.nonempty_of_mass_pos s hs
  let ν := μr.condition s hs
  let R := L.restrict s
  have huniform : ν = FiniteProbability.uniform :=
    CoordinateTypes.condition_typeClass_eq_uniform μ i hs
  have hRpsd : ν.IsPSD R := μr.isPSD_condition L hL s hs
  have hRnonneg : ∀ x y, 0 ≤ R x y := L.restrict_nonneg s hLnonneg
  have hRtest : ν.mean R ^ H.edgeSet.ncard ≤ finiteDensity H ν R := by
    rw [huniform] at hRpsd ⊢
    exact hH.mean_lower_bound R hRnonneg hRpsd (CoordinateTypes.typeClass_isTransitive K i)
  have hdiag : μr.mass s ^ 2 * ν.mean R = μr.blockMass L c i i := by
    change μr.mass s ^ 2 * (μr.condition s hs).mean (L.restrict s) = _
    rw [μr.condition_mean L s hs, hcell]
    exact (μr.blockMass_diagonal L c i).symm
  have hretained : μr.blockMass L c i i ^ H.edgeSet.ncard ≤ finiteDensity H μr L := by
    rw [← hdiag]
    exact (type_mass_power_bound (μr.mass_nonneg s) (μr.mass_le_one s)
      (ν.mean_nonneg R hRnonneg) hvertices hRtest).trans
        (finiteDensity_condition_le H μr L hLnonneg s hs)
  have hT : Fintype.card T = (r + 1) ^ Fintype.card Ω := by
    simp [T]
  have hTpos : 0 < (Fintype.card T : ℝ) ^ 2 := by
    rw [hT]
    positivity
  have hmass' : μ.mean K ^ r ≤
      (Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i := by
    rw [hLmean] at hmass
    simpa only [mul_comm] using (div_le_iff₀ hTpos).1 hmass
  calc
    (μ.mean K ^ H.edgeSet.ncard) ^ r = (μ.mean K ^ r) ^ H.edgeSet.ncard := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i) ^ H.edgeSet.ncard :=
      pow_le_pow_left₀ (pow_nonneg hq r) hmass' _
    _ = (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) *
        μr.blockMass L c i i ^ H.edgeSet.ncard := by rw [mul_pow, ← pow_mul]
    _ ≤ (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) * finiteDensity H μr L :=
      mul_le_mul_of_nonneg_left hretained (by positivity)
    _ = ((r : ℝ) + 1) ^ (2 * Fintype.card Ω * H.edgeSet.ncard) *
        finiteDensity H μ K ^ r := by
      simp only [hT, Nat.cast_pow, Nat.cast_add, Nat.cast_one, μr, L,
        finiteDensity_power, Fintype.card_fin, ← pow_mul]
      congr 2
      ring

/-- Finite uniform transitive Markov kernels suffice for all finite weighted
PSD kernels. Isolated vertices are removed only within this proof and restored
by exact density and edge-count identities. -/
theorem FiniteTransitiveTesting.psd {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) : FinitePSDTesting.{u} H := by
  classical
  have hs : FiniteTransitiveTesting.{u} (H.induce H.support) := by
    intro Ω _ _ K hnonneg hpsd hmarkov htrans
    rw [finiteDensity_induce_support]
    exact hH Ω K hnonneg hpsd hmarkov htrans
  have hcard : Fintype.card H.support ≤ 2 * (H.induce H.support).edgeSet.ncard := by
    rw [ncard_edges_induce_support]
    exact card_vertices_induce_support_le H
  intro Ω _ μ K hnonneg hpsd
  have h := hs.psd_of_card_le_twice_edges hcard Ω μ K hnonneg hpsd
  simpa only [ncard_edges_induce_support, finiteDensity_induce_support] using h

end KNRSKernels
