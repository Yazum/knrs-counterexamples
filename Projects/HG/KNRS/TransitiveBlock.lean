import Projects.HG.KNRS.DoubleMass

/-! # A large rectangle of word types and a uniform transitive test -/

namespace HG.KNRS.Regularization
open KNRSKernels KNRSKernels.CoordinateTypes Finset
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]
variable {V : Type} [Fintype V] {H : SimpleGraph V}

def TransitiveTest (H : SimpleGraph V) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : SymmetricKernel Y),
    (∀ x y, 0 ≤ K x y) → K.IsTransitive →
    FiniteProbability.uniform.mean K ^ H.edgeSet.ncard ≤
      finiteDensity H FiniteProbability.uniform K

theorem largest {T : Type} [Fintype T] [Nonempty T] (μ : FiniteProbability X)
    (K : SymmetricKernel X) (c : X → T) :
    ∃ i j, μ.mean K ≤ (Fintype.card T : ℝ)^2 * μ.blockMass K c i j := by
  obtain ⟨⟨i,j⟩,_,hm⟩ := exists_max_image (univ : Finset (T × T))
    (fun p => μ.blockMass K c p.1 p.2) univ_nonempty
  refine ⟨i,j,?_⟩
  rw [← μ.sum_blockMass K c]
  calc
    _ ≤ ∑ _ : T, ∑ _ : T, μ.blockMass K c i j :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => hm (a,b) (mem_univ _)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

theorem retained (ht : TransitiveTest H) (hv : Fintype.card V ≤ 2 * H.edgeSet.ncard)
    (μ : FiniteProbability X) (K : SymmetricKernel X) (hn : ∀ x y, 0 ≤ K x y)
    (a : Hist I X) (hp : 0 < (μ.power I).blockMass (K.power I) profile a a) :
    (μ.power I).blockMass (K.power I) profile a a ^ H.edgeSet.ncard ≤
      finiteDensity H μ K ^ Fintype.card I := by
  let R := μ.power I
  let P := K.power I
  let s := typeClass a
  letI : DecidableEq (Hist I X) := fun x y => Classical.propDecidable (x = y)
  have hcell : s = univ.filter (fun x : I → X => profile x = a) := by ext; simp [s]
  have hs : 0 < R.mass s := by
    rw [hcell]
    exact R.mass_pos_of_blockMass_pos P profile a hp
  letI : Nonempty s := R.nonempty_of_mass_pos s hs
  let ν := R.condition s hs
  let W := P.restrict s
  have hw := P.restrict_nonneg s (K.power_nonneg I hn)
  have h : ν.mean W ^ H.edgeSet.ncard ≤ finiteDensity H ν W := by
    have he : ν = FiniteProbability.uniform := condition_typeClass_eq_uniform μ a hs
    rw [he]
    exact ht s W hw (typeClass_isTransitive K a)
  have hdiag : R.mass s ^ 2 * ν.mean W = R.blockMass P profile a a := by
    rw [R.blockMass_diagonal P profile a,← hcell]
    exact R.condition_mean P s hs
  rw [← finiteDensity_power,← hdiag]
  exact (type_mass_power_bound (R.mass_nonneg s) (R.mass_le_one s)
    (ν.mean_nonneg W hw) hv h).trans
    (finiteDensity_condition_le H R P (K.power_nonneg I hn) s hs)

end
end HG.KNRS.Regularization
