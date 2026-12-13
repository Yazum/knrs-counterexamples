import Projects.HG.KNRS.Agreement
import Projects.HG.KNRS.AffineRestriction

/-! # Counting a form subject to a rank constraint relative to a fixed form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [Fintype K] [Fintype V]

abbrev dualEnum : Fintype (Dual K V) :=
  Fintype.ofInjective (fun f : Dual K V => (f : V → K)) DFunLike.coe_injective

local instance : Fintype (Dual K V) := dualEnum

theorem free_bound (R : Submodule K V) :
    AtMost (Fintype.card K) (AtRad R) 0 (tri (finrank K V-finrank K R)) := by
  have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    omega
  rw [h]
  exact AtMost.inj inverseForm inverse_injective
    (AtMost.sym (K := K) (V := ↥R.dualAnnihilator))

def excess (B : AtRad R) (C : AtRad S) :=
  nullity (B.val-C.val) - finrank K ↥(R ⊓ S)

omit [Fintype K] in
theorem excess_le (B : AtRad R) (C : AtRad S) :
    B.excess C ≤ finrank K (Common R S) :=
  (B.difference_cost C).trans (LinearMap.ker (B.sharedDiff C).val).finrank_le

omit [Fintype K] in
theorem excess_add (B : AtRad R) (C : AtRad S) :
    B.excess C + finrank K ↥(R ⊓ S) = nullity (B.val-C.val) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (B.shared_radical C))

set_option maxHeartbeats 950000 in
theorem relative_bound (C : AtRad S) (t : ℕ) (R : Submodule K V) :
    AtMost (Fintype.card K) {B : AtRad R // t ≤ B.excess C} t
      ((tri (finrank K V-finrank K R) : ℝ) - tri t) := by
  by_cases ht : t ≤ finrank K (Common R S)
  · have h : finrank K V-finrank K R = finrank K R.dualAnnihilator := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq R
      omega
    rw [h]
    let g (B : {B : AtRad R // t ≤ B.excess C}) := B.val.inverseForm
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (inverse_injective he)
    have hf : Function.Injective (fstIn R S) :=
      Submodule.inclusion_injective (Submodule.dualAnnihilator_anti le_sup_left)
    exact AtMost.affine (K := K) (V := ↥R.dualAnnihilator) (W := ↥(Common R S))
      hf (pull (sndIn R S) C.inverseForm) ht hg
      (by
        intro B
        change t ≤ nullity (B.val.sharedDiff C)
        exact B.property.trans (B.val.difference_cost C))
  · haveI : IsEmpty {B : AtRad R // t ≤ B.excess C} :=
      ⟨fun B => ht (B.property.trans (B.val.excess_le C))⟩
    rw [AtMost]
    simpa using (budget_pos (Fintype.one_lt_card (α := K)) t
      ((tri (finrank K V-finrank K R) : ℝ) - tri t)).le

end AtRad
end
end HG.KNRS.Tetra
