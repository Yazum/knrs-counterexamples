import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Coordinate types

A word is classified by the multiplicity of each symbol. There are at
most `(r + 1)^k` possible profiles for length `r` over `k` symbols, and
any two words of the same type differ by a coordinate permutation.
-/

open scoped BigOperators Classical

namespace KNRSKernels
namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I]

/-- A coordinate type records each symbol multiplicity, with its elementary bound. -/
noncomputable def profile (x : I → Ω) : Ω → Fin (Fintype.card I + 1) :=
  fun a => ⟨Fintype.card {i // x i = a},
    Nat.lt_succ_of_le (Fintype.card_subtype_le (fun i => x i = a))⟩

@[simp] theorem profile_val (x : I → Ω) (a : Ω) :
    (profile x a).val = Fintype.card {i // x i = a} := rfl

/-- Permuting coordinates preserves the type. -/
theorem profile_comp_perm (x : I → Ω) (e : Equiv.Perm I) :
    profile (x ∘ e) = profile x := by
  funext a
  apply Fin.ext
  exact Fintype.card_congr (e.subtypeEquiv (fun i => Iff.rfl))

/-- Equality of types is realized by an actual coordinate permutation. -/
theorem exists_perm_of_profile_eq {x y : I → Ω} (h : profile x = profile y) :
    ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  have hc (a : Ω) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    exact (congrArg (fun p => (p a).val) h).symm
  let ef (a : Ω) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (hc a)
  let e : Equiv.Perm I :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨e, fun i => ?_⟩
  exact (ef (y i) ⟨i, rfl⟩).property

theorem profile_eq_iff_exists_perm (x y : I → Ω) :
    profile x = profile y ↔ ∃ e : Equiv.Perm I, ∀ i, x (e i) = y i := by
  refine ⟨exists_perm_of_profile_eq, ?_⟩
  rintro ⟨e, he⟩
  have hxy : x ∘ e = y := funext he
  rw [← hxy, profile_comp_perm]

/-- Product weights are constant within a coordinate type. -/
theorem prod_eq_of_profile_eq {M : Type*} [CommMonoid M] (w : Ω → M)
    {x y : I → Ω} (h : profile x = profile y) :
    (∏ i, w (x i)) = ∏ i, w (y i) := by
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq h
  calc
    (∏ i, w (x i)) = ∏ i, w (x (e i)) := (Equiv.prod_comp e _).symm
    _ = ∏ i, w (y i) := by simp_rw [he]

/-- The ambient profile space has the following polynomial cardinality. -/
theorem card_profile_space [Fintype Ω] :
    Fintype.card (Ω → Fin (Fintype.card I + 1)) =
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  simp

/-- In particular the set of nonempty coordinate types has at most that size. -/
theorem card_realized_profiles_le [Fintype Ω] :
    Fintype.card (Set.range (profile : (I → Ω) → Ω → Fin (Fintype.card I + 1))) ≤
      (Fintype.card I + 1) ^ Fintype.card Ω := by
  rw [← card_profile_space]
  exact Fintype.card_subtype_le _

end CoordinateTypes
end KNRSKernels
