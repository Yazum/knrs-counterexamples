import Projects.HG.KNRS.ScaleRecord
import Projects.HG.KNRS.RankDistances

/-! # Matching lower bound for each of the sixteen radial patterns -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V]
local instance : Fintype (Dual K V) := AtRad.dualEnum
local notation "D" => finrank K V
local notation "q" => Fintype.card K

theorem draw_card (h : 4 ≤ D) :
    (q:ℝ)^(D*4) * margin q ^ 8 * (q:ℝ)^4 ≤ Nat.card (Draw K V) := by
  have hd : 4 ≤ finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact h
  have hl := frame_count_lower hd
  rw [Subspace.dual_finrank_eq] at hl
  rw [Draw,Nat.card_prod,Nat.card_fun,Nat.card_units,Nat.card_eq_fintype_card (α := K),
    Nat.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl (by positivity))
  have he : (q:ℝ)-1 = margin q * q := by
    rw [margin,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
  rw [he,mul_pow]
  ring

theorem scale_card (r : Radii) :
    Nat.card ((Fin 4 → K) × (Inactive r → Dual K V)) =
      q^4 * q^(D*(4-mass r)) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,inactive_count,
    Module.natCard_eq_pow_finrank (V := Dual K V) (K := K),
    Subspace.dual_finrank_eq,Nat.card_eq_fintype_card (α := K),← pow_mul]

theorem scale_fibre {r : Radii} {X : Type} {w : X → Draw K V} (hi : Function.Injective w)
    (hp : ∀ x y, pin (chip (w x) r) = pin (chip (w y) r)) :
    (Nat.card X : ℝ) ≤ (q:ℝ)^4 * (q:ℝ)^(D*(4-mass r)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp; positivity
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨z,hz⟩ := dual_rows (w o).1
    let f (x : X) := encode r z (w x)
    have hf : Function.Injective f := by
      intro x y he
      apply hi
      refine encode_inj (pin_chip_injective (hp x y)) ?_ he
      intro i hri
      exact chip_scale (pin_chip_injective (hp x o)) hri (by simp [hz])
    have hu := Nat.card_le_card_of_injective f hf
    rw [scale_card] at hu
    exact_mod_cast hu

abbrev Matches (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : Distances) :=
  {A : Potentials (Sym K V) // dist A = k}

theorem radial_count_lower (h : 4 ≤ D) (r : Radii) :
    (q:ℝ)^(D*mass r) * margin q ^ 8 ≤ Nat.card (Matches K V (radial r)) := by
  let f (w : Draw K V) : Matches K V (radial r) := ⟨pin (chip w r),dist_pin w r⟩
  have he (b : Matches K V (radial r)) (x y : {x // f x = b}) :
      pin (chip x.val r) = pin (chip y.val r) := by
    have hu := congrArg Subtype.val (x.property.trans y.property.symm)
    exact hu
  have hf := fibre_card_le f (fun b => scale_fibre Subtype.val_injective (he b))
  have hm : mass r ≤ 4 := by
    rw [← radial_mass]
    have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
    unfold radial
    exact Nat.add_le_add (Nat.add_le_add (hb _) (hb _)) (Nat.add_le_add (hb _) (hb _))
  have hs := (draw_card h).trans hf
  rw [show D*4 = D*mass r + D*(4-mass r) by rw [← Nat.mul_add,Nat.add_sub_of_le hm],
    pow_add] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q:ℝ)^4 * (q:ℝ)^(D*(4-mass r)))
  exact le_trans (le_of_eq (by ring)) hs

end Four
end
end HG.KNRS.Tetra
