import Projects.HG.KNRS.FactorCount

/-! # Choosing a subspace between two previously specified subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Slice (A B : Submodule K V) (s : ℕ) :=
  {S : Submodule K V // A ≤ S ∧ S ≤ B ∧ finrank K S = s}

def spaceExp (a s b : ℕ) : ℝ := ((s:ℝ)-a) * ((b:ℝ)-s)

variable [Fintype V] [Fintype K]

theorem slice_bound (A B : Submodule K V) (s : ℕ) :
    AtMost (Fintype.card K) (Slice A B s) (finrank K V)
      (spaceExp (finrank K A) s (finrank K B)) := by
  cases isEmpty_or_nonempty (Slice A B s) with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨S⟩ := h
    have ha := (Submodule.finrank_mono S.property.1).trans_eq S.property.2.2
    have hb := S.property.2.2.symm.trans_le (Submodule.finrank_mono S.property.2.1)
    have hh := AtMost.interval (S := fun S : Slice A B s => S.val)
      Subtype.val_injective (fun S => S.property.1) (fun S => S.property.2.1)
      (fun S => S.property.2.2)
    rw [Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb] at hh
    exact AtMost.mono Fintype.one_lt_card hh
      ((Nat.sub_le _ _).trans (hb.trans B.finrank_le)) le_rfl

theorem choose_space {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B : Submodule K V) (f : X → Submodule K V) {s : ℕ}
    (bounds : ∀ x, A ≤ f x ∧ f x ≤ B ∧ finrank K (f x) = s)
    (rest : ∀ x, AtMost (Fintype.card K) {y // f y = f x} r e) :
    AtMost (Fintype.card K) X (finrank K V + r)
      (spaceExp (finrank K A) s (finrank K B) + e) := by
  let F (x : X) : Slice A B s := ⟨f x,bounds x⟩
  apply AtMost.split Fintype.one_lt_card F (slice_bound A B s)
  intro x
  let g (y : {y // F y = F x}) : {y // f y = f x} :=
    ⟨y.val,congrArg Subtype.val y.property⟩
  refine AtMost.inj g ?_ (rest x)
  intro y z he
  have hu := congrArg Subtype.val he
  exact Subtype.ext hu

theorem choose_three {X : Type} [Finite X] {r : ℕ} {e : ℝ}
    (A B C D : Submodule K V) (f g h : X → Submodule K V) {a b c : ℕ}
    (hf : ∀ x, A ≤ f x ∧ f x ≤ D ∧ finrank K (f x) = a)
    (hg : ∀ x, B ≤ g x ∧ g x ≤ D ∧ finrank K (g x) = b)
    (hh : ∀ x, C ≤ h x ∧ h x ≤ D ∧ finrank K (h x) = c)
    (rest : ∀ x, AtMost (Fintype.card K)
      {y // f y = f x ∧ g y = g x ∧ h y = h x} r e) :
    AtMost (Fintype.card K) X (3 * finrank K V + r)
      (spaceExp (finrank K A) a (finrank K D) +
        spaceExp (finrank K B) b (finrank K D) + spaceExp (finrank K C) c (finrank K D) + e) := by
  let F (x : X) : Slice A D a × Slice B D b × Slice C D c :=
    (⟨f x,hf x⟩,⟨g x,hg x⟩,⟨h x,hh x⟩)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hu := AtMost.prod hq (slice_bound A D a)
    (AtMost.prod hq (slice_bound B D b) (slice_bound C D c))
  rw [← Nat.add_assoc,show finrank K V + finrank K V + finrank K V = 3 * finrank K V by omega,
    ← add_assoc] at hu
  apply AtMost.split hq F hu
  intro x
  let G (y : {y // F y = F x}) : {y // f y = f x ∧ g y = g x ∧ h y = h x} :=
    ⟨y.val,by
      have he := y.property
      simpa only [F,Prod.mk.injEq,Subtype.mk.injEq] using he⟩
  refine AtMost.inj G ?_ (rest x)
  intro y z he
  have hv := congrArg Subtype.val he
  exact Subtype.ext hv

end
end HG.KNRS.Tetra
