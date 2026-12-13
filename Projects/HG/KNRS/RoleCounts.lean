import Projects.HG.KNRS.FamilyDominance

/-! # Lemma 7.2 counted by the actual junction roles -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

def junctionRole (f : Node → Atom F) (v : Corner) : Corner :=
  match f (.inl v) with
  | .inl x => x.1
  | .inr _ => 0

def Distinct (f : Node → Atom F) := Function.Injective (junctionRole f)
def Single (f : Node → Atom F) := ∀ v, junctionRole f v = junctionRole f 0

theorem live_roles (u : Live F) : Distinct (liveMap u) := by
  change Function.Injective (translate u.1)
  exact Function.LeftInverse.injective (translate_inv u.1)

theorem fold_roles (u : Fold F) : Single (foldMap u) := fun _ => rfl

omit [Field F] in
theorem incompatible {f : Node → Atom F} (h : Distinct f) (g : Single f) : False :=
  (show (1:Corner) ≠ 0 by decide) (h (g 1))

theorem role_counts [Fintype F] (h₂ : (2:F) ≠ 0) :
    Nat.card {f : Node → Atom F // Good f ∧ Distinct f} = 4 * Fintype.card F ^ 3 ∧
    Nat.card {f : Node → Atom F // Good f ∧ Single f} = 4 * Fintype.card F ^ 2 ∧
    ∀ f : Node → Atom F, Good f → Distinct f ∨ Single f := by
  let A : Live F → {f : Node → Atom F // Good f ∧ Distinct f} :=
    fun u => ⟨liveMap u,live_good u,live_roles u⟩
  let B : Fold F → {f : Node → Atom F // Good f ∧ Single f} :=
    fun u => ⟨foldMap u,fold_good u,fold_roles u⟩
  have ha : Function.Bijective A := by
    refine ⟨fun _ _ he => live_inj (congrArg Subtype.val he),?_⟩
    rintro ⟨f,hf,hd⟩
    rcases (good_iff h₂ f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨u,rfl⟩
    · exact (incompatible hd (fold_roles v)).elim
  have hb : Function.Bijective B := by
    refine ⟨fun _ _ he => fold_inj (congrArg Subtype.val he),?_⟩
    rintro ⟨f,hf,hs⟩
    rcases (good_iff h₂ f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact (incompatible (live_roles u) hs).elim
    · exact ⟨v,rfl⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective A ha).symm).trans ?_,
    (Nat.card_congr (Equiv.ofBijective B hb).symm).trans ?_,?_⟩
  · simp [Live,Corner,Nat.card_eq_fintype_card]
    ring
  · simp [Fold,Corner,Nat.card_eq_fintype_card]
    ring
  · intro f hf
    rcases (good_iff h₂ f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact Or.inl (live_roles u)
    · exact Or.inr (fold_roles v)

end
end HG.KNRS.Tetra.Family
