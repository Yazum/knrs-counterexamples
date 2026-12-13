import Projects.HG.KNRS.Counting

/-! # Counting by successive choices, with constraints checked on actual fibres -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable {q r t w : ℕ} {a b c : ℝ} {X Y Z W : Type}

theorem empty [IsEmpty X] (hq : 1 < q) : AtMost q X r a := by
  letI := Fintype.ofFinite X
  rw [AtMost, Nat.card_eq_fintype_card, Fintype.card_eq_zero,Nat.cast_zero]
  exact (budget_pos hq r a).le

theorem split [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y) (hy : AtMost q Y r a)
    (h : ∀ x, AtMost q {y // f y = f x} t b) : AtMost q X (r+t) (a+b) := by
  apply fibres hq f hy
  intro y
  by_cases he : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := he
    exact h x
  · haveI : IsEmpty {x // f x = y} := ⟨fun x => he ⟨x.val,x.property⟩⟩
    exact empty hq

theorem triple [Finite Y] [Finite Z] [Finite W] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (h : X → W)
    (hf : AtMost q Y r a) (hg : AtMost q Z t b) (hh : AtMost q W w c)
    (hi : ∀ x y, f x = f y → g x = g y → h x = h y → x = y) :
    AtMost q X (r+(t+w)) (a+(b+c)) := by
  refine inj (fun x => (f x,g x,h x)) ?_ (prod hq hf (prod hq hg hh))
  intro x y he
  simp only [Prod.mk.injEq] at he
  exact hi x y he.1 he.2.1 he.2.2

theorem pair [Finite Y] [Finite Z] (hq : 1 < q)
    (f : X → Y) (g : X → Z) (hf : AtMost q Y r a) (hg : AtMost q Z t b)
    (hi : ∀ x y, f x = f y → g x = g y → x = y) :
    AtMost q X (r+t) (a+b) := by
  refine inj (fun x => (f x,g x)) ?_ (prod hq hf hg)
  intro x y he
  exact hi x y (congrArg Prod.fst he) (congrArg Prod.snd he)

end AtMost
end
end HG.KNRS.Tetra
