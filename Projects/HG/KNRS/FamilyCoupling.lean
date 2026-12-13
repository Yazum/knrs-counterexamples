import Projects.HG.KNRS.FamilyCharges

/-! # Merging the two half laws at a common tag -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def overlapAt (a b : Atom F) (s t : Mask) (k : Tag F) : ℝ :=
  moment (owner k) (pole a k) s t * moment (owner k) (pole b k) s t

def coupling (a b : Atom F) (s t : Mask) :=
  ∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b s t k.val

def factor (f : Node → Atom F) (β : Pattern) (s : Step) : ℝ :=
  coupling P ρ (f (src s)) (f (dst s)) (β (sideA s.1)) (β (sideB s.1))

omit [Fintype F] [Field F] in
theorem overlap_bound (a b : Atom F) (s t : Mask) (k : Tag F) :
    |overlapAt a b s t k| ≤ 1 := by
  rw [overlapAt,abs_mul]
  exact mul_le_one₀ (moment_le ..) (abs_nonneg _) (moment_le ..)

theorem coupling_bound (hρ : 0 ≤ ρ) (a b : Atom F) (s t : Mask) :
    |coupling P ρ a b s t| ≤ (Nat.card (both a b) : ℝ) := by
  unfold coupling
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.card_eq_fintype_card]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro k _
  have he := attenuation_range P hρ a b k.val
  rw [abs_mul,abs_of_nonneg he.1]
  exact mul_le_one₀ he.2 (abs_nonneg _) (overlap_bound ..)

theorem coupling_support {a b : Atom F} {s t : Mask}
    (h : coupling P ρ a b s t ≠ 0) :
    ∃ k : Tag F, common a b k ∧ s ∪ t ⊆ cover (owner k) ∧
      (Disjoint s t → s = ∅ ∧ t = ∅) := by
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).2).1
  refine ⟨k.val,k.property,moment_support hm,?_⟩
  intro hd
  by_contra hn
  exact hm (moment_disjoint _ _ hd hn)

theorem coupling_live (u : Live F) (s : Step) :
    factor P ρ (liveMap u) (target u.1) s =
      (multiplicity F s : ℝ) * (sign (stepMark u.1 s) / 16) := by
  let a := liveMap u (src s)
  let b := liveMap u (dst s)
  let f := target u.1 (sideA s.1)
  let g := target u.1 (sideB s.1)
  have he (k : both a b) :
      attenuation P ρ a b k.val * overlapAt a b f g k.val = sign (stepMark u.1 s) / 16 := by
    have hh := live_owner u s k.property
    have hs := live_pair u s k.property
    dsimp only [a,b,f,g,overlapAt]
    rw [attenuation_pinned P ρ (live_good u).1 s, one_mul,hh,moment_target,moment_target,← hs]
    ring
  change (∑ k : both a b, attenuation P ρ a b k.val * overlapAt a b f g k.val) = _
  have hc : Fintype.card (both a b) = multiplicity F s := by
    rw [← Nat.card_eq_fintype_card]
    exact (live_good u).count s
  simp only [he,sum_const,card_univ,hc,nsmul_eq_mul]

def patternTerm (f : Node → Atom F) (β : Pattern) := ∏ s, factor P ρ f β s

theorem term_allowed {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    ∀ s : Step, allowed (f (src s)) (f (dst s)) := by
  intro s
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,hk,_⟩ := coupling_support P ρ hn
  exact common_allowed hk

theorem term_linked {f : Node → Atom F} {β : Pattern} (h : patternTerm P ρ f β ≠ 0) :
    Linked β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨_,_,_,hk⟩ := coupling_support P ρ hn
  exact hk

theorem live_fits {u : Live F} {β : Pattern} (h : patternTerm P ρ (liveMap u) β ≠ 0) :
    Fits u.1 β := by
  intro e
  let s : Step := ⟨e,(0 : Fin (internal e+1))⟩
  have hn := (prod_ne_zero_iff.mp h) s (mem_univ _)
  obtain ⟨t,ht,hk,_⟩ := coupling_support P ρ hn
  rw [live_owner u s ht] at hk
  exact hk

end
end HG.KNRS.Tetra.Family
