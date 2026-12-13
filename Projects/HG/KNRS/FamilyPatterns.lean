import Projects.HG.KNRS.FamilyCoupling
import Projects.HG.KNRS.PatternSum

/-! # Signed leading terms and absolute bounds -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)


def leading (f : Node → Atom F) :=
  ∑ β : Pattern, if β = blank then 0 else patternTerm P ρ f β

def repetitions (F : Type) [Fintype F] := ∏ s, (multiplicity F s : ℝ)

theorem repetitions_pos : 0 < repetitions F := by
  apply prod_pos
  intro s _
  unfold multiplicity
  split <;> positivity

theorem live_exact (u : Live F) :
    leading P ρ (liveMap u) = -(repetitions F / 16^(2*girthParam)) := by
  have ht : target u.1 ≠ blank := fun he => boundary_nonempty _ (congrFun he 0)
  unfold leading
  rw [sum_eq_single (target u.1)]
  · rw [if_neg ht,patternTerm]
    simp only [coupling_live,prod_mul_distrib,prod_div_distrib,product_mark,prod_const,
      card_univ,steps]
    unfold repetitions
    ring
  · intro β _ hne
    split
    · rfl
    next hb =>
      by_contra hn
      exact hne (pattern_unique (live_fits P ρ hn) (term_linked P ρ hn) hb)
  · simp

theorem leading_zero {f : Node → Atom F} (hf : Pinned f) (hg : ¬ Good f) :
    leading P ρ f = 0 := by
  apply sum_eq_zero
  intro β _
  split
  · rfl
  · exact by_contra fun hn => hg ⟨hf,term_allowed P ρ hn⟩

theorem leading_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 *
      ∏ s : Step, (Nat.card (both (f (src s)) (f (dst s))) : ℝ) := by
  let r (s : Step) := (Nat.card (both (f (src s)) (f (dst s))) : ℝ)
  have hb (β : Pattern) : |if β = blank then 0 else patternTerm P ρ f β| ≤ ∏ s, r s := by
    split
    · rw [abs_zero]
      exact prod_nonneg fun _ _ => Nat.cast_nonneg _
    · rw [patternTerm,abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _)
        (fun s _ => coupling_bound P ρ hρ _ _ _ _)
  unfold leading
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun β _ => hb β)).trans_eq ?_)
  rw [sum_const,card_univ,pattern_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem good_bound {f : Node → Atom F} (hρ : 0 ≤ ρ) (hg : Good f) :
    |leading P ρ f| ≤ 2^24 * repetitions F := by
  simpa only [hg.count,repetitions] using leading_bound P ρ (f := f) hρ

theorem all_bound (f : Node → Atom F) (hρ : 0 ≤ ρ) :
    |leading P ρ f| ≤ 2^24 * (Fintype.card (Tag F) : ℝ)^(2*girthParam) := by
  refine (leading_bound P ρ hρ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (Fintype.card (Tag F) : ℝ)^(2*girthParam) =
      ∏ _s : Step, (Fintype.card (Tag F) : ℝ) := by rw [prod_const,card_univ,steps]
  rw [he]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro s _
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

end
end HG.KNRS.Tetra.Family
