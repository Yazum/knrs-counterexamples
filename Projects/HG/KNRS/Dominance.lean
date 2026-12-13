import Projects.HG.KNRS.PatternSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! # The extra free current dominates every folded contribution -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def assembleBoth : Live F ⊕ Fold F → {f : Node → Atom F // Good f}
  | .inl u => ⟨liveMap u, live_good u⟩
  | .inr v => ⟨foldMap v, fold_good v⟩

omit [Fintype F] in
theorem assemble_bijective (h2 : (2:F) ≠ 0) : Function.Bijective (assembleBoth (F := F)) := by
  constructor
  · rintro (u|u) (v|v) he
    · exact congrArg Sum.inl (live_inj (congrArg Subtype.val he))
    · exact (live_ne_fold u v (congrArg Subtype.val he)).elim
    · exact (live_ne_fold v u (congrArg Subtype.val he.symm)).elim
    · exact congrArg Sum.inr (fold_inj (congrArg Subtype.val he))
  · rintro ⟨f,hf⟩
    rcases (good_iff h2 f).mp hf with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr v,rfl⟩

theorem good_sum (h2 : (2:F) ≠ 0) (a : (Node → Atom F) → ℝ) :
    ∑ f : {f : Node → Atom F // Good f}, a f.val =
    (∑ u : Live F, a (liveMap u)) + ∑ v : Fold F, a (foldMap v) := by
  rw [← (Equiv.ofBijective _ (assemble_bijective h2)).sum_comp (fun f => a f.val),
    Fintype.sum_sum_type]
  rfl

omit [Field F] in
theorem counts :
    Fintype.card (Live F) = Fintype.card (Fold F) * Fintype.card F := by
  simp only [Live,Fold,Fintype.card_prod,mul_assoc]

def Large (F : Type) [Fintype F] := (2:ℝ)^24 * 16^24 < Fintype.card F

theorem dominance (h2 : (2:F) ≠ 0) (hl : Large F) (hρ : 0 ≤ ρ) :
    ∑ f : {f : Node → Atom F // Good f}, leading P ρ f.val < 0 := by
  rw [good_sum h2 (leading P ρ)]
  have hm := repetitions_pos (F := F)
  have hn : 0 < (Fintype.card (Fold F) : ℝ) := by positivity
  have hf (v : Fold F) : leading P ρ (foldMap v) ≤ 2^24 * repetitions F :=
    (le_abs_self _).trans (good_bound P ρ hρ (fold_good v))
  refine (add_le_add le_rfl (sum_le_sum (fun v _ => hf v))).trans_lt ?_
  simp only [live_exact, sum_const,card_univ,nsmul_eq_mul,counts,Nat.cast_mul]
  have he : (Fintype.card F : ℝ) / 16^24 > 2^24 :=
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 16^24)).mpr hl
  calc
    _ = (Fintype.card (Fold F) : ℝ) * repetitions F *
        (2^24 - (Fintype.card F : ℝ) / 16^24) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hn hm) (sub_neg.mpr he)

theorem auxiliary_field : ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p),
    (2 : ZMod p) ≠ 0 ∧ Large (ZMod p) := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (2^24 * 16^24 + 1)
  letI : Fact (Nat.Prime p) := ⟨hq⟩
  refine ⟨p,inferInstance,?_,?_⟩
  · rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · unfold Large
    rw [ZMod.card]
    exact_mod_cast (show 2^24 * 16^24 < p by omega)

end
end HG.KNRS.Tetra
