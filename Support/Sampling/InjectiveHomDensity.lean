import Support.Sampling.FiniteGraphProfiles
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Logic.Equiv.Embedding

/-! # Injective densities and the vanishing repeated-vertex error -/

open Filter
open scoped BigOperators Classical Topology

namespace KNRSCounts

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

def embeddingsEquivInjective : (U ↪ V) ≃ {f : U → V // Function.Injective f} where
  toFun f := ⟨f, f.injective⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All repeated-vertex assignments account for exactly the missing injections. -/
theorem sum_assignment_sub_embedding_bounds (a : (U → V) → ℝ)
    (ha0 : ∀ f, 0 ≤ a f) (ha1 : ∀ f, a f ≤ 1) :
    0 ≤ (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ∧
      (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ≤
        (Fintype.card (U → V) : ℝ) - Fintype.card (U ↪ V) := by
  have he := (embeddingsEquivInjective (U := U) (V := V)).sum_comp
    (fun f => a f.1)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f) a
  rw [← he] at hs
  change (∑ f : U ↪ V, a f) + (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) = ∑ f : U → V, a f at hs
  have h0 : 0 ≤ ∑ f : {f : U → V // ¬Function.Injective f}, a f.1 :=
    Finset.sum_nonneg (fun f _ => ha0 f.1)
  have h1 : (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) ≤
      Fintype.card {f : U → V // ¬Function.Injective f} := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)
  have hc := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f)
    (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
  rw [← Fintype.card_congr (embeddingsEquivInjective (U := U) (V := V))] at hc
  constructor <;> linarith

def embeddingFraction (U V : Type*) [Fintype U] [Fintype V] : ℝ :=
  (Fintype.card (U ↪ V) : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U

def injectiveHomDensity (H : SimpleGraph U) (G : SimpleGraph V) : ℝ :=
  (∑ f : U ↪ V, if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then 1 else 0) /
    (Fintype.card V : ℝ) ^ Fintype.card U

theorem embeddingFraction_nonneg : 0 ≤ embeddingFraction U V := by
  unfold embeddingFraction
  positivity

theorem embeddingFraction_le_one [Nonempty V] : embeddingFraction U V ≤ 1 := by
  have hc : Fintype.card (U ↪ V) ≤ Fintype.card (U → V) :=
    Fintype.card_le_of_injective (fun f : U ↪ V => (f : U → V)) DFunLike.coe_injective
  rw [embeddingFraction, div_le_one (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  simpa only [Fintype.card_fun, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hc

/-- Uniformly for every finite simple host, noninjective maps have vanishing weight. -/
theorem homDensity_sub_injective_bounds (H : SimpleGraph U) (G : SimpleGraph V) [Nonempty V] :
    0 ≤ homDensity H G - injectiveHomDensity H G ∧
      homDensity H G - injectiveHomDensity H G ≤ 1 - embeddingFraction U V := by
  have hb := sum_assignment_sub_embedding_bounds
    (fun f : U → V => if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then (1 : ℝ) else 0)
    (fun f => by dsimp only; split_ifs <;> norm_num) (fun f => by dsimp only; split_ifs <;> norm_num)
  have hd : 0 < (Fintype.card V : ℝ) ^ Fintype.card U :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  simp only [homDensity, Nat.card_eq_fintype_card, homCount_eq_sum, injectiveHomDensity,
    embeddingFraction, ← sub_div]
  constructor
  · exact div_nonneg hb.1 hd.le
  · conv_rhs => rw [← div_self hd.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [Fintype.card_fun, Nat.cast_pow] using hb.2

/-- The exact injection fraction tends to one, including the empty source. -/
theorem tendsto_embeddingFraction (U : Type*) [Fintype U] :
    Tendsto (fun n : ℕ => embeddingFraction U (Fin (n + 1))) atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ Fintype.card U) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp
    (isEquivalent_descFactorial (Fintype.card U))
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  simpa only [embeddingFraction, Fintype.card_embedding_eq, Fintype.card_fin] using hs

#print axioms homDensity_sub_injective_bounds
#print axioms tendsto_embeddingFraction

end

end KNRSCounts
