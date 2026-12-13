import Projects.HG.KNRS.Frames

/-! # Grassmann interval bound with leading constant one -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]


def margin (q : ℕ) : ℝ := 1 - (q : ℝ)⁻¹

theorem margin_pos {q : ℕ} (hq : 1 < q) : 0 < margin q := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))

theorem margin_le (q : ℕ) : margin q ≤ 1 :=
  sub_le_self _ (by positivity)

theorem frame_lower {q k n : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    (q : ℝ)^(n*k) * margin q ^ k ≤ (↑(∏ i : Fin k, (q^n - q^i.val) : ℕ) : ℝ) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hi (i : Fin k) : q ^ (i.val + 1) ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk)
  have hj (i : Fin k) : q ^ i.val ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk).le
  rw [Nat.cast_prod, pow_mul,← mul_pow]
  have h : ((q:ℝ)^n * margin q)^k = ∏ _i : Fin k, ((q:ℝ)^n * margin q) := by simp
  rw [h]
  refine prod_le_prod (fun _ _ => mul_nonneg (by positivity) (margin_pos hq).le) ?_
  intro i _
  rw [Nat.cast_sub (hj i),Nat.cast_pow,Nat.cast_pow,margin,mul_sub,mul_one]
  apply sub_le_sub_left
  rw [← div_eq_mul_inv,le_div_iff₀ hq0,← pow_succ]
  exact_mod_cast hi i

theorem frame_count_lower [Finite V] [Fintype K] {k : ℕ} (hk : k ≤ finrank K V) :
    (Fintype.card K : ℝ) ^ (finrank K V*k) * margin (Fintype.card K)^k ≤
      (Nat.card (Frame K V k) : ℝ) := by
  unfold Frame
  rw [card_linearIndependent hk]
  exact frame_lower Fintype.one_lt_card hk

theorem interval_count [Finite V] [Fintype K] {ι : Type} [Finite ι]
    {S : ι → Submodule K V} {A B : Submodule K V} (hs : Function.Injective S)
    (ha : ∀ i, A ≤ S i) (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    (Nat.card ι : ℝ) * margin (Fintype.card K)^(s - finrank K A) ≤
      (Fintype.card K : ℝ)^((s-finrank K A)*(finrank K B-s)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr h =>
    obtain ⟨j⟩ := h
    have h1 : finrank K A ≤ s := (Submodule.finrank_mono (ha j)).trans_eq (hk j)
    have h2 : s ≤ finrank K B := (hk j).symm.trans_le (Submodule.finrank_mono (hb j))
    let k := s - finrank K A
    have hu := interval_pack hs ha hb ((ha j).trans (hb j)) (k := k)
      (fun i => (hk i).trans (Nat.add_sub_of_le h1).symm)
    have he : (finrank K B - finrank K A)*k = k*(finrank K B-s) + k*k := by
      rw [show finrank K B - finrank K A = (finrank K B-s)+k by unfold k; omega,
        add_mul, mul_comm (finrank K B-s)]
    rw [he,pow_add] at hu
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card K : ℝ)^(k*k))
    calc
      _ = (Nat.card ι : ℝ) * ((Fintype.card K : ℝ)^(k*k) * margin (Fintype.card K)^k) := by
        rw [mul_assoc, mul_comm (margin _ ^ _)]
      _ ≤ (Nat.card ι : ℝ) * (frameNumber (Fintype.card K) k : ℝ) :=
        mul_le_mul_of_nonneg_left (frame_lower Fintype.one_lt_card le_rfl) (by positivity)
      _ ≤ _ := by exact_mod_cast hu

end
end HG.KNRS.Tetra
