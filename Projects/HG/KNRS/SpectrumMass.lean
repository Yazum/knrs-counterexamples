import Projects.HG.KNRS.DimensionLimits

/-! # Summing the long-path spectral envelope over symmetric forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Filter Topology

def excessMass (D q : ℕ) : ℝ := D * ((q:ℝ)⁻¹ / margin q ^ D)

theorem excessMass_limit {ι : Type} {f : Filter ι} {q : ι → ℕ} (D : ℕ)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) :
    Tendsto (fun i => excessMass D (q i)) f (𝓝 0) := by
  have hm := (margin_limit hq).pow D
  rw [one_pow] at hm
  simpa only [excessMass,Function.comp_def,zero_div,mul_zero] using
    ((tendsto_inv_atTop_zero.comp hq).div hm one_ne_zero).const_mul (D:ℝ)

variable [Fintype K] [Fintype V]
local notation "D" => finrank K V
local notation "q" => Fintype.card K

theorem one_rank_bound {k r : ℕ} (hk : k ≤ D) (hpos : 0 < k) (hr : D < r) :
    (Nat.card {B : Sym K V // rk B = k} : ℝ) * ((q:ℝ)⁻¹)^(r*k) ≤
    (q:ℝ)⁻¹ / margin q ^ D := by
  have hm : 0 < margin q := margin_pos Fintype.one_lt_card
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Fintype.one_lt_card.le
  have hb : margin q ^ D ≤ margin q ^ (D-k) :=
    pow_le_pow_of_le_one hm.le (margin_le _) (Nat.sub_le _ _)
  have ha : D*k+1 ≤ r*k := by
    have hh := Nat.mul_le_mul_right k hr
    rw [Nat.succ_mul] at hh
    omega
  rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    ← one_div,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg _)).trans (rank_count hk)) (Nat.cast_nonneg _)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hq ha

theorem spectrum_mass {r : ℕ} (hr : D < r) :
    ∑ B : Sym K V, ((q:ℝ)⁻¹)^(r*rk B) ≤ 1 + excessMass D q := by
  let w (k : ℕ) := (Nat.card {B : Sym K V // rk B = k} : ℝ) * ((q:ℝ)⁻¹)^(r*k)
  have he (k : ℕ) : w k = ∑ B : Sym K V, if rk B = k then ((q:ℝ)⁻¹)^(r*k) else 0 := by
    unfold w
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he0 : w 0 = 1 := by simp [he]
  have hs : ∑ B : Sym K V, ((q:ℝ)⁻¹)^(r*rk B) = ∑ k ∈ range (D+1), w k := by
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    have hk : rk B < D+1 := by have := rk_nullity B; omega
    simp only [sum_ite_eq,mem_range,if_pos hk]
  rw [hs,sum_range_succ',he0,add_comm,excessMass]
  apply add_le_add_right
  refine (sum_le_sum (fun k hk => one_rank_bound (K := K) (V := V)
    (k := k+1) (mem_range.mp hk) (by omega) hr)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

end
end HG.KNRS.Tetra
