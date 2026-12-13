import Projects.HG.KNRS.FamilyTest
import Projects.HG.KNRS.OddFields

/-! # Proposition 4.2 for all strict triangle weights coming from lengths -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open Four Module Filter Topology
open scoped Classical
noncomputable section

def ambient (n : ℕ) := 2*(n+1)*girthParam

theorem ambient_ge (n : ℕ) : n ≤ ambient n := by
  have h := Nat.le_mul_of_pos_right (2*(n+1)) param_pos
  unfold ambient
  omega

def proportions (h : Admissible) : Weights := by
  have hp : 0 < (girthParam : ℝ) := Nat.cast_pos.mpr param_pos
  have hs (i : Hue) : 2 * ((L.len i : ℝ)/girthParam) < 1 := by
    rw [← mul_div_assoc,div_lt_one hp]
    exact_mod_cast h.short i
  refine ⟨(L.len 0 : ℝ)/girthParam, (L.len 1 : ℝ)/girthParam,
    (L.len 2 : ℝ)/girthParam, ?_,hs 0,hs 1,hs 2⟩
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
  exact div_self hp.ne'

def facial (w : Step → PairState) (v : Corner) :=
  ∏ s : Step, if s.1 ∈ boundary v then pairSignal (w s) else 1
def faceProduct (w : Step → PairState) := ∏ v : Corner, (1 + facial w v)

def pathMarker (w : Step → PairState) (e : Link) : ℝ :=
  ∏ j : Fin (length e), pairSignal (w ⟨e,j⟩)

theorem path_boundary (w : Step → PairState) (v : Corner) :
    ∏ e ∈ boundary v, pathMarker w e = facial w v := by
  rw [facial,Fintype.prod_sigma,← show univ.filter (· ∈ boundary v) = boundary v by ext; simp,prod_filter]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ boundary v <;> simp [he,pathMarker]

theorem path_rank (w : Step → PairState) (k : Distances) :
    ∏ s : Step, pairSignal (w s) ^ k s.1 = monomial (pathMarker w) k := by
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun e _ => prod_pow univ (k e) (fun j => pairSignal (w ⟨e,j⟩))

theorem path_price (h : Admissible) (n : ℕ) (k : Distances) :
    (proportions h).exponent (ambient n) k =
      ((∑ s : Step, 2*(n+1)*k s.1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,length_eq]
  rw [Weights.exponent]
  simp only [Link,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty]
  change (↑(2*(n+1)*girthParam : ℕ) : ℝ) *
    ((L.len 0:ℝ)/girthParam*((k 0:ℝ)+k 1) + (L.len 1:ℝ)/girthParam*((k 2:ℝ)+k 3) +
      (L.len 2:ℝ)/girthParam*((k 4:ℝ)+k 5)) =
      ((L.len 0*(2*(n+1)*k 0)+(L.len 0*(2*(n+1)*k 1)+(L.len 1*(2*(n+1)*k 2)+
        (L.len 1*(2*(n+1)*k 3)+(L.len 2*(2*(n+1)*k 4)+(L.len 2*(2*(n+1)*k 5)+0)))))
        : ℕ) : ℝ)
  push_cast
  have hp : 0 < (girthParam : ℝ) := Nat.cast_pos.mpr param_pos
  field_simp
  ring

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]

theorem test_four (h : Admissible) (φ : Phase K) (n : ℕ)
    (hd : finrank K V = ambient n) (w : Step → PairState) :
    test (walkHalf (φ.law (V := V) n)) w = rankSum K V (proportions h) (pathMarker w) := by
  rw [test_rank,rankSum,hd]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,path_price,Real.rpow_natCast,inv_pow,
    div_eq_mul_inv,← path_rank]
  rfl

open OddFields

def familyHalf (n i : ℕ) : Half (Points (ambient n) i) :=
  walkHalf ((phase i).law (V := SpaceAt (ambient n) i) n)

theorem layer_limit (h : Admissible) {n : ℕ} (h4 : 4 ≤ ambient n)
    (hn : (proportions h).threshold < (ambient n : ℝ)) (w : Step → PairState) :
    Tendsto (fun i => test (familyHalf n i) w) atTop (𝓝 (faceProduct w)) := by
  have ht := Four.four_point FieldAt (SpaceAt (ambient n)) (dim _) h4 hn grows (pathMarker w)
  simp_rw [path_boundary] at ht
  simp_rw [familyHalf,test_four h _ n (dim _ _) w]
  exact ht

theorem some_layer (h : Admissible) :
    ∃ n : ℕ, ∀ w, Tendsto (fun i => test (familyHalf n i) w) atTop (𝓝 (faceProduct w)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (proportions h).threshold
  have hu := ambient_ge (n+4)
  exact ⟨n+4,layer_limit h (by omega) (hn.trans_le (Nat.cast_le.mpr (by omega)))⟩

end
end HG.KNRS.Tetra.Family
