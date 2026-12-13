import Projects.HG.KNRS.FourPoint
import Projects.HG.KNRS.HalfSpectrum

/-! # Grouping the 24 steps by the six paths of lengths 3, 4 and 5 -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Four

def proportions : Weights :=
  ⟨3/12,4/12,5/12,by norm_num,by norm_num,by norm_num,by norm_num⟩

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

theorem path_price (n : ℕ) (k : Distances) :
    proportions.exponent (24*(n+1)) k = ((∑ s : Step, 2*(n+1)*k s.1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Weights.exponent]
  simp only [Link,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty]
  change (↑(24*(n+1) : ℕ) : ℝ) *
    (3/12*((k 0:ℝ)+k 1) + 4/12*((k 2:ℝ)+k 3) + 5/12*((k 4:ℝ)+k 5)) =
      ((3*(2*(n+1)*k 0)+(3*(2*(n+1)*k 1)+(4*(2*(n+1)*k 2)+
        (4*(2*(n+1)*k 3)+(5*(2*(n+1)*k 4)+(5*(2*(n+1)*k 5)+0))))) : ℕ) : ℝ)
  push_cast
  ring

theorem Phase.test_four [Fintype K] [Fintype V] (φ : Phase K) (n : ℕ)
    (hd : finrank K V = 24*(n+1)) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w = rankSum K V proportions (pathMarker w) := by
  rw [φ.test_rank,rankSum,hd]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,path_price,Real.rpow_natCast,inv_pow,
    div_eq_mul_inv,← path_rank]
  rfl

end
end HG.KNRS.Tetra
