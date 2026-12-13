import Projects.HG.KNRS.Subdivision
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-! # Flatten two successive path replacements by Euclidean division -/

namespace HG.KNRS.Ends
open SimpleGraph
variable {V E : Type} (A : Ends V E) (r d t : E → ℕ)

def repeatOn (s : Part r) := d s.1
abbrev Twice := Vert (Vert V r) (repeatOn r d)

def keep : Vert V r → Vert V t
  | .inl v => .inl v
  | .inr ⟨e,i⟩ => A.walkAt t e ((i.val+1)*(d e+1))

def flatten : Twice (V := V) r d → Vert V t
  | .inl x => A.keep r d t x
  | .inr ⟨⟨e,i⟩,j⟩ => A.walkAt t e (i.val*(d e+1)+(j.val+1))

def ProductLengths := ∀ e, t e+1 = (r e+1)*(d e+1)

variable {r d t}

theorem keep_at (ht : ProductLengths r d t) (e : E) (j : ℕ) (hj : j ≤ r e+1) :
    A.keep r d t (A.walkAt r e j) = A.walkAt t e (j*(d e+1)) := by
  rcases j with _|j
  · rw [at_zero,zero_mul,at_zero]; rfl
  rcases hj.eq_or_lt with hj|hj
  · rw [hj,at_last,← ht,at_last]; rfl
  · rw [show A.walkAt r e (j+1) = fresh r e ⟨j,by omega⟩ from
      A.at_fresh r e ⟨j,by omega⟩]
    rfl

theorem flatten_at (ht : ProductLengths r d t) (e : E) (i : Fin (r e+1))
    (j : ℕ) (hj : j ≤ d e+1) :
    A.flatten r d t ((A.split r).walkAt (repeatOn r d) ⟨e,i⟩ j) =
      A.walkAt t e (i.val*(d e+1)+j) := by
  rcases j with _|j
  · rw [at_zero,add_zero]
    change A.keep r d t ((A.split r).a ⟨e,i⟩) = _
    rw [← at_left,keep_at A ht e _ i.isLt.le]
  rcases hj.eq_or_lt with hj|hj
  · rw [hj,show d e+1 = repeatOn r d ⟨e,i⟩ + 1 from rfl,at_last]
    change A.keep r d t ((A.split r).b ⟨e,i⟩) = A.walkAt t e (i.val*(d e+1)+(d e+1))
    rw [← at_right,keep_at A ht e _ i.isLt, Nat.succ_mul]
  · let u : Fin (repeatOn r d ⟨e,i⟩) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    rw [show (A.split r).walkAt (repeatOn r d) ⟨e,i⟩ (j+1) = fresh (repeatOn r d) ⟨e,i⟩ u
      from (A.split r).at_fresh _ _ u]
    rfl

theorem flatten_pair (ht : ProductLengths r d t) (e : E) (i : Fin (r e+1)) (j : Fin (d e+1))
    (k : Fin (t e+1)) (hk : i.val*(d e+1)+j.val = k.val) :
    Sym2.map (A.flatten r d t) (((A.split r).split (repeatOn r d)).pair ⟨⟨e,i⟩,j⟩) =
      (A.split t).pair ⟨e,k⟩ := by
  rw [pair,pair,Sym2.map_mk,← at_left,← at_right,← at_left,← at_right,
    flatten_at A ht e i _ j.isLt.le,flatten_at A ht e i _ j.isLt,Nat.add_succ _ j.val,hk]

theorem pack (ht : ProductLengths r d t) (e : E) (i : Fin (r e+1)) (j : Fin (d e+1)) :
    i.val*(d e+1)+j.val < t e+1 := by
  rw [ht]
  calc
    _ < (i.val+1)*(d e+1) := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

theorem unpack (ht : ProductLengths r d t) (e : E) (k : Fin (t e+1)) :
    ∃ (i : Fin (r e+1)) (j : Fin (d e+1)), i.val*(d e+1)+j.val = k.val := by
  have hi := k.isLt.trans_eq (ht e)
  refine ⟨⟨k.val/(d e+1),(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hi⟩,
    ⟨k.val%(d e+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,?_⟩
  dsimp only
  rw [mul_comm, Nat.div_add_mod]

theorem flatten_surj (ht : ProductLengths r d t) :
    Function.Surjective (A.flatten r d t) := by
  rintro (v|⟨e,j⟩)
  · exact ⟨.inl (.inl v),rfl⟩
  obtain ⟨i,k,hk⟩ := unpack ht e ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  refine ⟨(A.split r).walkAt (repeatOn r d) ⟨e,i⟩ k.val,?_⟩
  rw [flatten_at A ht e i _ k.isLt.le,hk]
  exact A.at_fresh t e j

theorem twice_card [Fintype V] [Fintype E] (ht : ProductLengths r d t) :
    Fintype.card (Twice (V := V) r d) = Fintype.card (Vert V t) := by
  simp only [Twice,Vert,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  rw [add_assoc, Fintype.sum_sigma (f := repeatOn r d), ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [repeatOn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have he := ht e
  rw [Nat.mul_succ] at he
  omega

end HG.KNRS.Ends
