import Projects.HG.KNRS.DualFrame

/-! # Independent rank-one contributions with optional zero radii -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Draw (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  RowFrame K V × (Fin 4 → Kˣ)
abbrev Radii := Fin 4 → Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
def mass (r : Radii) := ∑ i, bit (r i)

def chip (w : Draw K V) (r : Radii) (i : Fin 4) : Sym K V :=
  rankOne (w.1.val i) (if r i then (w.2 i : K) else 0)

abbrev line (w : Draw K V) (i : Fin 4) := Submodule.span K {w.1.val i}
abbrev rows (B : Sym K V) := LinearMap.range B.val

variable (w : Draw K V) (r : Radii)

theorem chip_in (i : Fin 4) : rows (chip w r i) ≤ line w i :=
  rankOne_support _ _

theorem row_mem (i : Fin 4) (f : Dual K V) (h : f ∈ line w i) :
    ∃ a : K, a • w.1.val i = f := Submodule.mem_span_singleton.mp h

variable [FiniteDimensional K V]

theorem chip_rank (i : Fin 4) : rk (chip w r i) = bit (r i) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  by_cases hi : r i = true
  · have hr : rows (chip w r i) = line w i := by
      refine le_antisymm (chip_in _ _ _) (Submodule.span_le.mpr ?_)
      rintro f (rfl : f = w.1.val i)
      refine ⟨(↑(w.2 i) : K)⁻¹ • z i,?_⟩
      rw [chip,rankOne_row,map_smul,hz,if_pos hi,if_pos rfl,smul_eq_mul,mul_one,
        mul_inv_cancel₀ (w.2 i).ne_zero,one_smul]
    rw [bit,if_pos hi]
    have he := congrArg (fun W : Submodule K (Dual K V) => finrank K W) hr
    exact he.trans (finrank_span_singleton (w.1.property.ne_zero i))
  · rw [chip,if_neg hi,rankOne_vanish,bit,if_neg hi]
    exact (rk_zero_iff _).mpr rfl

theorem chip_left {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i) ≤ rows (chip w r i - chip w r j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rintro _ ⟨x,rfl⟩
  refine ⟨w.1.val i x • z i,?_⟩
  change (chip w r i).val _ - (chip w r j).val _ = (chip w r i).val x
  simp [chip,rankOne_row,hz,hij.symm,smul_smul,mul_comm (w.1.val i x)]

theorem rows_diff {i j : Fin 4} (hij : i ≠ j) :
    rows (chip w r i - chip w r j) = rows (chip w r i) ⊔ rows (chip w r j) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show (chip w r i).val x ∈
      rows (chip w r i) from ⟨x,rfl⟩)) (Submodule.mem_sup_right (show (chip w r j).val x ∈
        rows (chip w r j) from ⟨x,rfl⟩))
  refine sup_le (chip_left w r hij) ?_
  rw [← neg_sub]
  change _ ≤ LinearMap.range (-(chip w r j-chip w r i).val)
  rw [LinearMap.range_neg]
  exact chip_left w r hij.symm

theorem line_disjoint {i j : Fin 4} (hij : i ≠ j) : Disjoint (line w i) (line w j) := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  rw [Submodule.disjoint_def]
  intro f hi hj
  obtain ⟨a,rfl⟩ := row_mem w _ _ hi
  obtain ⟨b,he⟩ := row_mem w _ _ hj
  have hh := DFunLike.congr_fun he (z i)
  simp [hz,hij.symm] at hh
  rw [← hh,zero_smul]

theorem rank_diff {i j : Fin 4} (hij : i ≠ j) :
    rk (chip w r i - chip w r j) = bit (r i) + bit (r j) := by
  have hd := (line_disjoint w hij).mono (chip_in w r i) (chip_in w r j)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rows (chip w r i)) (rows (chip w r j))
  rw [hd.eq_bot,finrank_bot,add_zero,← rows_diff w r hij] at he
  rw [← chip_rank w r i,← chip_rank w r j]
  exact he

end Four
end
end HG.KNRS.Tetra
