import Projects.HG.KNRS.DualFrame

/-! # Section 5.5: exact number of symmetric forms of rank one -/

namespace HG.KNRS.Tetra.Four
open Module LinearMap
open scoped Classical
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- One evaluation point per row space, common to all its nonzero generators. -/
def anchor (S : Submodule K (Dual K V)) : V :=
  if h : ∃ z, ∃ f ∈ S, f z ≠ 0 then h.choose else 0

theorem anchor_spec (f : Dual K V) (hf : f ≠ 0) :
    f (anchor (Submodule.span K {f})) ≠ 0 := by
  have h : ∃ z, ∃ g ∈ Submodule.span K {f}, g z ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext fun x => hn x f (Submodule.subset_span rfl))
  rw [anchor,dif_pos h]
  obtain ⟨g,hg,hz⟩ := h.choose_spec
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hg
  intro he
  exact hz (by simp [he])

def unitForm (f : Dual K V) := rankOne f (f (anchor (Submodule.span K {f})))⁻¹

theorem unit_row (f : Dual K V) (hf : f ≠ 0) :
    (unitForm f).val (anchor (Submodule.span K {f})) = f := by
  rw [unitForm,rankOne_row,inv_mul_cancel₀ (anchor_spec f hf),one_smul]

theorem unit_range (f : Dual K V) (hf : f ≠ 0) :
    LinearMap.range (unitForm f).val = Submodule.span K {f} := by
  refine le_antisymm (rankOne_support _ _) (Submodule.span_le.mpr ?_)
  intro g hg
  rw [show g = f from hg]
  exact ⟨_,unit_row f hf⟩

theorem unit_rank (f : Dual K V) (hf : f ≠ 0) : rk (unitForm f) = 1 := by
  rw [rk,unit_range _ hf,finrank_span_singleton hf]

variable [FiniteDimensional K V]

theorem row_span {B : Sym K V} (h : rk B = 1) (z : V) (hz : B.val z ≠ 0) :
    LinearMap.range B.val = Submodule.span K {B.val z} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ (rfl : _ = B.val z); exact ⟨z,rfl⟩)
  · rw [finrank_span_singleton hz]
    exact h.le

theorem anchor_nonzero {B : Sym K V} (h : rk B = 1) :
    B.val (anchor (LinearMap.range B.val)) ≠ 0 := by
  have hn : ∃ z, B.val z ≠ 0 := by
    by_contra! hf
    have ha : B = 0 := Subtype.ext (LinearMap.ext hf)
    exact zero_ne_one (((rk_zero_iff B).mpr ha).symm.trans h)
  obtain ⟨z,hz⟩ := hn
  rw [row_span h _ hz]
  intro he
  apply anchor_spec _ hz
  exact (show B.val z (anchor (Submodule.span K {B.val z})) =
    B.val (anchor (Submodule.span K {B.val z})) z from
    (symmetric B).eq z _).trans (DFunLike.congr_fun he z)

theorem unit_surj {B : Sym K V} (h : rk B = 1) :
    unitForm (B.val (anchor (LinearMap.range B.val))) = B := by
  let z := anchor (LinearMap.range B.val)
  have hz : B.val z ≠ 0 := anchor_nonzero h
  have he := row_span h _ hz
  have hd := anchor_spec _ hz
  rw [← he] at hd
  apply sym_ext
  intro x y
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (show B.val x ∈ Submodule.span K {B.val z} by rw [← he]; exact ⟨x,rfl⟩)
  change (unitForm (B.val z)).val x y = B.val x y
  rw [unitForm,rankOne_apply,← he]
  change (B.val z z)⁻¹ * (B.val z x * B.val z y) = B.val x y
  change B.val z z ≠ 0 at hd
  rw [show B.val z x = B.val x z from (symmetric B).eq z x,← ht]
  simp only [smul_apply,smul_eq_mul]
  field_simp

theorem rank_one_count [Fintype K] [Fintype V] :
    Nat.card {B : Sym K V // rk B = 1} = Fintype.card K ^ finrank K V - 1 := by
  let e : {f : Dual K V // f ≠ 0} ≃ {B : Sym K V // rk B = 1} :=
    { toFun := fun f => ⟨unitForm f.val,unit_rank _ f.property⟩
      invFun := fun B => ⟨_,anchor_nonzero B.property⟩
      left_inv := fun f => Subtype.ext (by
        change (unitForm f.val).val (anchor (LinearMap.range (unitForm f.val).val)) = f.val
        rw [unit_range _ f.property,unit_row _ f.property])
      right_inv := fun B => Subtype.ext (unit_surj B.property) }
  letI : Fintype (Dual K V) := AtRad.dualEnum
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    Module.card_eq_pow_finrank (K := K) (V := Dual K V),Subspace.dual_finrank_eq]
  simp

end
end HG.KNRS.Tetra.Four
