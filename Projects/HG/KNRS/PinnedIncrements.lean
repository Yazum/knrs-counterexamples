import Projects.HG.KNRS.Increments
import Projects.HG.KNRS.DualFlow

/-! # The independent increments are uniquely determined by the pinned tuple -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def pin (A : Corner → Sym K V) : Potentials (Sym K V) :=
  (A 1-A 0,A 2-A 0,A 3-A 0)

theorem potential_pin (A : Corner → Sym K V) (i : Corner) :
    potential (pin A) i = A i-A 0 := by
  fin_cases i <;> simp [potential,pin]

theorem pin_diff {A B : Corner → Sym K V} (he : pin A = pin B) (i j : Corner) :
    A i-A j = B i-B j := by
  have h : ∀ i, A i-A 0 = B i-B 0 := fun i => by rw [← potential_pin,he,potential_pin]
  rw [← sub_sub_sub_cancel_right (A i) (A j) (A 0),h,h,sub_sub_sub_cancel_right]

variable [FiniteDimensional K V] {w w' : Draw K V} {r : Radii}

omit [FiniteDimensional K V] in
theorem avoid (i j k : Corner) (hi : i ≠ k) (hj : j ≠ k)
    {z : V} (hz : ∀ l, w.1.val l z = if l = k then 1 else 0)
    {f : Dual K V} (h : f ∈ line w i ⊔ line w j) : f z = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz,hi,hj]

theorem triangle_zero {f : Dual K V}
    (h01 : f ∈ line w 0 ⊔ line w 1) (h02 : f ∈ line w 0 ⊔ line w 2)
    (h12 : f ∈ line w 1 ⊔ line w 2) : f = 0 := by
  obtain ⟨z,hz⟩ := dual_rows w.1
  have h0 := avoid 1 2 0 (by decide) (by decide) (fun i => hz i 0) h12
  have h1 := avoid 0 2 1 (by decide) (by decide) (fun i => hz i 1) h02
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h01
  obtain ⟨m,rfl⟩ := row_mem w _ _ ha
  obtain ⟨n,rfl⟩ := row_mem w _ _ hb
  simp [hz] at h0 h1
  rw [h0,h1,zero_smul,zero_smul,zero_add]

theorem pin_chip_injective (he : pin (chip w r) = pin (chip w' r)) :
    chip w r = chip w' r := by
  let D := chip w r 0 - chip w' r 0
  have hd (i : Corner) : D = chip w r i - chip w' r i := by
    unfold D
    have hi := pin_diff he i 0
    calc
      _ = chip w r i - chip w' r i - ((chip w r i - chip w r 0) -
          (chip w' r i - chip w' r 0)) := by abel
      _ = _ := by rw [hi,sub_self,sub_zero]
  have hf (x : V) (i j : Corner) (hij : i ≠ j) : D.val x ∈ line w i ⊔ line w j := by
    have h : rows (chip w r i - chip w r j) ≤ line w i ⊔ line w j := by
      rw [rows_diff w r hij]
      exact sup_le_sup (chip_in w r i) (chip_in w r j)
    have hh : rows (chip w' r i) ≤ line w i ⊔ line w j := by
      rw [pin_diff he i j] at h
      exact (chip_left w' r hij).trans h
    rw [hd i]
    exact Submodule.sub_mem _
      ((chip_in w r i).trans le_sup_left (show (chip w r i).val x ∈ rows (chip w r i) from ⟨x,rfl⟩))
      (hh (show (chip w' r i).val x ∈ rows (chip w' r i) from ⟨x,rfl⟩))
  have h0 : D = 0 := by
    apply Subtype.ext
    exact LinearMap.ext fun x => triangle_zero (hf x 0 1 (by decide))
      (hf x 0 2 (by decide)) (hf x 1 2 (by decide))
  funext i
  exact sub_eq_zero.mp ((hd i).symm.trans h0)

end Four
end
end HG.KNRS.Tetra
