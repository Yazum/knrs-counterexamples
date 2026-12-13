import Projects.HG.KNRS.Signs
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset

/-! # Incidences in the self-dual tetrahedron -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff

def sideA (e : Link) := tail (dual e)
def sideB (e : Link) := head (dual e)

abbrev Mask := Finset Link
abbrev Pattern := Corner → Mask

def boundary : Corner → Mask := ![{1,3,5},{1,2,4},{0,3,4},{0,2,5}]
def cover (e : Link) := boundary (sideA e) ∪ boundary (sideB e)
def fringe (e : Link) := (cover e).erase e
def mask (e : Link) (b : Bool) := if b then fringe e else cover e

theorem boundary_def : ∀ v e, e ∈ boundary v ↔ v ≠ tail e ∧ v ≠ head e := by
  decide +kernel
theorem sides : ∀ v e, e ∈ boundary v ↔ v = sideA e ∨ v = sideB e := by decide +kernel
theorem paired : ∀ a b : Corner, a ≠ b → ∃ e : Link,
    (sideA e = a ∧ sideB e = b) ∨ (sideA e = b ∧ sideB e = a) := by decide +kernel

theorem crosses : ∀ e, boundary (sideA e) ∩ boundary (sideB e) = {e} := by decide +kernel
theorem fringe_eq : ∀ e, boundary (sideA e) ∆ boundary (sideB e) = fringe e := by decide +kernel
theorem in_cover : ∀ e, e ∈ cover e := by decide +kernel
theorem fringe_nonempty : ∀ e, fringe e ≠ ∅ := by decide +kernel
theorem boundary_nonempty : ∀ v, boundary v ≠ ∅ := by decide +kernel
theorem mask_le (e : Link) (b : Bool) : mask e b ⊆ cover e := by
  cases b
  · exact Subset.rfl
  · exact erase_subset _ _

def target (b : Corner) (v : Corner) := boundary (translate b v)

theorem moved_sides : ∀ b e,
    (translate b (sideA e) = sideA (move b e) ∧ translate b (sideB e) = sideB (move b e)) ∨
    (translate b (sideA e) = sideB (move b e) ∧ translate b (sideB e) = sideA (move b e)) := by
  decide +kernel

theorem moved_boundary : ∀ b v e, move b e ∈ target b v ↔ e ∈ boundary v := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem intersections : ∀ b v γ,
    (∀ e, e ∈ boundary v → γ ∈ cover (move b e)) → γ ∈ target b v := by decide +kernel

theorem common_coordinate (b : Corner) (e : Link) :
    target b (sideA e) ∩ target b (sideB e) = {move b e} := by
  unfold target
  rcases moved_sides b e with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k,crosses]
  · rw [h,k,inter_comm,crosses]

def Fits (b : Corner) (β : Pattern) : Prop :=
  ∀ e, β (sideA e) ∪ β (sideB e) ⊆ cover (move b e)
def Linked (β : Pattern) : Prop :=
  ∀ e, Disjoint (β (sideA e)) (β (sideB e)) → β (sideA e) = ∅ ∧ β (sideB e) = ∅

theorem Fits.sub {b : Corner} {β : Pattern} (h : Fits b β) (v : Corner) :
    β v ⊆ target b v := by
  intro γ hγ
  apply intersections
  intro e he
  apply h e
  rcases (sides v e).mp he with rfl|rfl
  · exact mem_union_left _ hγ
  · exact mem_union_right _ hγ

theorem Linked.all {β : Pattern} (h : Linked β) (hne : β ≠ fun _ => ∅) (v : Corner) :
    (β v).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro hv
  apply hne
  funext w
  by_cases hw : v = w
  · exact hw ▸ hv
  obtain ⟨e,he⟩ := paired v w hw
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← hb]
    exact (h e (by rw [ha,hv]; exact disjoint_empty_left _)).2
  · rw [← ha]
    exact (h e (by rw [hb,hv]; exact disjoint_empty_right _)).1

theorem pattern_unique {b : Corner} {β : Pattern} (h : Fits b β) (k : Linked β)
    (hne : β ≠ fun _ => ∅) : β = target b := by
  have both (e : Link) : move b e ∈ β (sideA e) ∩ β (sideB e) := by
    have hn : ¬ Disjoint (β (sideA e)) (β (sideB e)) :=
      fun hd => (k.all hne _).ne_empty (k e hd).1
    obtain ⟨γ,hγ,hγ'⟩ := not_disjoint_iff.mp hn
    have hm : γ ∈ target b (sideA e) ∩ target b (sideB e) :=
      mem_inter.mpr ⟨h.sub _ hγ,h.sub _ hγ'⟩
    rw [common_coordinate,mem_singleton] at hm
    exact hm ▸ mem_inter.mpr ⟨hγ,hγ'⟩
  funext v
  refine Subset.antisymm (h.sub v) ?_
  intro γ hγ
  have he := (moved_boundary b v (move b γ)).mp (by rwa [move_inv])
  have hx := both (move b γ)
  rw [move_inv,mem_inter] at hx
  rcases (sides _ _).mp he with rfl|rfl
  · exact hx.1
  · exact hx.2

theorem pattern_count : Fintype.card Pattern = 2^24 := by
  simp only [Pattern,Mask,Link,Corner,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  rfl

end HG.KNRS.Tetra
