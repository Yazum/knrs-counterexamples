import Projects.HG.KNRS.FlattenIso
import Projects.HG.KNRS.Examples

/-! # CKLL Problem 1.5 and the two subdivisions of the same graph in §1.2 -/

namespace HG.KNRS.Tetra.Family
open SimpleGraph Ends

def frame : Ends Corner Link := ⟨tail,head⟩

theorem frame_simple : frame.Simple := by
  refine ⟨port_distinct,?_⟩
  intro i j
  rw [pair,pair,Sym2.eq_iff]
  revert i j
  decide +kernel

theorem frame_complete : frame.Presents (⊤ : SimpleGraph Corner) := by
  refine ⟨frame_simple,?_⟩
  ext z
  induction z using Sym2.inductionOn with
  | _ x y =>
    rw [Set.mem_range,mem_edgeSet,top_adj]
    simp only [pair,Sym2.eq_iff]
    revert x y
    decide +kernel

variable [L : Layout]

theorem family_simple : (frame.split internal).Presents graph :=
  ⟨⟨ends_ne,edge_injective⟩,edges.symm⟩

theorem from_tetrahedron : Subdivision (⊤ : SimpleGraph Corner) graph (fun n => 2 ≤ n) := by
  refine ⟨Link,inferInstance,frame,internal,frame_complete,?_,⟨Iso.refl⟩⟩
  intro e
  change 2 ≤ length e
  rw [length_eq]
  exact L.long _

theorem multiply_paths (n : ℕ) (hn : 0 < n) :
    UniformSubdivision graph (@graph (scaled n hn)) n := by
  let d : Link → ℕ := fun _ => n-1
  have h : ProductLengths internal d (@internal (scaled n hn)) := by
    intro e
    change @length (scaled n hn) e = length e * (n-1+1)
    rw [@length_eq (scaled n hn), length_eq, Nat.sub_add_cancel hn, mul_comm]
    rfl
  exact ⟨Part internal,inferInstance,frame.split internal,repeatOn internal d,
    family_simple,fun _ => Nat.sub_add_cancel hn,⟨frame.flattenIso h⟩⟩

abbrev twiceK : Layout := ⟨fun _ => 2,by decide⟩

omit L in
theorem twiceK_base : UniformSubdivision (⊤ : SimpleGraph Corner) (@graph twiceK) 2 :=
  ⟨Link,inferInstance,frame,@internal twiceK,frame_complete,fun _ => rfl,⟨Iso.refl⟩⟩

omit L in
theorem ckll_iso :
    UniformSubdivision (@graph small) (@graph doubled) 2 := by
  have h : ProductLengths (@internal small) (fun _ => 1) (@internal doubled) := by unfold ProductLengths; decide
  exact ⟨Part (@internal small),inferInstance,frame.split (@internal small),
    repeatOn _ (fun _ => 1),@family_simple small,fun _ => rfl,⟨frame.flattenIso h⟩⟩

omit L in
theorem ill_iso :
    Nonempty (((frame.split (@internal twiceK)).split (repeatOn _ (@internal small))).graph
      ≃g @graph doubled) := by
  have h : ProductLengths (@internal twiceK) (@internal small) (@internal doubled) := by unfold ProductLengths; decide
  exact ⟨frame.flattenIso h⟩

omit L in
theorem ill_lengths :
    Subdivision (@graph twiceK) (@graph doubled) (fun n => 2 ≤ n ∧ n ≤ 4) := by
  refine ⟨Part (@internal twiceK),inferInstance,frame.split (@internal twiceK),
    repeatOn _ (@internal small),@family_simple twiceK,?_,ill_iso⟩
  have h : ∀ e, 2 ≤ @internal small e + 1 ∧ @internal small e + 1 ≤ 4 := by decide
  exact fun s => h s.1

omit L in
theorem ckll_negative :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      UniformSubdivision G H 2 ∧ H.IsBipartite ∧ ¬Sidorenko H :=
  ⟨@Node small,@Node doubled,inferInstance,inferInstance,_,_,ckll_iso,eighteen.2⟩

end HG.KNRS.Tetra.Family
