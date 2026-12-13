import Projects.HG.KNRS.PinnedIncrements

/-! # Recording the scale of each independent functional -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev Inactive (r : Radii) := {i : Fin 4 // ¬r i = true}

theorem inactive_count (r : Radii) : Nat.card (Inactive r) = 4 - mass r := by
  unfold Inactive mass bit
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
    Fintype.card_subtype,sum_boole,Nat.cast_id]

def encode (r : Radii) (z : Fin 4 → V) (w : Draw K V) :
    (Fin 4 → K) × (Inactive r → Dual K V) :=
  (fun i => if r i then w.1.val i (z i) else (w.2 i : K),fun i => w.1.val i.val)

theorem recover_row {f g : Dual K V} {a b : Kˣ} {z : V}
    (h : rankOne f (a : K) = rankOne g (b : K))
    (hz : f z = g z) (hn : f z ≠ 0) : f = g ∧ a = b := by
  have he (x : V) := congrArg (fun B : Sym K V => B.val z x) h
  simp only [rankOne_apply] at he
  have hd := he z
  rw [← hz] at hd
  have hc := mul_right_cancel₀ (mul_ne_zero hn hn) hd
  refine ⟨?_,Units.ext hc⟩
  apply LinearMap.ext
  intro x
  have hx := he x
  rw [← hz,← hc] at hx
  exact mul_left_cancel₀ hn (mul_left_cancel₀ a.ne_zero hx)

theorem encode_inj {r : Radii} {w w' : Draw K V} {z : Fin 4 → V}
    (hw : chip w r = chip w' r) (hn : ∀ i, r i = true → w.1.val i (z i) ≠ 0)
    (he : encode r z w = encode r z w') : w = w' := by
  have h (i : Fin 4) : w.1.val i = w'.1.val i ∧ w.2 i = w'.2 i := by
    have hi := congrFun (congrArg Prod.fst he) i
    by_cases hr : r i = true
    · have hc := congrFun hw i
      simp only [chip,hr,if_true] at hc
      simp only [encode,hr,if_true] at hi
      exact recover_row hc hi (hn i hr)
    · simp only [encode,hr] at hi
      exact ⟨congrFun (congrArg Prod.snd he) ⟨i,hr⟩,Units.ext hi⟩
  exact Prod.ext (Subtype.ext (funext fun i => (h i).1)) (funext fun i => (h i).2)

theorem chip_scale {r : Radii} {w w' : Draw K V} {i : Fin 4} {x : V}
    (hw : chip w r = chip w' r) (hi : r i = true) (hx : w'.1.val i x = 1) :
    w.1.val i x ≠ 0 := by
  have he := congrArg (fun A : Sym K V => A.val x x) (congrFun hw i)
  intro hz
  simp [chip,hi,rankOne_apply,hx,hz] at he
  exact (w'.2 i).ne_zero he.symm

end Four
end
end HG.KNRS.Tetra
