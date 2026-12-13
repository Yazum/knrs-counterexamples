import Projects.HG.KNRS.InverseCount

/-! # Independent functionals and vectors evaluating them to the identity -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

abbrev RowFrame (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Frame K (Dual K V) 4

theorem dual_rows [FiniteDimensional K V] (f : RowFrame K V) :
    ∃ z : Fin 4 → V, ∀ i j, f.val i (z j) = if i = j then 1 else 0 := by
  let u := Fintype.linearCombination K f.val
  have hu : Function.Injective u := f.property.fintypeLinearCombination_injective
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective
    (K := K) (V := Fin 4 → K) (V' := Dual K V) u (LinearMap.ker_eq_bot.mpr hu)
  let d (i : Fin 4) : Dual K (Dual K V) := (LinearMap.proj i).comp g
  let z (i : Fin 4) := (Module.evalEquiv K V).symm (d i)
  refine ⟨z,fun i j => ?_⟩
  have he : f.val i (z j) = d j (f.val i) :=
    DFunLike.congr_fun ((Module.evalEquiv K V).apply_symm_apply (d j)) (f.val i)
  let w (i k : Fin 4) : K := if i = k then 1 else 0
  have hw : u (w i) = f.val i := by
    change (∑ k, w i k • f.val k) = _
    simp [w,ite_smul]
  rw [he]
  change g (f.val i) j = _
  rw [← hw,show g (u (w i)) = w i from DFunLike.congr_fun hg (w i)]

def rankOne (f : Dual K V) (r : K) : Sym K V :=
  asSym (r • f.smulRight f) ⟨fun x y => by
    change r * (f x * f y) = r * (f y * f x)
    rw [mul_comm (f x)]⟩

theorem rankOne_apply (f : Dual K V) (r : K) (x y : V) :
    (rankOne f r).val x y = r * (f x * f y) := rfl

theorem rankOne_row (f : Dual K V) (r : K) (x : V) :
    (rankOne f r).val x = (r * f x) • f := by
  apply LinearMap.ext
  intro y
  rw [rankOne_apply,← mul_assoc]
  rfl

theorem rankOne_vanish (f : Dual K V) : rankOne f 0 = 0 := by
  apply sym_ext
  intro x y
  rw [rankOne_apply,zero_mul]
  rfl

theorem rankOne_support (f : Dual K V) (r : K) :
    LinearMap.range (rankOne f r).val ≤ Submodule.span K {f} := by
  rintro _ ⟨x,rfl⟩
  rw [rankOne_row]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end Four
end
end HG.KNRS.Tetra
