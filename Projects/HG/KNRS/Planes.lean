import Projects.HG.KNRS.Grassmann

/-! # Sharp counts for subspaces, including the zero and full spaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_le {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, (Nat.card {x // f x = b} : ℝ) ≤ R) :
    (Nat.card α : ℝ) ≤ Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  simpa only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card (α := β)] using
    sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)

theorem fibre_card_eq {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℕ}
    (h : ∀ b, Nat.card {x // f x = b} = R) :
    Nat.card α = Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [h,sum_const,card_univ,Nat.card_eq_fintype_card (α := β), smul_eq_mul]

abbrev Planes (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : ℕ) :=
  {A : Submodule K V // finrank K A = s}

variable [Finite V] [Fintype K]

instance instFinitePlanes (s : ℕ) : Finite (Planes K V s) :=
  Finite.of_injective (fun A : Planes K V s => (A.val : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

theorem planes_upper (s : ℕ) :
    (Nat.card (Planes K V s) : ℝ) * margin (Fintype.card K)^s ≤
      (Fintype.card K : ℝ)^(s*(finrank K V-s)) := by
  have h := interval_count (K := K) (V := V) (A := ⊥) (B := ⊤) (s := s)
    (S := fun S : Planes K V s => S.val) Subtype.val_injective
    (fun _ => bot_le) (fun _ => le_top) (fun S => S.property)
  simpa using h

omit [Fintype K] [Finite V] in
def framePlane {s : ℕ} (f : Frame K V s) : Planes K V s :=
  ⟨Submodule.span K (Set.range f.val), by rw [finrank_span_eq_card f.property,Fintype.card_fin]⟩

omit [Fintype K] [Finite V] in
theorem frame_mem {s : ℕ} (S : Planes K V s) (f : Frame K V s)
    (he : framePlane f = S) (i : Fin s) : f.val i ∈ S.val := by
  rw [← he]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem planes_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^(s*(finrank K V-s)) * margin (Fintype.card K)^s ≤
      Nat.card (Planes K V s) := by
  have hc (S : Planes K V s) : (Nat.card {f : Frame K V s // framePlane f = S} : ℝ) ≤
      (Fintype.card K : ℝ)^(s*s) := by
    let g (f : {f : Frame K V s // framePlane f = S}) (i : Fin s) : S.val :=
      ⟨f.val.val i,frame_mem S f.val f.property i⟩
    have h : Function.Injective g := by
      intro f f' he
      exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))
    have hu := Nat.card_le_card_of_injective g h
    rw [Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := S.val),Nat.card_fin,
      Nat.card_eq_fintype_card (α := K),S.property,← pow_mul] at hu
    exact_mod_cast hu
  have h := (frame_count_lower hs).trans (fibre_card_le framePlane hc)
  rw [show finrank K V * s = s*(finrank K V-s) + s*s by
    rw [← mul_add,Nat.sub_add_cancel hs,mul_comm],pow_add,mul_right_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

end
end HG.KNRS.Tetra
