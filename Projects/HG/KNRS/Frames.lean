import Projects.HG.KNRS.SymmetricSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Packing ordered independent frames in a subspace interval -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Finite V] [Fintype K]

omit [Fintype K] in
theorem quotient_dim {A S : Submodule K V} (h : A ≤ S) :
    finrank K (S.map A.mkQ) + finrank K A = finrank K S := by
  have he := (A.mkQ.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at he
  exact he

abbrev Frame (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {s : Fin k → V // LinearIndependent K s}

omit [Fintype K] in
theorem frame_span {k : ℕ} {S : Submodule K V} (hs : finrank K S = k)
    (f : Frame K S k) :
    Submodule.span K (Set.range (S.subtype ∘ f.val)) = S := by
  rw [Set.range_comp,← Submodule.map_span,
    f.property.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin k).trans hs.symm),
    Submodule.map_subtype_top]

def frameNumber (q k : ℕ) := ∏ i : Fin k, (q^k - q^i.val)

theorem frame_pack {ι : Type} [Finite ι] {S : ι → Submodule K V} {B : Submodule K V}
    (hs : Function.Injective S) (h : ∀ i, S i ≤ B) {k : ℕ} (hk : ∀ i, finrank K (S i) = k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^(finrank K B*k) := by
  letI := Fintype.ofFinite ι
  let T := Σ i, Frame K (S i) k
  let send (x : T) : Fin k → B := fun j => Submodule.inclusion (h x.1) (x.2.val j)
  have recS (x : T) : Submodule.span K (Set.range (B.subtype ∘ send x)) = S x.1 :=
    frame_span (hk x.1) x.2
  have hinj : Function.Injective send := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    have hS : S i = S j := (recS ⟨i,f⟩).symm.trans
      ((congrArg (fun s => Submodule.span K (Set.range (B.subtype ∘ s))) he).trans
        (recS ⟨j,g⟩))
    obtain rfl := hs hS
    have e : f = g := Subtype.ext (funext fun l =>
      Submodule.inclusion_injective (h i) (congrFun he l))
    rw [e]
  have hf (i : ι) : Nat.card (Frame K (S i) k) = frameNumber (Fintype.card K) k := by
    rw [Frame,card_linearIndependent (hk i).ge, hk i,frameNumber]
  have hcard : Nat.card T = Nat.card ι * frameNumber (Fintype.card K) k := by
    rw [show T = (Σ i, Frame K (S i) k) from rfl,Nat.card_sigma]
    simp only [hf,sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
  have hu := Nat.card_le_card_of_injective send hinj
  rw [hcard,Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := B),
    Nat.card_fin,Nat.card_eq_fintype_card (α := K),← pow_mul] at hu
  exact hu

theorem interval_pack {ι : Type} [Finite ι] {S : ι → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) (hab : A ≤ B) {k : ℕ}
    (hk : ∀ i, finrank K (S i) = finrank K A + k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^((finrank K B - finrank K A)*k) := by
  let U (i : ι) := (S i).map A.mkQ
  have hi : Function.Injective U := by
    intro i j he
    have he' := congrArg (Submodule.comap A.mkQ) he
    simp only [U,Submodule.comap_map_mkQ,sup_eq_right.mpr (ha i),
      sup_eq_right.mpr (ha j)] at he'
    exact hs he'
  have hu (i : ι) : finrank K (U i) = k := by
    unfold U
    have hl := quotient_dim (ha i)
    rw [hk i] at hl
    omega
  have hd : finrank K B - finrank K A = finrank K (B.map A.mkQ) := by
    have := quotient_dim hab
    omega
  rw [hd]
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  exact frame_pack hi (fun i => Submodule.map_mono (hb i)) hu

end
end HG.KNRS.Tetra
