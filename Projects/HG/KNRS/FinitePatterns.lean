import Projects.HG.KNRS.RankDistances

/-! # Uniform finite lists of patterns and distances for a fixed dimension -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def decode (D : ℕ) (v : Fin 11 → Fin (D+1)) : Profile :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10⟩

def profiles (D : ℕ) : Finset Profile := univ.image (decode D)
def distances (D : ℕ) : Finset Distances :=
  univ.image (fun v : Link → Fin (D+1) => fun e => (v e).val)

theorem info_mem [Fintype V] (A : Potentials (Sym K V)) :
    info A ∈ profiles (finrank K V) := by
  let D := finrank K V
  let cod (S : Submodule K V) : Fin (D+1) := ⟨finrank K S,Nat.lt_succ_of_le S.finrank_le⟩
  let gap (B C : Sym K V) : Fin (D+1) := ⟨excess B C,Nat.lt_succ_of_le (excess_dim B C)⟩
  let R := rad A.1
  let S := rad A.2.1
  let T := rad A.2.2
  let v : Fin 11 → Fin (D+1) := ![cod (core R S T),cod (hull R S T),cod R,cod S,cod T,
    cod (S ⊓ T),cod (T ⊓ R),cod (R ⊓ S),gap A.2.1 A.2.2,gap A.2.2 A.1,gap A.1 A.2.1]
  exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem dist_mem [FiniteDimensional K V] (A : Potentials (Sym K V)) :
    dist A ∈ distances (finrank K V) := by
  have hr (e : Link) : dist A e ≤ finrank K V := by
    unfold dist
    rw [rank_null]
    exact Nat.sub_le _ _
  exact mem_image.mpr ⟨fun e => ⟨dist A e,Nat.lt_succ_of_le (hr e)⟩,mem_univ _,rfl⟩

theorem radial_mem {D : ℕ} (hd : 2 ≤ D) (r : Radii) : radial r ∈ distances D := by
  have hb (b : Bool) : bit b ≤ 1 := by cases b <;> decide
  have h (e : Link) : radial r e ≤ D := (Nat.add_le_add (hb _) (hb _)).trans hd
  exact mem_image.mpr ⟨fun e => ⟨radial r e,Nat.lt_succ_of_le (h e)⟩,mem_univ _,rfl⟩

end Four
end
end HG.KNRS.Tetra
