import Projects.HG.KNRS.PathPrice
import Projects.HG.KNRS.HalfLimit

/-! # Realizing all one-coordinate limits along odd primes -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

open Module Filter Topology

namespace OddFields

def prime (i : ℕ) := (Nat.exists_infinite_primes (i+3)).choose
theorem large (i : ℕ) : i+3 ≤ prime i := (Nat.exists_infinite_primes (i+3)).choose_spec.1
instance primeFact (i : ℕ) : Fact (prime i).Prime :=
  ⟨(Nat.exists_infinite_primes (i+3)).choose_spec.2⟩

abbrev FieldAt (i : ℕ) := ZMod (prime i)
abbrev SpaceAt (D i : ℕ) := Fin D → FieldAt i

theorem odd (i : ℕ) : (2 : FieldAt i) ≠ 0 := by
  intro h
  have h2 : prime i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (prime i)).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  have := large i
  omega

def phase (i : ℕ) : Phase (FieldAt i) := (Phase.exists_of_odd (odd i)).some

theorem grows : Tendsto (fun i => (Fintype.card (FieldAt i) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  unfold FieldAt
  rw [ZMod.card]
  exact Nat.cast_le.mpr ((Nat.le_add_right i 3).trans (large i))

theorem dim (D i : ℕ) : finrank (FieldAt i) (SpaceAt D i) = D := by
  unfold SpaceAt
  rw [Module.finrank_pi,Fintype.card_fin]

abbrev Points (D i : ℕ) := Spatial (Sym (FieldAt i) (SpaceAt D i))

def layer (n i : ℕ) : Half (Points (24*(n+1)) i) :=
  walkHalf ((phase i).law (V := SpaceAt (24*(n+1)) i) n)

theorem layer_limit {n : ℕ} (hn : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ))
    (w : Step → PairState) :
    Tendsto (fun i => (layer n i).test w) atTop (𝓝 (faceProduct w)) := by
  have ht := Four.four_point FieldAt (SpaceAt (24*(n+1))) (dim _) (by omega) hn grows
    (pathMarker w)
  simp_rw [path_boundary] at ht
  simp_rw [layer,Phase.test_four _ n (dim _ _) w]
  exact ht

end OddFields

theorem strict_kernel : StrictKernel graph := by
  obtain ⟨n,hn⟩ := exists_nat_gt proportions.threshold
  have h : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by omega))
  exact kernel_of_half_limit (OddFields.layer n) (OddFields.layer_limit h)

end
end HG.KNRS.Tetra
