import Projects.HG.KNRS.SymbolBounds

/-! # Uniform mixing for every fixed composition length above a+b+c -/

namespace HG.KNRS.Tetra.Family
open Finset KNRSKernels Module OddFields Filter Topology
open scoped Classical
noncomputable section
variable [cfg : Layout] {F : Type} [Field F] [Fintype F] (P : Score) {ρ : ℝ}

omit cfg in
theorem excessMass_pos {q : ℕ} (hq : 1 < q) (D : ℕ) : 0 ≤ excessMass D q :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (pow_nonneg (margin_pos hq).le D))

theorem mixing_bound (hρ : 0 < ρ) (n i : ℕ) {s : ℕ} (hs : girthParam < s) :
    (sequence F P hρ n i).error s ≤
      (1 + excessMass (ambient n) (Fintype.card (FieldAt i)))^6 - 1 := by
  let K := FieldAt i
  let V := SpaceAt (ambient n) i
  let μ := (phase i).law (V := V) n
  have hr : finrank K V < 2*(n+1)*s := by
    rw [show finrank K V = ambient n from dim _ _,ambient]
    exact Nat.mul_lt_mul_of_pos_left hs (by omega)
  have H := assembled_fourier (F := F) P ρ μ
  have hb := symbol_bound (V := V) (F := F) P ρ (phase i) n hρ.le
  obtain ⟨B,hB,hbound⟩ := H.power hb (typeLaw P ρ) s (by omega)
  have hw : 1 ≤ 1 + excessMass (ambient n) (Fintype.card (FieldAt i)) :=
    le_add_of_nonneg_right (excessMass_pos Fintype.one_lt_card _)
  apply (Factor.error_le _ s (sub_nonneg.mpr (one_le_pow₀ hw))).mpr
  rintro ⟨a,x⟩ ⟨b,y⟩
  have hu := hB.deviation hbound (by rw [bound_zero,one_pow]) a b x y
  have he := mass_power (K := K) (V := V) n hr
  rw [show finrank K V = ambient n from dim _ _] at he
  exact hu.trans (sub_le_sub_right he _)

theorem mixing (hρ : 0 < ρ) (n : ℕ) (s : ℕ) (hs : girthParam < s) :
    Tendsto (fun i => (sequence F P hρ n i).error s) atTop (𝓝 0) := by
  have he := (((excessMass_limit (ambient n) grows).const_add 1).pow 6).sub_const 1
  rw [add_zero,one_pow,sub_self] at he
  exact tendsto_const_nhds.squeeze he (fun i => norm_nonneg _)
    (fun i => mixing_bound P hρ n i hs)

theorem theoremB (had : Admissible) :
    ∃ η : ℝ, ∃ A : ℕ → Factor, DensityLimits A η ∧
      ∀ s : ℕ, girthParam < s → Tendsto (fun i => (A i).error s) atTop (𝓝 0) := by
  obtain ⟨p,hp,P,ρ,hρ,n,η,hl⟩ := density_limits had
  exact ⟨η,sequence (ZMod p) P hρ n,hl,mixing P hρ n⟩

end
end HG.KNRS.Tetra.Family
