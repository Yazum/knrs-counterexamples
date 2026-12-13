import Projects.HG.KNRS.DimensionLimits

/-! # Cardinal upper bounds with explicit error factors

All exponents refer to the size of the base field. The error factor is a
power of q/(q−1) and therefore retains the leading coefficient as q grows.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def budget (q r : ℕ) (a : ℝ) : ℝ := (q : ℝ)^a / margin q ^ r
def AtMost (q : ℕ) (X : Type) (r : ℕ) (a : ℝ) := (Nat.card X : ℝ) ≤ budget q r a

variable {q r t : ℕ} {a b : ℝ} {X Y : Type}

theorem budget_pos (hq : 1 < q) (r : ℕ) (a : ℝ) : 0 < budget q r a :=
  div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hq) a)
    (pow_pos (margin_pos hq) r)

theorem budget_mul (hq : 1 < q) (r t : ℕ) (a b : ℝ) :
    budget q (r+t) (a+b) = budget q r a * budget q t b := by
  rw [budget,budget,budget,Real.rpow_add (by exact_mod_cast Nat.zero_lt_of_lt hq),
    pow_add,div_mul_div_comm]

namespace AtMost

theorem nat_iff (hq : 1 < q) (n : ℕ) :
    AtMost q X r n ↔ (Nat.card X : ℝ) * margin q^r ≤ (q:ℝ)^n := by
  rw [AtMost,budget,Real.rpow_natCast,le_div_iff₀ (pow_pos (margin_pos hq) r)]

theorem inj [Finite Y] (f : X → Y) (hf : Function.Injective f)
    (hy : AtMost q Y r a) : AtMost q X r a :=
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hy

theorem mono (hq : 1 < q) (h : AtMost q X r a) (hr : r ≤ t) (ha : a ≤ b) :
    AtMost q X t b := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  exact h.trans (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hq'.le ha)
    (pow_pos (margin_pos hq) t) (pow_le_pow_of_le_one (margin_pos hq).le (margin_le q) hr))

theorem fibres [Finite X] [Finite Y] (hq : 1 < q) (f : X → Y)
    (hy : AtMost q Y r a) (h : ∀ y, AtMost q {x // f x = y} t b) :
    AtMost q X (r+t) (a+b) := by
  rw [AtMost,budget_mul hq]
  exact (fibre_card_le f h).trans (mul_le_mul_of_nonneg_right hy (budget_pos hq _ _).le)

theorem prod [Finite X] [Finite Y] (hq : 1 < q)
    (hx : AtMost q X r a) (hy : AtMost q Y t b) : AtMost q (X × Y) (r+t) (a+b) := by
  rw [AtMost,budget_mul hq,Nat.card_prod,Nat.cast_mul]
  exact mul_le_mul hx hy (Nat.cast_nonneg _) (budget_pos hq _ _).le

theorem interval [Finite V] [Fintype K] [Finite X] {S : X → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    AtMost (Fintype.card K) X (s - finrank K A)
      (((s - finrank K A)*(finrank K B-s) : ℕ) : ℝ) :=
  (nat_iff Fintype.one_lt_card _).mpr (interval_count hs ha hb hk)

theorem sym [Finite V] [Fintype K] :
    AtMost (Fintype.card K) (Sym K V) 0 (tri (finrank K V)) := by
  rw [nat_iff Fintype.one_lt_card,card_sym,Nat.cast_pow,pow_zero,mul_one]

end AtMost
end
end HG.KNRS.Tetra
