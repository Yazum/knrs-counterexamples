import Projects.HG.KNRS.TypeLaw
import Projects.HG.KNRS.CompletelyPositive

/-! # Independent matrix coordinates and mixtures of half-kernels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I]

structure Half (X : Type) [Fintype X] where
  μ : FiniteProbability X
  k : Setting → X → X → ℝ
  off : ∀ x y, k none x y = 1
  normalized : ∀ σ, BiMarkov μ μ (k σ)

def mix (w : I → ℝ) (K : I → X → X → ℝ) (x y : X) := ∑ i, w i * K i x y

theorem mix_normalized {μ : FiniteProbability X} {K : I → X → X → ℝ}
    {w : I → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hk : ∀ i, BiMarkov μ μ (K i)) : BiMarkov μ μ (mix w K) := by
  constructor
  · exact fun x y => sum_nonneg fun i _ => mul_nonneg (h0 i) ((hk i).nonneg x y)
  · intro x
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).row,mul_one]
  · intro y
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).col,mul_one]

theorem mix_overlap (μ : FiniteProbability X) (K L : I → X → X → ℝ)
    (w v : I → ℝ) (x y : X) :
    overlap μ (mix w K) (mix v L) x y =
      ∑ i, ∑ j, w i * v j * overlap μ (K i) (L j) x y := by
  conv_rhs => rw [sum_comm]
  simp only [overlap,mix,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring

variable (L : Half X)

def Half.coords : FiniteProbability (Link → X) where
  weight x := ∏ γ, L.μ.weight (x γ)
  nonneg _ := prod_nonneg fun _ _ => L.μ.nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [L.μ.total,prod_const_one]

@[simp] theorem Half.coords_weight (x : Link → X) :
    L.coords.weight x = ∏ γ, L.μ.weight (x γ) := rfl

def tensorHalf (e : Link) (d : Switch) (x y : Link → X) :=
  ∏ γ, L.k (channel e d γ) (x γ) (y γ)

theorem tensor_normalized (e : Link) (d : Switch) :
    BiMarkov L.coords L.coords (tensorHalf L e d) := by
  constructor
  · exact fun _ _ => prod_nonneg fun _ _ => (L.normalized _).nonneg _ _
  · intro x
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) (x γ) z)]
    exact prod_eq_one fun γ _ => (L.normalized _).row (x γ)
  · intro y
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) z (y γ))]
    exact prod_eq_one fun γ _ => (L.normalized _).col (y γ)

def Half.joint (α : Setting × Setting) := overlap L.μ (L.k α.1) (L.k α.2)

theorem tensor_overlap (e : Link) (d d' : Switch) (x y : Link → X) :
    overlap L.coords (tensorHalf L e d) (tensorHalf L e d') x y =
      ∏ γ, L.joint (channel e d γ,channel e d' γ) (x γ) (y γ) := by
  simp only [overlap,Half.coords_weight,tensorHalf,← prod_mul_distrib,Half.joint]
  rw [Fintype.prod_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def sideKernel (a : Atom F) (t : Tag F) := mix (halfWeight P ρ a t) (tensorHalf L (owner t))

omit [Fintype F] in
theorem side_normalized (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    BiMarkov L.coords L.coords (sideKernel L P ρ a t) :=
  mix_normalized (gate_nonneg _ _ (rate_range P hρ a t)) (gate_total ..) (tensor_normalized L _)

local instance tagNonempty : Nonempty (Tag F) := ⟨.inl ((0,0,0),0)⟩

def auxLaw (F : Type) [Field F] [Fintype F] := (FiniteProbability.uniform (Ω := Tag F)).prod
  L.coords

def mainLaw : FiniteProbability (Atom F × (Link → X)) :=
  (typeLaw P ρ).prod L.coords

def assembled (F : Type) [Field F] [Fintype F] :=
  gram (auxLaw L F) (block (sideKernel L P ρ))

theorem assembled_normalized (hρ : 0 ≤ ρ) :
    BiMarkov (mainLaw L P ρ (F := F)) (auxLaw L F) (block (sideKernel L P ρ)) :=
  BiMarkov.blocks _ _ (side_normalized L P ρ hρ)

theorem assembled_apply (a b : Atom F) (x y : Link → X) :
    assembled L P ρ F (a,x) (b,y) =
      ∑ u : ChoicePair F, edgeWeight P ρ a b u * ∏ γ, L.joint (word u γ) (x γ) (y γ) := by
  rw [assembled,auxLaw,gram_block]
  simp only [sideKernel,mix_overlap,tensor_overlap,FiniteProbability.uniform_weight,
    Fintype.sum_prod_type,edgeWeight,word,mul_sum,mul_assoc]

end
end HG.KNRS.Tetra
