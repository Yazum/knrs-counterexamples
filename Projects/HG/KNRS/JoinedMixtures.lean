import Projects.HG.KNRS.BiasParameter
import Projects.HG.KNRS.MaskedFaces

/-! # Joined kernels and their two-label arrays, including the constant kernel -/

namespace HG.KNRS.Tetra.Biased
open Finset
open scoped symmDiff Classical
noncomputable section
variable (θ : ℝ) (e : Link) (σ τ : Bool) (s t : Mask)

open KNRSKernels
abbrev Pick := Option (Link × Bool × Bool)
abbrev Sample := Pick × Draw × Draw
abbrev Law := FiniteProbability Pick

def token (c : Pick) (d r : Draw) (γ : Link) : PairState :=
  match c with
  | none => (none,none)
  | some (a,_,_) => (channel a (some d) γ,channel a (some r) γ)

def mass (c : Pick) (d r : Draw) :=
  match c with
  | none => weight θ 0 false d * weight θ 0 false r
  | some (a,b,b') => weight θ a b d * weight θ a b' r

def array : Pick → Mask → Mask → ℝ
  | none, b, c => if b = ∅ ∧ c = ∅ then 1 else 0
  | some (a,f,g), b, c => paired θ a f g b c

theorem off_mask (d r : Draw) :
    maskValue (token none d r) s = if s = ∅ then 1 else 0 := by
  by_cases h : s = ∅
  · simp [h,maskValue]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  exact prod_eq_zero hi (by simp [token,pairSignal,signal])

theorem on_mask (d r : Draw) :
    maskValue (token (some (e,σ,τ)) d r) s = phi e s d * phi e s r := by
  rw [← amplitude_some,← amplitude_some]
  simp only [amplitude,maskValue,token,pairSignal,prod_mul_distrib]

theorem sampled (c : Pick) :
    ∑ d, ∑ r, mass θ c d r *
      (maskValue (token c d r) s * maskValue (token c d r) t) = array θ c s t := by
  rcases c with _|⟨u,a,b⟩
  · simp only [mass,off_mask,← sum_mul,← mul_sum,total,array]
    split_ifs <;> simp_all
  · rw [array,paired,entry,entry,Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro r _
    simp only [mass,on_mask]
    ring

def coeff (μ : Law) (q : Sample) := μ.weight q.1 * mass θ q.1 q.2.1 q.2.2

def word (q : Sample) := token q.1 q.2.1 q.2.2

def average (μ : Law) (b c : Mask) := ∑ a, μ.weight a * array θ a b c

theorem average_formula (μ : Law) :
    average θ μ s t = ∑ q, coeff θ μ q * (maskValue (word q) s * maskValue (word q) t) := by
  simp only [average,← sampled,Fintype.sum_prod_type,coeff,word,mul_sum,mul_assoc]

theorem average_empty (μ : Law) : average θ μ ∅ ∅ = 1 := by
  have h (c : Pick) : array θ c ∅ ∅ = 1 := by
    rcases c with _|⟨u,a,b⟩ <;> simp [array,paired,empty]
  simp [average,h,μ.total]

theorem average_zero (μ : Law) (hd : Disjoint s t) (hn : ¬ (s = ∅ ∧ t = ∅)) :
    average θ μ s t = 0 := by
  apply sum_eq_zero
  rintro (_|⟨u,a,b⟩) _ <;> simp [array,paired,hn,disjoint _ _ _ _ _ hd hn]

variable {X : Type} [Fintype X] (L : Half X)

def half := mix (weight θ e σ) (fun d => tensorHalf L e (some d))

theorem normalized (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    BiMarkov L.coords L.coords (half θ e σ L) :=
  mix_normalized (fun d => (positive θ e σ h d).le) (total θ e σ)
    (fun d => tensor_normalized L e (some d))

def kernel : Pick → (Link → X) → (Link → X) → ℝ
  | none => fun _ _ => 1
  | some (u,a,b) => overlap L.coords (half θ u a L) (half θ u b L)

theorem kernel_formula (c : Pick) (x y : Link → X) :
    kernel θ L c x y = ∑ d, ∑ r, mass θ c d r *
      ∏ γ, L.joint (token c d r γ) (x γ) (y γ) := by
  rcases c with _|⟨u,a,b⟩
  · have ho (x y : X) : L.joint (none,none) x y = 1 := by
      simp [Half.joint,overlap,L.off,FiniteProbability.total]
    simp [kernel,mass,token,ho,← mul_sum,total]
  · rw [kernel,half,half,mix_overlap]
    simp only [tensor_overlap,mass,token]

theorem mixture (μ : Law) (x y : Link → X) :
    mix μ.weight (kernel θ L) x y =
      ∑ q, coeff θ μ q * ∏ γ, L.joint (word q γ) (x γ) (y γ) := by
  simp only [mix,kernel_formula,Fintype.sum_prod_type,coeff,word,mul_sum,mul_assoc]

end
end HG.KNRS.Tetra.Biased
