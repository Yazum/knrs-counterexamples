import Projects.HG.KNRS.SamplingCriteria
import Projects.HG.KNRS.EdgeSampling

/-! # Fourth moment of the centered adjacency matrix

Only tuples with repeated vertices can contribute. Loops have deterministic
error and are included among the exceptional tuples.
-/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

attribute [local instance high] edgeDecEq

variable {U : Type} [Fintype U] {W : SymmetricKernel U}

def bitErr (p : ℝ) (b : Bool) := (if b then (1:ℝ) else 0) - p

theorem centered_product (W : SymmetricKernel U) (s : Finset (EdgeCoordinate U))
    (hs : s.Nonempty) :
    finiteExpectation (law W) (fun b => ∏ e ∈ s, bitErr (prob W e) (b e)) = 0 := by
  have he := bernoulliProduct_expect_product (prob W)
    (fun e b => if e ∈ s then bitErr (prob W e) b else 1)
  simp only [prod_ite_mem_eq] at he
  unfold law
  rw [he]
  obtain ⟨e,he'⟩ := hs
  apply prod_eq_zero (mem_univ e)
  simp [he',bernoulliWeight,bitErr]
  ring

omit [Fintype U] in
theorem centered_edge (W : SymmetricKernel U) (b : Bits U) {x y : U} (hn : x ≠ y) :
    bitErr (prob W ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩)
      (b ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩) = residual (graph b) W.val x y := by
  let e : EdgeCoordinate U := ⟨s(x,y),mt Sym2.mk_isDiag_iff.mp hn⟩
  have he : (graph b).Adj x y ↔ b e = true := graph_edge b e
  simp only [residual,adj,he,bitErr,prob,e,SymmetricKernel.edgeValue_mk,id_eq]

def cycle (W : SymmetricKernel U) (x y z w : U) (b : Bits U) : ℝ :=
  let R := residual (graph b) W.val
  R x z * R y z * (R x w * R y w)

theorem mean_zero (W : SymmetricKernel U) {x y z w : U}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    finiteExpectation (law W) (cycle W x y z w) = 0 := by
  let a : EdgeCoordinate U := ⟨s(x,z),mt Sym2.mk_isDiag_iff.mp hxz⟩
  let b : EdgeCoordinate U := ⟨s(y,z),mt Sym2.mk_isDiag_iff.mp hyz⟩
  let c : EdgeCoordinate U := ⟨s(x,w),mt Sym2.mk_isDiag_iff.mp hxw⟩
  let d : EdgeCoordinate U := ⟨s(y,w),mt Sym2.mk_isDiag_iff.mp hyw⟩
  have ha : a ∉ ({b,c,d} : Finset _) := by
    simp [a,b,c,d,hxy,hxz,hxw,hzw,hxz.symm,hyz.symm]
  have hb : b ∉ ({c,d} : Finset _) := by
    simp [b,c,d,hxy.symm,hyw,hzw]
  have hc : c ∉ ({d} : Finset _) := by
    simp [c,d,hxy,hxw]
  have he : cycle W x y z w = fun t : Bits U =>
      ∏ e ∈ ({a,b,c,d} : Finset _), bitErr (prob W e) (t e) := by
    funext t
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
    simp only [a,b,c,d,centered_edge W t hxz, centered_edge W t hyz, centered_edge W t hxw,
      centered_edge W t hyw,cycle,mul_assoc]
  rw [he]
  exact centered_product W _ (insert_nonempty _ _)

omit [Fintype U] in
theorem abs_err (h : Bounded W) (x y : U) (b : Bits U) :
    |residual (graph b) W.val x y| ≤ 1 := by
  rw [abs_le]
  unfold residual adj
  split <;> constructor <;> linarith [(h x y).1, (h x y).2]

theorem mean_le_one (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤ 1 := by
  refine (finiteExpectation_mono (g := fun _ => 1) h.nonneg ?_).trans_eq
    (finiteExpectation_const _ (total W) 1)
  intro b
  apply (le_abs_self _).trans
  simp only [cycle, abs_mul]
  exact mul_le_one₀
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))
    (by positivity)
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))

def collision (x y : U) : ℝ := if x = y then 1 else 0

theorem mean_le_collisions (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤
      collision x y + collision x z + collision x w + collision y z +
        collision y w + collision z w := by
  have h0 (a b : U) : 0 ≤ collision a b := by unfold collision; split <;> norm_num
  have h1 (a b : U) (he : a = b) : collision a b = 1 := by simp [collision,he]
  have hl := mean_le_one h x y z w
  have a := h0 x y
  have b := h0 x z
  have c := h0 x w
  have d := h0 y z
  have e := h0 y w
  have f := h0 z w
  by_cases xy : x = y
  · linarith [h1 _ _ xy]
  by_cases xz : x = z
  · linarith [h1 _ _ xz]
  by_cases xw : x = w
  · linarith [h1 _ _ xw]
  by_cases yz : y = z
  · linarith [h1 _ _ yz]
  by_cases yw : y = w
  · linarith [h1 _ _ yw]
  by_cases zw : z = w
  · linarith [h1 _ _ zw]
  rw [mean_zero W xy xz xw yz yw zw]
  linarith

theorem fourth_mean (h : Bounded W) :
    finiteExpectation (law W) (fun b => fourth (residual (graph b) W.val)) ≤
      6 * (Fintype.card U : ℝ)^3 := by
  have he (b : Bits U) : fourth (residual (graph b) W.val) =
      ∑ x, ∑ y, ∑ z, ∑ w, cycle W x y z w b := by
    unfold fourth
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [sq, Fintype.sum_mul_sum]
    rfl
  simp_rw [he, finiteExpectation_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    sum_le_sum fun w _ => mean_le_collisions h x y z w).trans ?_
  have hs (x : U) : ∑ y, collision x y = 1 := by simp [collision]
  simp only [sum_add_distrib,hs,sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  ring_nf
  exact le_rfl

end
end HG.KNRS.Sample
