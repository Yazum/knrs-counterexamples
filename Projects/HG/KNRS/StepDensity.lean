import Projects.HG.KNRS.MaskedFaces

/-! # Exact expansion on an arbitrary subset of the steps -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset KNRSKernels
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (L : Half X)
variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

theorem edge_apply (b : Bool) (a c : Atom F) (x y : Link → X) :
    (if b then assembled L P ρ F (a,x) (c,y) else 1) =
      ∑ u : ChoicePair F, edgeWeight P ρ a c u *
        ∏ γ, L.joint (sampleWord b u γ) (x γ) (y γ) := by
  cases b with
  | true => exact assembled_apply L P ρ a c x y
  | false =>
    have ho (x y : X) : L.joint (none,none) x y = 1 := by
      simp [Half.joint,overlap,L.off,FiniteProbability.total]
    simp [sampleWord,ho,edge_total]

def pathProduct (d : Step → Bool) (f : Node → Atom F) (x : Node → Link → X) :=
  ∏ s : Step, if d s then assembled L P ρ F (f (src s), x (src s)) (f (dst s), x (dst s))
    else 1

theorem path_expansion (d : Step → Bool) (f : Node → Atom F) (x : Node → Link → X) :
    pathProduct L P ρ d f x =
      ∑ u, assignmentWeight P ρ f u *
        ∏ γ, sampleProduct L (observed d u γ) (fun v => x v γ) := by
  unfold pathProduct
  simp_rw [edge_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib]
  apply congrArg (assignmentWeight P ρ f u * ·)
  rw [prod_comm]
  rfl

theorem integrated_path (d : Step → Bool) (f : Node → Atom F) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ d f x) =
    ∑ u, assignmentWeight P ρ f u * ∏ γ, test L (observed d u γ) := by
  simp_rw [path_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← coordinate_test L (observed d u),mul_sum]
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

def active (H : SimpleGraph Node) (s : Step) : Bool := decide (edge s ∈ H.edgeSet)

theorem subgraph_prod {R : Type} [CommMonoid R] {H : SimpleGraph Node} (h : H ≤ graph)
    (f : Sym2 Node → R) :
    ∏ z ∈ H.edgeFinset, f z = ∏ s : Step, if active H s then f (edge s) else 1 := by
  have he : H.edgeFinset = graph.edgeFinset.filter (fun z => z ∈ H.edgeSet) := by
    ext z
    simp only [SimpleGraph.mem_edgeFinset,mem_filter]
    exact ⟨fun hz => ⟨SimpleGraph.edgeSet_mono h hz,hz⟩,fun hz => hz.2⟩
  rw [he,prod_filter,edge_prod]
  simp [active]

theorem density_types {H : SimpleGraph Node} (h : H ≤ graph) :
    finiteDensity H (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ (active H) f x := by
  unfold finiteDensity
  let Y := (Node → Atom F) × (Node → Link → X)
  let A (y : Y) := (typeLaw P ρ).assignmentMass y.1 *
      (L.coords.assignmentMass y.2 * pathProduct L P ρ (active H) y.1 y.2)
  trans ∑ y : Y, A y
  · apply Finset.sum_equiv (Equiv.arrowProdEquivProdArrow Node
      (fun _ => Atom F) (fun _ => Link → X))
    · intro x
      simp only [mem_univ]
    intro x _
    rw [subgraph_prod h]
    simp only [A,mainLaw,FiniteProbability.assignmentMass_prod,Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_mk, mul_assoc, pathProduct,edge,SymmetricKernel.edgeValue_mk]
  · rw [Fintype.sum_prod_type]
    simp only [A,mul_sum]

theorem density_expansion {H : SimpleGraph Node} (h : H ≤ graph) :
    finiteDensity H (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ u, assignmentWeight P ρ f u * ∏ γ, test L (observed (active H) u γ) := by
  rw [density_types L P ρ h]
  simp_rw [integrated_path]

end
end HG.KNRS.Tetra.Family
