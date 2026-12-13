import Projects.HG.KNRS.LongAttachments

/-! # The conclusion of Theorem D from a topological tetrahedron -/

namespace HG.KNRS
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {R : SimpleGraph V}

def BadMultiples (R : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
    Subdivision R H (fun k => M ≤ k) ∧ H.IsBipartite ∧
      ∀ n : ℕ, 0 < n → ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U),
        UniformSubdivision H G n ∧ G.IsBipartite ∧ StrictGram G ∧
        ¬Bound G false ∧ ¬Bound G true ∧ ¬Sidorenko G

theorem Tetra.Core.all_multiples (C : Tetra.Core R) {M : ℕ} (hM : 0 < M) :
    BadMultiples R M := by
  refine ⟨_,inferInstance,C.Base M,C.base_subdivision hM,C.base_bipartite hM,?_⟩
  intro n hn
  have hw := C.witness hM hn
  have hf := hw.failures
  exact ⟨_,inferInstance,C.Expanded M n,C.uniform_subdivision hn,C.expanded_bipartite hM hn,
    hw,hf.1,hf.2.1,hf.2.2.1⟩

theorem Tetra.Core.base_failure (C : Tetra.Core R) {M : ℕ} (hM : 0 < M) :
    StrictGram (C.Base M) := by
  have he : Ends.multiple (C.replacement M) 1 = C.replacement M := by
    funext e
    simp [Ends.multiple]
  have h := C.witness hM one_pos
  unfold Tetra.Core.Expanded at h
  rw [he] at h
  exact h

end HG.KNRS
