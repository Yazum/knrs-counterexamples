import Projects.HG.KNRS.BranchSets

/-! # Select one crossing edge per pair and route three disjoint arms to its endpoints -/

namespace HG.KNRS.Tetra
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}

structure Fan (R : SimpleGraph V) (S : Set V) (a : Hue → V) where
  center : V
  inside : center ∈ S
  arm : ∀ i, R.Walk center (a i)
  path : ∀ i, (arm i).IsPath
  contained : ∀ i x, x ∈ (arm i).support → x ∈ S
  meet : ∀ i j, i ≠ j → ∀ x, x ∈ (arm i).support → x ∈ (arm j).support → x = center

theorem fan_exists {S : Set V} (hs : JoinedIn R S) {a : Hue → V} (ha : ∀ i, a i ∈ S) :
    Nonempty (Fan R S a) := by
  obtain ⟨z,hz,p,q,r,hp,hq,hr,ha,hb,hc,hpq,hpr,hqr⟩ := tripod hs (ha 0) (ha 1) (ha 2)
  let f : ∀ i, R.Walk z (a i) := Fin.cons (α := fun i : Fin 3 => R.Walk z (a i)) p
    (Fin.cons q (Fin.cons r (fun j => Fin.elim0 j)))
  refine ⟨⟨z,hz,f,?_,?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i j h x
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hpq x
    · exact hpr x
    · exact fun h k => hpq x k h
    · exact (h rfl).elim
    · exact hqr x
    · exact fun h k => hpr x k h
    · exact fun h k => hqr x k h
    · exact (h rfl).elim

def axis : Corner → Hue → Link :=
  ![![0,2,4],![0,3,5],![1,2,5],![1,3,4]]

theorem axis_ends : ∀ v i, tail (axis v i) = v ∨ head (axis v i) = v := by decide
theorem axis_tail : ∀ e, axis (tail e) (hue e) = e := by decide
theorem axis_head : ∀ e, axis (head e) (hue e) = e := by decide

namespace MinorModel

theorem terminals (B : MinorModel R) :
    ∃ a : Corner → Hue → V, (∀ v i, a v i ∈ B.bag v) ∧
      ∀ e, R.Adj (a (tail e) (hue e)) (a (head e) (hue e)) := by
  have pick (e : Link) : ∃ p : V × V, p.1 ∈ B.bag (tail e) ∧ p.2 ∈ B.bag (head e) ∧
      R.Adj p.1 p.2 := by
    obtain ⟨x,hx,y,hy,he⟩ := B.adjacent _ _ (port_distinct e)
    exact ⟨(x,y),hx,hy,he⟩
  choose p hp using pick
  let a (v : Corner) (i : Hue) := if tail (axis v i) = v then (p (axis v i)).1 else (p (axis v i)).2
  refine ⟨a,?_,?_⟩
  · intro v i
    unfold a
    split
    next h =>
      have hh := (hp (axis v i)).1
      rwa [h] at hh
    next h =>
      have he := (axis_ends v i).resolve_left h
      have hh := (hp (axis v i)).2.1
      rwa [he] at hh
  · intro e
    simp only [a,axis_tail,axis_head,if_neg (port_distinct e)]
    exact (hp e).2.2

end MinorModel
end
end HG.KNRS.Tetra
