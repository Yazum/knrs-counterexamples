import Projects.HG.KNRS.Arms

/-! # Six simple routes; sharing an interior point determines the edge -/

namespace HG.KNRS.Tetra
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}

structure Routing (R : SimpleGraph V) where
  B : MinorModel R
  a : Corner → Hue → V
  cross : ∀ e, R.Adj (a (tail e) (hue e)) (a (head e) (hue e))
  F : ∀ v, Fan R (B.bag v) (a v)

theorem HasK4Minor.routing (h : HasK4Minor R) : Nonempty (Routing R) := by
  obtain ⟨B⟩ := h
  obtain ⟨a,ha,hc⟩ := B.terminals
  exact ⟨⟨B,a,hc,fun v => Classical.choice (fan_exists (B.joined v) (ha v))⟩⟩

namespace Routing
variable (T : Routing R)

def hub (v : Corner) := (T.F v).center

theorem hub_injective : Function.Injective T.hub := by
  intro i j h
  have hi : T.hub i ∈ T.B.bag i := (T.F i).inside
  rw [h] at hi
  exact T.B.unique hi (T.F j).inside

def route (e : Link) : R.Walk (T.hub (tail e)) (T.hub (head e)) :=
  ((T.F (tail e)).arm (hue e)).append
    (.cons (T.cross e) ((T.F (head e)).arm (hue e)).reverse)

theorem vertices (e : Link) :
    (T.route e).support = ((T.F (tail e)).arm (hue e)).support ++
      ((T.F (head e)).arm (hue e)).support.reverse := by
  have he := Walk.support_append ((T.F (tail e)).arm (hue e))
    (.cons (T.cross e) ((T.F (head e)).arm (hue e)).reverse)
  rw [Walk.support_cons,List.tail_cons,Walk.support_reverse] at he
  exact he

theorem simple (e : Link) : (T.route e).IsPath := by
  rw [Walk.isPath_def,vertices,List.nodup_append]
  refine ⟨((T.F _).path _).support_nodup,List.nodup_reverse.mpr ((T.F _).path _).support_nodup,?_⟩
  rintro x hx y hy rfl
  exact port_distinct e (T.B.unique ((T.F _).contained _ _ hx)
    ((T.F _).contained _ _ (List.mem_reverse.mp hy)))

def slots (e : Link) := (T.route e).length - 1

theorem size (e : Link) : T.slots e + 1 = (T.route e).length := by
  have hp : 0 < (T.route e).length := by
    by_contra! hz
    have he := (T.route e).getVert_length
    rw [Nat.eq_zero_of_le_zero hz,Walk.getVert_zero] at he
    exact port_distinct e (T.hub_injective he)
  exact Nat.sub_add_cancel hp

def inside (e : Link) (i : Fin (T.slots e)) := (T.route e).getVert (i.val+1)

theorem inside_inj (e : Link) : Function.Injective (T.inside e) := by
  intro i j he
  have hl (k : Fin (T.slots e)) : k.val+1 ≤ (T.route e).length :=
    ((Nat.succ_lt_succ k.isLt).trans_eq (T.size e)).le
  exact Fin.ext (Nat.succ.inj ((T.simple e).getVert_injOn (hl i) (hl j) he))

theorem owner (e : Link) (i : Fin (T.slots e)) :
    ∃ v, axis v (hue e) = e ∧ T.inside e i ∈ ((T.F v).arm (hue e)).support ∧
      T.inside e i ≠ T.hub v := by
  have ht : i.val+1 < (T.route e).length := (Nat.succ_lt_succ i.isLt).trans_eq (T.size e)
  have h : T.inside e i ∈ (T.route e).support := Walk.getVert_mem_support _ _
  rw [vertices,List.mem_append,List.mem_reverse] at h
  rcases h with h|h
  · exact ⟨tail e,axis_tail e,h,fun he =>
      Nat.succ_ne_zero _ (((T.simple e).getVert_eq_start_iff ht.le).mp he)⟩
  exact ⟨head e,axis_head e,h,fun he => ht.ne (((T.simple e).getVert_eq_end_iff ht.le).mp he)⟩

theorem inside_ne (e : Link) (i : Fin (T.slots e)) (v : Corner) :
    T.inside e i ≠ T.hub v := by
  intro he
  obtain ⟨w,_,hm,hn⟩ := T.owner e i
  have hh := (T.F w).contained _ _ hm
  rw [he] at hh
  have hw := T.B.unique hh (T.F v).inside
  exact hn (he.trans (congrArg _ hw.symm))

theorem same_link (e f : Link) (i : Fin (T.slots e)) (j : Fin (T.slots f))
    (h : T.inside e i = T.inside f j) : e = f := by
  obtain ⟨v,hv,hm,hn⟩ := T.owner e i
  obtain ⟨w,hw,hk,_⟩ := T.owner f j
  rw [← h] at hk
  have he := T.B.unique ((T.F v).contained _ _ hm) ((T.F w).contained _ _ hk)
  subst w
  have hh : hue e = hue f := by
    by_contra hd
    exact hn ((T.F v).meet _ _ hd _ hm hk)
  exact hv.symm.trans ((congrArg (axis v) hh).trans hw)

end Routing
end
end HG.KNRS.Tetra
