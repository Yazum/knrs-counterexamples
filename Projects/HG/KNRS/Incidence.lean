import Projects.HG.KNRS.FamilyEdges

/-! # Incidence lists and conservation equations for arbitrary matching lengths -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

def exits (v : Node) := univ.filter (fun s => src s = v)
def enters (v : Node) := univ.filter (fun s => dst s = v)

theorem inner_incidence (e : Link) (j : Fin (internal e)) :
    exits (inner e j) = {⟨e,j.succ⟩} ∧ enters (inner e j) = {⟨e,j.castSucc⟩} := by
  constructor <;> ext s <;> simp [exits,enters,src_inner,dst_inner]

theorem exits_at (v : Corner) :
    exits (.inl v) = (univ.filter (fun e => tail e = v)).image firstStep := by
  ext ⟨e,i⟩
  change Fin (internal e+1) at i
  cases i using Fin.cases with
  | zero =>
    constructor
    · intro h
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Sum.inl.inj (mem_filter.mp h).2⟩,rfl⟩
    · intro h
      obtain ⟨f,hf,he⟩ := mem_image.mp h
      rw [← he]
      exact mem_filter.mpr ⟨mem_univ _,by rw [src0,(mem_filter.mp hf).2]⟩
  | succ j =>
    constructor
    · intro h
      have := (mem_filter.mp h).2
      rw [src_succ] at this
      cases this
    · intro h
      obtain ⟨f,_,he⟩ := mem_image.mp h
      have hh := congrArg src he
      rw [src0,src_succ] at hh
      cases hh

theorem enters_at (v : Corner) :
    enters (.inl v) = (univ.filter (fun e => head e = v)).image lastStep := by
  ext ⟨e,i⟩
  change Fin (internal e+1) at i
  cases i using Fin.lastCases with
  | last =>
    constructor
    · intro h
      have he : dst (lastStep e) = .inl v := (mem_filter.mp h).2
      rw [dst_last] at he
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Sum.inl.inj he⟩,rfl⟩
    · intro h
      obtain ⟨f,hf,he⟩ := mem_image.mp h
      rw [← he]
      exact mem_filter.mpr ⟨mem_univ _,by rw [dst_last,(mem_filter.mp hf).2]⟩
  | cast j =>
    constructor
    · intro h
      have := (mem_filter.mp h).2
      rw [dst_cast] at this
      cases this
    · intro h
      obtain ⟨f,_,he⟩ := mem_image.mp h
      have hh := congrArg dst he
      rw [dst_last,dst_cast] at hh
      cases hh

theorem corner_exits (v : Corner) :
    exits (.inl v) = ![{firstStep 0,firstStep 2,firstStep 4},
      {firstStep 3,firstStep 5}, {firstStep 1}, ∅] v := by
  have he : ∀ v, univ.filter (fun e => tail e = v) = ![{0,2,4},{3,5},{1},∅] v := by decide
  rw [exits_at,he]
  fin_cases v <;> simp

theorem corner_enters (v : Corner) :
    enters (.inl v) = ![∅,{lastStep 0},{lastStep 2,lastStep 5},
      {lastStep 1,lastStep 3,lastStep 4}] v := by
  have he : ∀ v, univ.filter (fun e => head e = v) = ![∅,{0},{2,5},{1,3,4}] v := by decide
  rw [enters_at,he]
  fin_cases v <;> simp

variable {M : Type} [AddCommGroup M]

def divergence (a : Step → M) (x : Node) :=
  (∑ s ∈ exits x, a s) - ∑ s ∈ enters x, a s

def Conserved (a : Step → M) := ∀ x, divergence a x = 0

theorem inner_div (a : Step → M) (e : Link) (j : Fin (internal e)) :
    divergence a (inner e j) = a ⟨e,j.succ⟩ - a ⟨e,j.castSucc⟩ := by
  rw [divergence,(inner_incidence e j).1,(inner_incidence e j).2,sum_singleton,sum_singleton]

def onPath (b : Link → M) (s : Step) := b s.1

theorem Conserved.paths {a : Step → M} (h : Conserved a) :
    a = onPath (fun e => a (firstStep e)) := by
  funext s
  obtain ⟨e,j⟩ := s
  change a ⟨e,j⟩ = a (firstStep e)
  change Fin (internal e + 1) at j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := h (inner e j)
    rw [inner_div,sub_eq_zero] at he
    exact he.trans ih

theorem corner_div (b : Link → M) (v : Corner) :
    divergence (onPath b) (.inl v) =
      ![b 0 + (b 2 + b 4), b 3 + b 5 - b 0, b 1 - (b 2 + b 5), -(b 1 + (b 3 + b 4))] v := by
  have h (i j : Link) : firstStep i = firstStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg firstStep h⟩
  have k (i j : Link) : lastStep i = lastStep j ↔ i = j :=
    ⟨fun he => congrArg Sigma.fst he, fun h => congrArg lastStep h⟩
  have f (i : Link) : onPath b (firstStep i) = b i := rfl
  have g (i : Link) : onPath b (lastStep i) = b i := rfl
  rw [divergence,corner_exits,corner_enters]
  fin_cases v <;> norm_num [h,k,f,g,Fin.ext_iff]

end HG.KNRS.Tetra.Family
