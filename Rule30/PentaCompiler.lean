import Rule30.PentaScan
import Rule30.PentaWalk

/-! The controller runs without an instruction limit. Every legal
nonempty round costs a strictly positive number of high commands. -/
namespace Rule30.Penta
variable {α : Type} [DecidableEq α]
variable {c : Controller α} {w z : List α}

def start (S : List α) (c : Controller α) (w : List α) : State :=
  ⟨0,encode S c w⟩

theorem nonempty (S : List α) (c : Controller α) (e : w≠[]) :
    (start S c w).ones≠[] := by
  cases w with
  | nil => contradiction
  | cons a w =>
    change encode S c (a::w)≠[]
    intro f
    have g := congrArg List.length f
    simp only [encode,List.flatMap_cons,frame,List.length_append,List.length_cons,List.length_nil] at g
    omega

theorem Cycle.execute (S : List α) (all : ∀a,a∈S) (l : Legal c) (h : Cycle c w z) :
    ∃n,walk (program S c) (start S c w) n=start S c z ∧
      (start S c w).ones.length≤n := by
  let P := program S c
  let s := start S c w
  obtain ⟨q,x,u,y,m,f,g⟩ := h.scan S all l
  have r := m.run (loop S q)
  have k : s.ones.length≤date P s (ambient S q).length :=
    dateBound _ _ (signal q++idle S).length
  refine ⟨date P s (ambient S q).length+u.length,?_,Nat.le_trans k (Nat.le_add_right ..)⟩
  rw [walk.add,atDate]
  change walk (program S c) (turns (program S c) (start S c w) _) _=_
  rw [start,r,prefixRun,f,start,g]
  rfl

theorem Reaches.execute (S : List α) (all : ∀a,a∈S) (l : Legal c)
    (h : Reaches c w z) :
    ∃n,walk (program S c) (start S c w) n=start S c z := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step f _ ih =>
    obtain ⟨n,e,_⟩ := f.execute S all l
    obtain ⟨m,d⟩ := ih
    exact ⟨n+m,by rwa [walk.add,e]⟩

def Progress (c : Controller α) (w : List α) :=
  ∀v,Reaches c w v → v≠[] → ∃z,Cycle c v z

theorem stopped (S : List α) (all : ∀a,a∈S) (l : Legal c)
    (go : Progress c w) (t : Nat) (h : (walk (program S c) (start S c w) t).ones=[]) :
    Reaches c w [] := by
  induction t using Nat.strongRecOn generalizing w with
  | ind t ih =>
    by_cases a : w=[]
    · rw [a];exact .refl _
    obtain ⟨v,f⟩ := go w (.refl _) a
    obtain ⟨m,g,p⟩ := f.execute S all l
    have u : 0<(start S c w).ones.length := List.length_pos_iff.mpr (nonempty S c a)
    refine .step f ?_
    by_cases b : t≤m
    · have j := empty (program S c) _ h (m-t)
      rw [←walk.add,Nat.add_sub_of_le b,g] at j
      by_cases y : v=[]
      · rw [y];exact .refl _
      exact False.elim (nonempty S c y (by rw [j,h]))
    refine ih (t-m) (by omega) (fun z p => go z (.step f p)) ?_
    rw [←g,←walk.add,Nat.add_sub_of_le (by omega)]
    exact h

theorem compiler (S : List α) (all : ∀a,a∈S) (l : Legal c) (go : Progress c w) :
    drains (program S c) (start S c w) ↔ Reaches c w [] := by
  rw [equivalent]
  constructor
  · rintro ⟨t,h⟩
    exact stopped S all l go t h
  intro h
  obtain ⟨n,f⟩ := h.execute S all l
  exact ⟨n,by rw [f];rfl⟩

end Rule30.Penta
