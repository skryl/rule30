import Rule30.ForwardLoomBobbinExactResult

/-! A computed output can start either of two arbitrary X/Y programs.
From the handoff onward the whole ordinary source tape and every
command coincide with an independent run of the chosen program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact
open HiddenTile.Ivy.Fifo (Word line tick table)
open Action (Gate)

def image (u : Word) : State :=
  ⟨0,(u.map fun b=>if b then 1 else 2)++[3]⟩

theorem image.eq (u : Word) : children (image u).ones=load u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have e : (image (x::u)).ones=(if x then 1 else 2)::(image u).ones := rfl
    rw [e,children,List.flatMap_cons,←children,ih,load,load,List.flatMap_cons,
        List.append_assoc]
    cases x <;> rfl

def options (x y : Word) := Ends.mk (image x) (image y)

def start (z : Ends) (u : Word) (gs : List Gate) :=
  stamp (install z u gs) (steps u gs+1)

theorem launch (z : Ends) (u : Word) (gs : List Gate) :
    phase (start z u gs)=(z.pick (outcome u gs)).write ∧
    line source (install z u gs) (start z u gs)=children (z.pick (outcome u gs)).ones := by
  rw [start,stamp,←scan.write,←read,produced,complete]
  exact ⟨rfl,rfl⟩

theorem after {t : Nat} {w v : Word} (a : phase t=0) (h : line source w t=v)
    (k : Nat) : phase (t+k)=phase k ∧ line source w (t+k)=line source v k := by
  induction k with
  | zero => exact ⟨a,h⟩
  | succ k ih =>
    have f : table source (t+k)=table source k := congrArg birth ih.1
    rw [←Nat.add_assoc,phase.add,phase.add,ih.1,tick,tick _ v,f,ih.2]
    exact ⟨rfl,rfl⟩

theorem continuation (x y u : Word) (gs : List Gate) (k : Nat) :
    let z := options x y
    let next := if outcome u gs then y else x
    phase (start z u gs+k)=phase k ∧
    line source (install z u gs) (start z u gs+k)=line source (load next) k := by
  let z := options x y
  have e : z.pick (outcome u gs)=image (if outcome u gs then y else x) := by
    cases outcome u gs <;> rfl
  have h := launch z u gs
  rw [e,image.eq] at h
  exact after (t:=start z u gs) h.1 h.2 k

theorem delegated (x y u : Word) (gs : List Gate) :
    (∃t,line source (install (options x y) u gs) t=[]) ↔
      (∃t,line source (load (if outcome u gs then y else x)) t=[]) := by
  let z := options x y
  constructor
  · rintro ⟨t,h⟩
    have f := blank _ t (start z u gs) h
    rw [Nat.add_comm] at f
    exact ⟨t,(continuation x y u gs t).2.symm.trans f⟩
  rintro ⟨k,e⟩
  exact ⟨_,(continuation x y u gs k).2.trans e⟩

theorem arbitrary (x y u : Word) (gs : List Gate) :
    (∃t,line source (install (options (code x) (code y)) u gs) t=[]) ↔
      (∃t,line source (if outcome u gs then y else x) t=[]) := by
  rw [delegated]
  cases outcome u gs
  · exact Fifo.equivalent x
  exact Fifo.equivalent y

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
