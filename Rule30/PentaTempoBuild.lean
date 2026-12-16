import Rule30.PentaTempoPlay

/-! A full implementation of the reporting schedule for any legal
alphabet in which every symbol has exactly two children. -/
namespace Rule30.Penta.Tempo
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {α : Type} [DecidableEq α] (S : List α) (all : ∀a,a∈S)
  (c : Controller α) (l : Legal c) (d : Double c) (m : α → Bool)
variable {h B : Nat} {u v : List α} {w : Word}

include all l d in
theorem plain (k : 0<h) (p : Twin.Plain c h u v)
    (r : Here (directory S c m) w 0 (tape S c u) B) :
    Here (directory S c m) w 0 (tape S c v) (B+A S*h) ∧
    (line (Binary.source (directory S c m)) w (B+A S*h-7)).head?=some (tag m v) := by
  obtain ⟨a,b,q,x,y,ha,hb,t,j,rfl,rfl⟩ := p
  obtain ⟨i,f,g⟩ := feed S m all l d t
  obtain ⟨z,e,s⟩ := feed S m all l d j
  have y' : z=tape S c y := s
  subst z
  have flow := f.join e
  rw [ha,hb,←tapeAdd,←quiet] at flow
  rw [ha] at g
  exact rotate (b:=false) flow g k r

include all l d in
theorem globalStep (k : 0<h) (p : Twin.Global c h u v)
    (r : Here (directory S c m) w 0 (tape S c u) B) :
    Here (directory S c m) w 0 (tape S c v) (B+A S*(2*h)) := by
  obtain ⟨a,b,q,z,x,y,e,ha,hb,t,j,last,ok,rfl,rfl⟩ := p
  obtain ⟨i,f,g⟩ := feed S m all l d t
  obtain ⟨z',s,v'⟩ := feed S m all l d j
  have y' : z'=tape S c y := v'
  subst z'
  have term := frameRun S c m l d q e (all e) ok
  simp only [exit,choice,last,↓reduceIte,Bool.not_true,Bool.and_false] at term
  have flow := (f.join s).join term
  have eq : tape S c [e]=frame S c e := by
    rw [tape,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have eq2 : code S c m false (c.output q e)=tape S c (c.output q e) := rfl
  rw [←eq,←tapeAdd,←tapeAdd,eq2,List.append_assoc i,←tapeAdd,ha,Nat.add_assoc,
    ←Nat.mul_succ,show b.length.succ=2*h from hb] at flow
  rw [ha] at g
  exact (rotate flow g (by omega) r).1

def shape (S : List α) (all : ∀a,a∈S) (c : Controller α) (l : Legal c)
    (d : Double c) (m : α → Bool) : Shape c m where
  P := directory S c m
  F := F S
  A := A S
  tape := tape S c
  width := tapeWidth S c
  positive := positive S
  plain := plain S all c l d m
  global := globalStep S all c l d m

include all l d in
theorem shapeWide : 20*(shape S all c l d m).F ≤ (shape S all c l d m).A := wide S

end Rule30.Penta.Tempo
