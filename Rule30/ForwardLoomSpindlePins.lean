import Rule30.ForwardLoomSpindleNandAlarm

/-! Three independent raw input cells. Every other site can be
fixed identically for all eight values, including the suffix to the
east. Five moving spins suffice to enter a protected nine-phase
station. The payload is then returned to stationary slots. -/
namespace Rule30.ForwardLoom.Spindle.Pins
open HiddenTile
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame)
open Fir (view)
open Two.Feedback.Control.Dense (Steps)

def index (s : Slots) := 4*s.a.toNat+s.b.toNat+2*s.c.toNat
def input (s : Slots) := 2876+64*s.a.toNat+s.b.toNat+2*s.c.toNat
def entry (s : Slots) : Phase := [4,5,1,6,7,8,0,3][index s]!
def spins : List Nat := List.replicate 5 327684
def paths (s : Slots) : Steps := [
  [(14,"33133"),(16,"33313"),(18,"33331"),(20,"33313"),(19,"33331")],
  [(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313")],
  [(12,"33331"),(13,"33331"),(14,"33331"),(12,"33331"),(13,"33331")],
  [(13,"33313"),(12,"33331"),(11,"33331"),(11,"33313"),(12,"31333")],
  [(13,"33331"),(12,"31333"),(11,"33313"),(12,"31333"),(12,"33331")],
  [(14,"33313"),(15,"13333"),(14,"33331"),(15,"33331"),(16,"31333")],
  [(13,"33133"),(16,"33331"),(20,"13333"),(21,"33133"),(23,"33133")],
  [(11,"33331"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331")]][index s]!

def start : Feed := fun n => Retry.cmd [4,1,8,23,20][n]!
def gate (f : Feed) : Feed := fun n => if n<5 then start n else f (n-5)
def Ready (x : Row) (f : Feed) (s : Slots) :=
  Stored (view x 30) (batch spins (supply (gate f) 0)) 12 (input s)

def board (f : Feed) (s : Slots) : Row := fun j =>
  if j<30 then batch spins (supply (gate f) 0) (j-30)
  else if j<42 then (input s).testBit (j-30).toNat else false

variable {x : Row} {s : Slots} {f : Feed}

theorem ready (f : Feed) (s : Slots) : Ready (board f s) f s := by
  constructor
  · intro j l
    rw [view,board,if_pos (by omega),show 30+j-30=j by omega]
  intro j l
  rw [view,board,if_neg (by omega),if_pos (by omega),show (30+(0+↑j)-30:Int).toNat=j by omega]

theorem guard : spins.all Holly.guard=true := by
  have h := Holly.safe 0
  rw [show cmds 0=[327684] by rfl] at h
  have a : Holly.guard 327684=true := by simpa only [List.all_cons,List.all_nil,Bool.and_true] using h
  simp [spins,a]

theorem checked (s : Slots) :
    check (width (entry s)) (data (entry s)) spins (paths s) 12 (input s)=true := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem Ready.loaded (g : Ready x f s) : Aligned (run x 65) (gate f) 0 (entry s) := by
  have a := route guard g (checked s)
  have r : frame (view x 30) spins.length=run x 65 := by
    funext j
    rw [frame,show spins.length=5 by rfl,Fir.view_run,view]
    congr 1 <;> omega
  rwa [r] at a

theorem columns (s : Slots) (j : Fin 12) :
    (input s).testBit j.val=
      (if j.val=0 then s.b else if j.val=1 then s.c else if j.val=6 then s.a
       else (2876:Nat).testBit j.val) := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +revert +kernel

theorem Ready.raw (g : Ready x f s) : x 36=s.a ∧ x 30=s.b ∧ x 31=s.c := by
  exact ⟨(g.word 6 (by decide)).symm.trans (columns s 6),
    (g.word 0 (by decide)).symm.trans (columns s 0),
    (g.word 1 (by decide)).symm.trans (columns s 1)⟩

theorem independent (f : Feed) (s t : Slots) (j : Int) (a : j≠36) (b : j≠30) (c : j≠31) :
    board f s j=board f t j := by
  rw [board,board]
  split
  · rfl
  split
  · let u : Fin 12 := ⟨(j-30).toNat,by omega⟩
    change (input s).testBit u.val=(input t).testBit u.val
    have h : u.val≠0 ∧ u.val≠1 ∧ u.val≠6 := by unfold u;dsimp;omega
    simp only [columns,if_neg h.1,if_neg h.2.1,if_neg h.2.2]
  rfl

end Rule30.ForwardLoom.Spindle.Pins
