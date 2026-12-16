import Rule30.QueueDialQueue
import Rule30.CompassQueueFastFilm

/-! A cyclic tag program on four literal requests. The final
generated zero can be read at two different commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
open Compass.Pulse (Word)
open Flare.Focus.Path (live plus)

def machine : CTS.Program := ⟨2,by decide,fun i =>
  if i.val=0 then [true,false] else [false]⟩
def tape (x y : Bool) : Word :=
  if x then [false,true,y] else [false,false,!y,y]
def start (x y : Bool) := CTS.initial machine (tape x y)
def state (x y : Bool) (i : Nat) := iterateSource CTS.next (start x y) i
def elapsed (x y : Bool) := Binary.elapsed machine (tape x y)
def command (x : Bool) : Nat := if x then 3 else 4
def readTime (x : Bool) : Nat := if x then 33 else 61
def emptyTime (x : Bool) : Nat := if x then 57 else 109

variable (x y : Bool)

theorem generated (q : x≠y) :
    (state x y (if x then 1 else 3)).tape.head?=some true ∧
    (state x y (if x then 2 else 4)).tape=
      (tape x y).drop (if x then 2 else 4)++[false] ∧
    (state x y (command x)).tape=[false] ∧ elapsed x y (command x)=readTime x ∧
    (state x y (command x+1)).tape=[] ∧ elapsed x y (command x+1)=emptyTime x := by
  cases x <;> cases y <;> simp at q <;> decide +kernel

private theorem persists {s : CTS.Config machine} (q : CTS.halted s) (n : Nat) :
    CTS.halted (iterateSource CTS.next s n) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at q
      rw [q];rfl
  induction n with
  | zero => exact q
  | succ n ih => rw [iterateSource,e];exact ih

theorem first (q : x≠y) : live machine (tape x y) (command x+1) := by
  intro i h a
  have b := persists a (command x-i)
  rw [Flare.Focus.Path.state,←plus,show i+(command x-i)=command x by omega] at b
  change (state x y (command x)).tape=[] at b
  rw [(generated x y q).2.2.1] at b
  contradiction

theorem cycle (n : Nat) :
    (state x x (2+2*n)).tape=[true,false] ∧
    (state x x (2+2*n+1)).tape=[false,true,false] := by
  have a : state x x (2+2*n)=state x x 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,state,plus,←state,ih,state,←plus]
      cases x <;> rfl
  have b : state x x (2+2*n+1)=state x x 3 := by
    rw [state,plus,←state,a,state,←plus];rfl
  rw [a,b]
  cases x <;> exact ⟨rfl,rfl⟩

theorem forever (i : Nat) : ¬CTS.halted (state x x i) := by
  intro h
  have a := persists h (2+i)
  rw [state,←plus,show i+(2+i)=2+2*i by omega] at a
  change (state x x (2+2*i)).tape=[] at a
  rw [(cycle x i).1] at a
  contradiction

theorem verdict : Halts CTS.next CTS.halted (start x y) ↔ x≠y := by
  constructor
  · rintro ⟨i,h⟩ rfl
    exact forever x i h
  intro q
  exact ⟨command x+1,(generated x y q).2.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
