import Rule30.CompassQueueFastFilm
import Rule30.CompassQueueFlareLateParse

/-! Two genuine writes on inputs 101 and 011. Their first
generated words are 10 and 00 at the same address. The time
formula uses the three consumed symbols and remaining length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state)
open Fast (raw shape)
open Watched.Control.Motion.Vault (Ray.walk)

def program : CTS.Program where
  size := 4
  positive := by decide
  rules i := if i.val=0 then [true] else if i.val=3 then [] else [false]

def target : Plan.Target where
  prog := program
  mark := ⟨3,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else if i.val=3 then [] else [false]).length≤2
    split
    · decide
    split <;> decide

def input (b : Bool) := [b,!b,true]
def generated (b : Bool) := [b,false]
def out (w : Word) :=
  if w.length<3 then [] else w.drop 3++Focus.batch program 0 (w.take 3)
def count (w : Word) :=
  if w.length<3 then 512-launch 0 w else Focus.duration program (w.take 3) (w.length-3)
def ticks (w : Word) := 2*count w

variable (w : Word) (b : Bool)

theorem written : out (input b)=generated b := by cases b <;> rfl

theorem time : ticks (input b)=if b then 39090 else 37014 := by cases b <;> decide

theorem marked :
    target.marked (state program w 3) ↔ (out w).head?=some true := by
  by_cases e : w.length<3
  · rw [out,if_pos e]
    unfold Plan.Target.marked
    cases w with
    | nil => decide
    | cons a w =>
      cases w with
      | nil => cases a <;> decide
      | cons c w =>
        have h : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at e;omega)
        rw [h]
        cases a <;> cases c <;> decide
  have l : (w.take 3).length=3 := by rw [List.length_take];omega
  have h := Focus.complete program (w.take 3) (w.drop 3)
  rw [List.take_append_drop,l,Focus.address,l] at h
  rw [state,h,out,if_neg e]
  exact ⟨fun g => g.2,fun g => ⟨rfl,g⟩⟩

theorem age : launch 0 w+count w=launch 9 (out w) := by
  rw [count,out]
  split
  · rename_i e
    have h := (Queue.range 0 w).2
    have a : launch 0 w≤2^9 := Nat.le_trans h (Nat.pow_le_pow_right
      (by decide : 0<(2:Nat)) (by unfold Queue.limit;omega))
    change launch 0 w+(512-launch 0 w)=512
    omega
  rename_i e
  have h := Focus.stamp program (w.take 3) (w.drop 3)
  rw [List.take_append_drop,Focus.address,List.length_take,List.length_drop,
    show min 3 w.length=3 by omega] at h
  exact h

def signal (w : Word) := decide ((out w).head?=some true)
def high (b : Bool) := if b then 0x1c4682f else 0x1c4682e
def upper (w : Word) := Ray.walk 0x1c4680f (2*(launch 0 w%2048))

theorem index (u : Word) :
    launch 9 u%2048=if u.head?=some true then 1536 else 512 := by
  have a := Key.digits 9 u
  change launch 9 u%2048=512+(if u.head?=some true then 1024 else 0) at a
  rw [a]
  split <;> rfl

private theorem plus (x t n : Nat) :
    Ray.walk x (t+n)=Ray.walk (Ray.walk x t) n := by
  induction n with
  | zero => rw [Nat.add_zero];rfl
  | succ n ih => rw [←Nat.add_assoc,Ray.walk,ih];rfl

set_option maxRecDepth 20000 in
theorem cycle : Ray.walk 0x1c4680f 4096=0x1c4680f :=
  Fast.Film.verify (w:=25) (n:=13) (by decide +kernel)

private theorem wrap (t : Nat) :
    Ray.walk 0x1c4680f (2*t)=Ray.walk 0x1c4680f (2*(t%2048)) := by
  have h (q : Nat) : Ray.walk 0x1c4680f (4096*q)=0x1c4680f := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,plus,ih,cycle]
  rw [show 2*t=4096*(t/2048)+2*(t%2048) by omega,plus,h]

set_option maxRecDepth 20000 in
theorem arrival : Ray.walk (upper w) (ticks w)=high (signal w) := by
  rw [upper,←wrap,←plus,ticks,←Nat.mul_add,age,wrap,index,signal]
  split
  · rename_i h
    rw [decide_eq_true h]
    exact Fast.Film.verify (w:=25) (n:=12) (by decide +kernel)
  rename_i h
  rw [decide_eq_false h]
  exact Fast.Film.verify (w:=25) (n:=12) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
