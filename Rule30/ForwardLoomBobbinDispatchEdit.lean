import Rule30.ForwardLoomBobbinDispatchBridge

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

open Quick.Seven.Library.Steer.Back (repair restore)

/-! A one-cell diagnostic edit. The upstream orbit y is just a
proof witness for the portion from tick i+32 onward. -/

def replaceWrite (x : Row) (i : Nat) (j : Int) (b : Bool) :=
  Quad.Glider.Courier.set (run x (i+32)) (j-1+↑(i+32:Nat)) b
def witness (x : Row) (i : Nat) (j : Int) (b : Bool) :=
  repair x (i+32) (j-1+↑(i+32:Nat)) (replaceWrite x i j b)
def splice (x : Row) (i : Nat) (j : Int) (b : Bool) (s : Nat) :=
  if s<i+32 then run x s else run (replaceWrite x i j b) (s-(i+32))

variable {T i : Nat} {x : Row} {j : Int} {q : Bool} {g : Op} {gs : List Op}

theorem exactWrite (x : Row) (i : Nat) (j : Int) (b : Bool) :
    run (witness x i j b) (i+32)=replaceWrite x i j b := by
  apply (restore _).1
  intro k l
  rw [replaceWrite,Quad.Glider.Courier.set,if_neg (by omega)]

theorem later (x : Row) (i : Nat) (j : Int) (b : Bool) (s : Nat) (l : i+32≤s) :
    splice x i j b s=run (witness x i j b) s := by
  have a := run_add (witness x i j b) (i+32) (s-(i+32))
  rw [Nat.add_sub_of_le l,exactWrite] at a
  rw [splice,if_neg (by omega),a]

theorem shifted (x : Row) (i : Nat) (j : Int) (b : Bool) :
    frame (witness x i j b) (i+32)=
      Quad.Glider.Courier.set (frame (frame x i) 32) (j-1) b := by
  funext k
  rw [←Ruler.add,frame,exactWrite,replaceWrite,Quad.Glider.Courier.set,
    Quad.Glider.Courier.set,frame]
  simp

theorem Timed.substitute (h : Timed x T i j q (g::gs)) (b : Bool) :
    Timed (witness x i j b) T (i+33) (j-48) (g.bias ^^ (g.block || b)) gs := by
  obtain ⟨r,u,v⟩ := h
  rw [List.length_cons] at u v
  unfold contact at u v
  unfold endpoint at v
  constructor
  · rw [show i+33=i+32+1 by omega,Ruler.add,shifted]
    exact r.substitute b
  · unfold contact;omega
  unfold endpoint contact;omega

theorem early {b : Bool} (h : Correct T x b) (s : Nat) (l : s≤T) :
    ¬Flare.lit (run x s) := by
  cases b with
  | false =>
    intro g
    exact Bool.false_ne_true (h.2.symm.trans (h.1.alarm.mp ⟨s,g⟩))
  | true => exact (h.1.firstAlarm h.2).2 s (by unfold Oscillator.delay;omega)

theorem Timed.edit (h : Timed x T i j q (g::gs)) (b : Bool) :
    let answer := result (g.bias ^^ (g.block || b)) gs
    (∃s,Flare.lit (splice x i j b s)) ↔ answer=true := by
  dsimp only
  have a := (h.substitute b).correct
  have e (s : Nat) : Flare.lit (splice x i j b s) ↔ Flare.lit (run (witness x i j b) s) := by
    by_cases l : i+32≤s
    · rw [later _ _ _ _ s l]
    have z := h.time
    have f : s≤T := by rw [List.length_cons] at z;unfold contact at z;omega
    rw [splice,if_pos (by omega)]
    exact iff_of_false (early h.correct s f) (early a s f)
  exact (exists_congr e).trans (a.1.alarm.trans (by rw [a.2]))

end Rule30.ForwardLoom.Bobbin.Dispatch
