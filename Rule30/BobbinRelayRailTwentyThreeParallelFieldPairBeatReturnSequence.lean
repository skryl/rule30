import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnAction

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Compose a finite sequence of physically carried decisions. Neither the site nor the time of the next test depends on a computed value. Reassigning just the generated XOR cell sends the new bit through every remaining action.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

namespace Sequence

variable {h : Bool}

def output : List Action → Bool → Bool
  | [],b => b
  | a::w,b => output w (a.next b)

def size : List Action → Nat
  | [] => 0
  | a::w => a.rays+size w

def ticks : List Action → Nat
  | [] => 0
  | a::w => a.clock+ticks w

def stock : List Action → Tape → Tape
  | [],s => s
  | a::w,s => a.stock (stock w s)

theorem append (u v : List Action) : stock (u++v) s=stock u (stock v s) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,stock,stock,ih]

theorem run (w : List Action) (hn : 2≤n) (f : Running x n 0 h) (d : drop x n=stock w s) :
    Running (steps x (ticks w)) (n+size w) 0 (output w h) ∧
    drop (steps x (ticks w)) (n+size w)=s := by
  induction w generalizing x n h with
  | nil => exact ⟨f,d⟩
  | cons a w ih =>
    rw [stock] at d
    obtain ⟨_,_,y,e,_⟩ := a.step hn f d
    rw [ticks,steps_add,size,←Nat.add_assoc,output]
    exact ih (by omega) y e

theorem assign (a : Action) (w : List Action) (hn : 2≤n) (f : Running x n 0 h)
    (d : drop x n=stock (a::w) s) (z : Bool) :
    let x' := RingScan.replace (steps x (96*a.date+21)) (a.cut n+23) z
    let y := steps x' (171+ticks w)
    Running y (n+size (a::w)) 0 (output w z) ∧ drop y (n+size (a::w))=s := by
  rw [stock] at d
  obtain ⟨v,e⟩ := a.assign hn f d z
  dsimp only
  rw [steps_add,size,←Nat.add_assoc]
  exact run w (by omega) v e

theorem marker (hn : 2≤n) (f : Running x n 0 h) : steps x 6 (n-1)=h :=
  Field.stored (by rw [Nat.sub_add_cancel (by omega)];exact f.mark)

theorem source (a : Action) (hn : 2≤n) (f : Running x n 0 h) (d : drop x n=a.stock s) :
    steps x 450 (n+659)=a.bit h := by
  rw [Action.stock,route,Field.pack,Field.pack,Field.pack] at d
  have y := (elapsed (Field.advance h a.u a.v) hn f d).mark
  rw [(spans _ _).2.2.2] at y
  rw [show 450=444+6 by decide,steps_add]
  exact Field.stored (n:=n+659) y

theorem through (a : Action) (w : List Action) (hn : 2≤n) (f : Running x n 0 h)
    (d : drop x n=stock (a::w) s) (z : Bool) :
    let x' := RingScan.replace (steps x (96*a.date+21)) (a.cut n+23) z
    steps x' (171+ticks w+6) (n+size (a::w)-1)=output w z := by
  dsimp only
  rw [steps_add]
  exact marker (by omega) (assign a w hn f d z).1

end Sequence

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
