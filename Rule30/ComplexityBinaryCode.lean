import Rule30.ComplexityHigh
import Rule30.ComplexityQuantified
import Rule30.ComplexityAlarm

/-!
One bit per command, in place of four physical letters. Eight
equal binary slots represent an arbitrary packed letter. They
share a relabeling which fixes the initial state.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}


def name (i : Cell) : Cell := [0,3,2,4,1][i.val]!

def octet : Op → List Bool
  | idle => [true,true,true,false,true,true,true,false]
  | A => [true,true,true,false,false,false,true,false]
  | B => [true,true,true,false,true,false,false,false]
  | C => [false,true,true,false,true,false,true,false]

theorem block (a : Op) (i : Cell) :
    Finger.result (octet a) (name i)=name (act a i) := by
  cases a <;> decide +revert +kernel

def bits (w : List Op) := w.flatMap octet

theorem length (w : List Op) : (bits w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [bits,List.flatMap_cons,List.length_append,←bits,ih,List.length_cons,
      show (octet a).length=8 by cases a <;> rfl,Nat.mul_succ,Nat.add_comm]

theorem product (w : List Op) (i : Cell) :
    Finger.result (bits w) (name i)=name (exec w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [bits,List.flatMap_cons,Finger.result_append,block,←bits,ih,exec]

def erase (w : List Op) := w.filter fun a=>decide (a≠idle)

theorem filtered (w : List Op) (i : Cell) : exec (erase w) i=exec w i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [erase] at * <;> first | exact ih _ | exact ih i

theorem padded {u w : List Op} (h : Holds w b) (e : erase u=erase w) : Holds u b := by
  intro i
  rw [←filtered,e,filtered,h]

theorem label {w : List Op} (h : Holds w b) :
    Finger.result (bits w) 2=if b then 1 else 2 := by
  change Finger.result (bits w) (name 2)=_
  rw [product,h]
  cases b <;> decide +kernel

/-- A literal sequence of bits with no postprocessing of the answer. -/
def raw (v : List Bool) : Row :=
  HiddenTile.Fir.view (Finger.board (v++[false])) (Finger.point (v++[false]))

def clock (n : Nat) := 12+6780*(n+1)

theorem timed (v : List Bool) :
    Rule30.run (raw v) (clock v.length) 0=decide (Finger.result (v++[false]) 2=2) := by
  have e := Finger.physical (v++[false])
  rw [Finger.ticks,List.length_append,List.length_singleton] at e
  rw [raw,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero]
  exact e

theorem read {w : List Op} (h : Holds w b) :
    Rule30.run (raw (bits w)) (clock (8*w.length)) 0=b := by
  rw [←length,timed,Finger.result_append,label h]
  cases b <;> rfl

theorem occurs {w : List Op} (h : Holds w b) :
    detector.eventually (Rotor.Cap.board (bits w)) ↔ b=true := by
  rw [Rotor.Cap.eventually,Rotor.Program.bit,label h]
  cases b <;> decide

end Rule30.Complexity.Packed.Binary
