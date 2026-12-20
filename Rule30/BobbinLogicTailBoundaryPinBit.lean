import Rule30.BobbinLogicTailBoundaryPin

/-! One unchanged receiver per phase. Its very first raw cell is the
command bit. Seven ticks later a single raw low is exactly the joint
high-and-armed gate. The four-state register then returns. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPin
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
abbrev Code4 := Fin 4

variable {x s : Tape} {n : Nat} {i : Code4} {b : Bool}

def encode : Code4 → Bits
  | 0 => (true,false)
  | 1 => (false,false)
  | 2 => (false,true)
  | _ => (true,true)

def first (i : Code4) := ((label (encode i)).take 7).reverse
def low (x : Tape) (n : Nat) := !steps x 7 (n+6)

theorem sensorCell (f : Mark x n (label (encode i))) (d : drop x n=load b s) :
    low x n=(b && decide (i=0)) := by
  have v := (Live.split (x:=x) (n:=n) (u:=first i) (a:=(label (encode i)).drop 7)
    (by unfold first;rw [List.reverse_reverse,List.take_append_drop];exact f.future)).1
  have g : ∀j : Code4,(first j).length=7 := by decide
  rw [At,g] at v
  obtain ⟨w,_⟩ := Stage.unpack d
  have e := fillLocalMany (x:=drop x n) (y:=(head b).testBit) w (first i) 6 (by decide)
  change (!drop (steps x 7) n 6)=_
  rw [Repeat.before,v,e,Repeat.many_ok]
  exact (show ∀b : Bool,∀i : Code4,(!((Repeat.manyBits (first i) (head b)).testBit 6))=
    (b && decide (i=0)) by decide +kernel) b i

abbrev Phase := Rule30.ForwardLoom.Bobbin.Fifo.Digit
def cleanup (p : Phase) : List Gate :=
  if p=4 then [.cycle,.merge,.cycle,.cycle,.turn]
  else [.turn,.cycle,.read,.read,.read]

theorem count (p : Phase) : (cleanup p).length=5 := by decide +revert

theorem select (p : Phase) (b : Bool) (i : Code4) :
    enter (cleanup p) (choose b (encode i))=
      encode (Fifo.Return.Calls.Tail.Boundary.Four.table p b i) := by
  decide +revert +kernel

def slot (p : Phase) (b : Bool) (s : Tape) := load b (chain (cleanup p) s)

theorem selectPin (p : Phase) (b : Bool) (s : Tape) (j : Nat) :
    slot p b s j=if j=0 then b else slot p false s j := pin b _ j

theorem input (p : Phase) (d : drop x n=slot p b s) : x n=b := by
  have h := congrFun d 0
  rw [selectPin] at h
  exact h

theorem step (p : Phase) (hn : 2≤n) (f : Mark x n (label (encode i)))
    (d : drop x n=slot p b s) :
    x n=b ∧ low x n=(b && decide (i=0)) ∧
    Mark (steps x 523) (n+783)
      (label (encode (Fifo.Return.Calls.Tail.Boundary.Four.table p b i))) ∧
    drop (steps x 523) (n+783)=s := by
  have r := run (s:=chain (cleanup p) s) b hn f d
  have a := drive (cleanup p) (by omega) r.1 r.2
  dsimp only at a
  rw [count,select,←steps_add,Nat.add_assoc] at a
  exact ⟨input p d,sensorCell (s:=chain (cleanup p) s) (b:=b) f d,a⟩

end Field.Pair.BoundaryPin

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
