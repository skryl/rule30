import Rule30.BobbinLogicTailBoundaryPulseSelect
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetPositiveSignal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Four marker values and a fifth state consisting of one pulse plus the last marker. The positive receiver merges exactly states 3 and 4 and preserves four distinct output values. The pulse selector recognizes precisely state 4.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

abbrev pair := BoundaryPulse.Select.pair
abbrev value := BoundaryPulse.Select.value
abbrev Digit := Fin 5
abbrev Map := Digit → Digit
def count (j : Digit) := (value j).toNat
def State (x : Tape) (n : Nat) (j : Digit) := Meter.State x n (count j) (pair j)
def front (j : Digit) := (stack (count j)).reverse ++ label (pair j)

theorem arrive (h : State x n j) : Future x n (front j) := by
  apply h.initial.future.join
  rw [List.length_reverse,stack,train_size]
  exact h.launch.future

theorem pulse (hn : 2≤n) (h : State x n j) (d : drop x n=BoundaryPulse.Select.load s) :
    Mark (steps x 258) (n+386) (register (!value j)) ∧ drop (steps x 258) (n+386)=s :=
  BoundaryPulse.Select.run hn h d

def low : Digit → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 3

def merge : Map
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

theorem rankFour : (∀i j : Digit,merge i=merge j ↔ i=j ∨ (3≤i ∧ 3≤j)) ∧
    (∀k : Digit,merge k<4 ∧ (k<4 → merge (merge k)=k)) := by decide +kernel

theorem erase (hn : 2≤n) (h : State x n j) (d : drop x n=Offset.Positive.load s) :
    State (steps x 83) (n+122) (merge j) ∧ drop (steps x 83) (n+122)=s := by
  have e : ∀j : Digit, pair j=Offset.Positive.encode (low j) ∧
      Offset.Positive.target (value j) (low j)=pair (merge j) ∧ count (merge j)=0 := by
    decide +kernel
  obtain ⟨a,b,c⟩ := e j
  rw [State,a] at h
  obtain ⟨f,g⟩ := Offset.Positive.drive (b:=value j) (i:=low j) hn h d
  rw [b] at f
  rw [State,c]
  exact ⟨⟨rfl,f⟩,g⟩

theorem settle {q : Nat} {u : Trace} {w : List Bool}
    (a : Works u (label (pair j)) w (q+count j))
    (hn : 2≤n) (f : Mark x n u) (d : drop x n=prefixTape w (reserve q s)) :
    State (steps x (12*q)) (n+width w) j ∧ drop (steps x (12*q)) (n+width w)=s := by
  obtain ⟨m,k⟩ := packet a hn f d
  have h : Meter.State x (n+width w) (q+count j) (pair j) := ⟨m,k⟩
  have t : trace (steps x (12*q)) (n+width w) (12*q)=stack q := h.initial.split.1
  exact ⟨h.delay,by rw [Repeat.before,t,endStock d,reserve,Repeat.packed]⟩

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
