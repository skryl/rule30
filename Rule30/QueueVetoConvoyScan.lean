import Rule30.QueueVetoConvoyCode

/-! The second pass over the manufactured words has a different
alignment depending on the initial control bit. Only the first pass
touches the original input. All further data was written by the queue. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192

def first (n : Nat) := 48*(width n+2)
def second (n : Nat) := 48*(2*width n+3)
def pad (b : Bool) := if b then plain zeros else []
def west := plain [false,true,false,false,false,false]
def shiftedA := plain (zeros++[true,false,true,false,false,false])
def shiftedZ := plain (zeros++[true,false,false,false,false,false])
def repeatZ := west++plain [true,false,false,false,false,false]
def rawHigh : Tape := [none,some true]
def rawLow : Tape := [none,some false]
def train (n : Nat) := copies rawHigh (width n)++rawLow
def steady (n : Nat) := west++copies (plain z) (width n+1)

theorem append (b : Bool) (n j k : Nat) :
    current b n (j+k)=after (current b n j) k :=
  Siren.add _ j k

theorem writes (b : Bool) (n : Nat) :
    current b n (first n)=block (pad b++copies (plain a) (width n)++plain z) := by
  have e : batch 0 (plain (prelude b))=pad b := by cases b <;> rfl
  have l : (plain (prelude b)).length=12 := rfl
  have y : batch 0 (plain nextA)=plain a := rfl
  have t : batch 0 (plain nextZ)=plain z := rfl
  rw [show first n=0+(48+(48*width n+48)) by unfold first;omega,append,boot,
    List.append_assoc,Siren.add,dozen _ _ l,e,List.append_assoc,Siren.add,
    sweep _ _ (by rfl),y,List.append_assoc,dozen _ _ (by rfl),t]

theorem positive (n : Nat) : current false n (second n)=block (train n) := by
  have y : batch 0 (plain a)=rawHigh := rfl
  have t : batch 0 (plain z)=rawLow := rfl
  rw [show second n=first n+(48*width n+48) by unfold first second;omega,append,writes]
  change after (block (copies (plain a) (width n)++plain z)) _=_
  rw [Siren.add,sweep _ _ (by rfl),y,dozen _ _ (by rfl),t]
  rfl

theorem shifted (k : Nat) :
    pad true++copies (plain a) k++plain z=copies shiftedA k++(shiftedZ++west) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,copies,List.append_assoc (pad true),List.append_assoc (plain a)]
    rw [List.append_assoc (pad true)] at ih
    rw [List.append_assoc shiftedA,←ih]
    rfl

theorem negative (n : Nat) : current true n (second n)=block (steady n) := by
  have y : batch 0 shiftedA=plain z := rfl
  have t : batch 0 shiftedZ=plain z := rfl
  rw [show second n=first n+(48*width n+48) by unfold first second;omega,append,writes,
    shifted,Siren.add,sweep _ _ (by rfl),y,List.append_assoc,dozen _ _ (by rfl),t,
    steady,copies_tail,List.append_assoc]

theorem restore (n : Nat) : after (block (steady n)) 48=block (steady n) := by
  have f : steady n=repeatZ++(west++copies (plain z) (width n)) := rfl
  have t : batch 0 repeatZ=plain z := rfl
  rw [f,dozen _ _ (by rfl),t,←f,List.append_assoc,steady,copies_tail]

theorem eternal (n j : Nat) :
    current true n (second n+48*j)=block (steady n) := by
  induction j with
  | zero => exact negative n
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,append,ih,restore]

end Rule30.QueueVeto.Convoy
