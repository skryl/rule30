import Rule30.FlareTrackCoincideStride

/-! Individual raw head commands for two five-letter inputs. Both expansions on the long path use the variable rule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Trial

def payload : Word := [false,false,false,false,true]
def input (b : Bool) : Word := [false,false,b,false,false]
def start (b : Bool) := boundary payload (input b)
def endAt (b : Bool) := if b then 424 else 200
def index (b : Bool) := if b then 7 else 0
def date (i : Nat) := 170+32*i
theorem request (b : Bool) (i : Nat) :
    Stride.date payload (input b) i=date i := by
  change 8*(5*5-4+(5-1)*i)+2=170+32*i
  omega

def front (b : Bool) (j : Nat) := (iterateSource CTS.next (start b) j).tape.head?.getD false

def code (b : Bool) (i : Nat) :=
  (front b (date i)).toNat + 2*(front b (date i+10)).toNat + 4*(front b (date i+20)).toNat

def digits (b : Bool) : List Nat := if b then [0,0,1,0,4,5,0,7] else [7]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem values (b : Bool) (i : Nat) (h : i≤index b) :
    code b i=(digits b)[i]?.getD 0 := by
  have a : ∀b,∀i:Fin (index b+1),code b i.val=(digits b)[i.val]?.getD 0 := by decide +kernel
  exact a b ⟨i,by omega⟩

theorem frontBit (b : Bool) (j : Nat) : front b j=true ↔ High (start b) j := by
  rw [front,High]
  cases (iterateSource CTS.next (start b) j).tape.head? <;> simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem expansion (b : Bool) : (High (start b) 109 ↔ b=true) ∧ (High (start b) 309 ↔ b=true) := by
  rw [←frontBit,←frontBit]
  cases b <;> decide +kernel

theorem triple (b : Bool) : Triple (start b) (date (index b)) := by
  rw [Triple,←frontBit,←frontBit,←frontBit]
  have h := values b (index b) (Nat.le_refl _)
  rw [show (digits b)[index b]?.getD 0=7 by cases b <;> decide,code] at h
  revert h
  generalize front b (date (index b))=x
  generalize front b (date (index b)+10)=y
  generalize front b (date (index b)+20)=z
  cases x <;> cases y <;> cases z <;> decide

theorem stops (b : Bool) : Ends (start b) (endAt b) := by
  rw [show endAt b=date (index b)+30 by cases b <;> decide]
  exact Stride.exactDate (P:=payload) (w:=input b) (by decide) (triple b) (by unfold date;omega)

end Trial

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
