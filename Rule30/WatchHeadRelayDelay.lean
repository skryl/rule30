import Rule30.WatchHeadRelayMeasure

/-!
The large part of a delay consists of the pop pattern and
one count copied at a scale determined by the old terminal.
The small correction is a difference of two crossing offsets.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open HeadRom (launch cost duration slot count span)
open HeadBeacon (paste)

def wait (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :=
  cadence p u*(cost j b w+duration (j+1) w (emit p j b))
def elapsed (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :=
  wait p u j b w+offset (length p) (j+1)-offset (length p) j

theorem splitTime (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    wait p u j b w=
      2^paste (base p u j (b::w))*count w (emit p j b)+
      2^origin p u j*(31-HeadRom.digit b w.head?) := by
  have e : paste (base p u j (b::w))=origin p u (HeadRom.slot (j+1) w) := by
    rw [base,HeadBeacon.offset (padding p u j)]
    unfold HeadRom.slot origin;omega
  rw [e,wait,duration,cost,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,
    shifted,shifted,Nat.add_comm]

theorem fits (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    wait p u j b w<2^(paste (base p u j (b::w))+span (emit p j b)) := by
  rw [splitTime]
  exact HeadBeacon.rangeBound (padding p u j) b w _

theorem timing (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (i : Nat) :
    (wait p u j b w).testBit i=
      HeadBeacon.timingBit (base p u j (b::w)) (count w (emit p j b)).testBit i := by
  rw [splitTime]
  exact HeadBeacon.pattern (padding p u j) b w _ _

theorem sufficientTime (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    cadence p u+span (emit p j b)≤wait p u j b w := by
  have a := (HeadRom.popRank j b w).1
  have g := HeadRom.sizeBound (j+1) w (emit p j b)
  have l : 0<cadence p u := by rw [two];exact Nat.two_pow_pos _
  rw [wait,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ a) (Nat.le_trans g (Nat.le_mul_of_pos_left _ l))

theorem progress (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    span (emit p j b)<elapsed p u j b w := by
  have := sufficientTime p u j b w
  have := short p u j
  unfold elapsed;omega

theorem elapsedEq (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    elapsed p u j b w+offset (length p) j=
      wait p u j b w+offset (length p) (j+1) := by
  have := short p u j
  have := sufficientTime p u j b w
  unfold elapsed;omega

theorem nextTime (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    age p u j (launch j (b::w))+elapsed p u j b w=
      age p u (j+1) (launch (j+1) (w++emit p j b)) := by
  have g := elapsedEq p u j b w
  have e : cadence p u*launch j (b::w)+wait p u j b w=
      cadence p u*launch (j+1) (w++emit p j b) := by
    rw [wait,←Nat.mul_add,←Nat.add_assoc,(HeadRom.popRank ..).2.2,HeadRom.appended]
  unfold age;omega

theorem transition (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    Ruler.frame (row p u j (b::w)) (elapsed p u j b w)=row p u (j+1) (w++emit p j b) := by
  rw [row,row,view,view,←Ruler.add,nextTime]

end Rule30.HeadRelay
