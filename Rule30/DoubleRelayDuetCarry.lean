import Rule30.DoubleRelayDuet

/-!
A literal adjacent pair is updated in place in the moving frame.
The low bit complements and the other bit toggles on the carry.
Both the old and the new pair have a high guard at the east.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Two.Feedback Rule30.Packet Routing Routing.Op
set_option Elab.async false

def update (z : Bits) : Bits := (!z.1,z.2 ^^ z.1)
def previous (z : Bits) : Bits := (!z.1,z.2 ^^ (!z.1))
def firstStep : Op := ⟨11,20,296,10⟩
def lastStep : Op := ⟨5,6,39,5⟩
def carry (y : Row) := firstStep.load (lastStep.load y)
def digits (x : Row) : Bits := (x (-320),x (-319))
def Written (x y : Row) := LeftEq (shift x (-320)) y ∧ x (-318)=true
private def len (z : Bits) := if z.1 then 6 else 5
private def mid (z : Bits) := if z.1 then if z.2 then 44 else 12 else if z.2 then 19 else 11

theorem reverse (z : Bits) : previous (update z)=z ∧ update (previous z)=z :=
  by cases z;decide +revert +kernel

theorem modular (z : Bits) : number (update z)=(number z+1)%4 :=
  by cases z;decide +revert +kernel

private theorem safeFirst : firstStep.Safe := by constructor <;> decide +kernel
private theorem safeLast : lastStep.Safe := by constructor <;> decide +kernel

private theorem first (z : Bits) : check firstStep 3 (number z+4) (len z) (mid z) 5 := by
  unfold check;cases z;decide +revert +kernel

private theorem last (z : Bits) : check lastStep (len z) (mid z) 3 (number (update z)+4) 2 := by
  unfold check;cases z;decide +revert +kernel

variable {x y r : Row} {n : Nat}

theorem carryPins (a : Pins x n y) : Pins (carry x) (20+(6+n)) (carry y) :=
  Op.preserve safeFirst (Op.preserve safeLast a)

theorem Open.update (l : Open x (carry y)) :
    Written (run x 16) y ∧ digits (run x 16)=Duet.update (pair x) := by
  have s : 5≤len (pair x) ∧ len (pair x)≤6 := by unfold len;split <;> decide
  obtain ⟨a,v⟩ := advance (y:=lastStep.load y) safeFirst l.1 l.data (first (pair x))
    (by change _+2*11≤20+(3+5);omega)
  obtain ⟨g,t⟩ := advance safeLast a v (last (pair x)) (by change 3+2*5≤6+(_+2);omega)
  rw [←run_add] at g t
  have bits (z : Bits) :
      (number z+4).testBit 0=z.1 ∧ (number z+4).testBit 1=z.2 ∧
      (number z+4).testBit 2=true := by cases z;decide +revert +kernel
  have e := bits (Duet.update (pair x))
  exact ⟨⟨g,(t 2 (by decide)).symm.trans e.2.2⟩,
    Prod.ext ((t 0 (by decide)).symm.trans e.1) ((t 1 (by decide)).symm.trans e.2.1)⟩

theorem Written.data (l : Written x y) :
    Has (shift x (-320)) 0 3 (number (digits x)+4) := by
  have v (z : Bits) :
      (number z+4).testBit 0=z.1 ∧ (number z+4).testBit 1=z.2 ∧
      (number z+4).testBit 2=true := by cases z;decide +revert +kernel
  intro i hi
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact (v (digits x)).1
  · exact (v (digits x)).2.1
  exact (v (digits x)).2.2.trans l.2.symm

theorem Written.other (a : Written x y) (west : ∀ j< -320,r j=x j) (guard : r (-318)=true) :
    Written r y := ⟨fun j hj => (west (j+ -320) (by omega)).trans (a.1 j hj),guard⟩

theorem Written.common (a : Written x y) (b : Written r y) (j : Int) (l : j< -320) : x j=r j := by
  have u := (a.1 (j+320) (by omega)).trans (b.1 (j+320) (by omega)).symm
  rwa [shift,shift,show j+320+ -320=j by omega] at u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
