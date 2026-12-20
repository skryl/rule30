import Rule30.LampStopBorrowToggleContactOctetFieldRollMarker

/-!
The third arithmetic result is a one-hot choice. With all three
initial western bits high, 4k+1 cycles select input 00, and 4k+3
cycles select 11. The same input at two different public delays
therefore has two possible output functions.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def count (c : Bool) (k : Nat) := 4*k+2*c.toNat+1
def date (c : Bool) (k : Nat) := time (count c k)
def pick (c x y : Bool) := (x == c) && (y == c)
def rail (x y : Bool) : Data := ⟨x,y,false,true,false,false⟩
def Prepared (w : Row) := w (-1)=true ∧ w (-2)=true ∧ w (-3)=true

variable {w v : Row} {p : Data} {x y c : Bool} {k : Nat}

theorem Data.four (p : Data) : p.next.next.next.next=p := by
  cases p with
  | mk x y b l h z => revert x y b l h z;decide +kernel

theorem Data.mod4 (p : Data) (k i : Nat) :
    p.run (4*k+i)=p.run i := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ k ih =>
    rw [Nat.mul_succ,show 4*k+4+i=4*k+i+1+1+1+1 by omega,Data.run,
      Data.run,Data.run,Data.run,Data.four,ih]

theorem selected (x y c : Bool) (k : Nat) : ((rail x y).run (count c k)).z=pick c x y := by
  rw [count,Nat.add_assoc,Data.mod4]
  revert x y c
  decide +kernel

theorem Prepared.input (h : Prepared w) (x y : Bool) :
    load w false x y=rail x y := by
  rw [load,h.1,h.2.1,h.2.2]
  rfl

theorem report (h : Prepared w) (c x y : Bool) (k : Nat) :
    frame (board w false true x y) (date c k) (-3)=pick c x y := by
  have a := atPhase w false x y (count c k)
  rw [h.input] at a
  exact a.read.2.2.2.2.1.trans (selected x y c k)

theorem Fits.reverse (h : Fits v p) (l : p.x=p.y) :
    frame (change v (-2) true) cycle (-3)= !frame v cycle (-3) := by
  rw [h.edit.2.next.read.2.2.2.2.1,h.next.read.2.2.2.2.1]
  exact (by decide +kernel : ∀x y b l h z : Bool,let q : Data := ⟨x,y,b,l,h,z⟩
    x=y → q.mark.next.z= !q.next.z) p.x p.y p.b p.l p.h p.z l

def previous (c : Bool) (k : Nat) := time (4*k+2*c.toNat)
theorem lastDate (c : Bool) (k : Nat) : date c k=previous c k+cycle := by
  rw [date,count,previous,time,time,Nat.mul_succ,Nat.add_assoc]

theorem forced (h : Prepared w) (c : Bool) (k : Nat) :
    let v := frame (board w false true c c) (previous c k)
    let z := change v (-2) true
    z (-2)= !v (-2) ∧ (∀r,r≠ -2 → z r=v r) ∧ frame z cycle (-3)=false := by
  let n := 4*k+2*c.toNat
  have a := atPhase w false c c n
  rw [h.input] at a
  have u := (rail c c).inputs n
  have j := a.reverse (u.1.trans u.2.symm)
  have d : frame (phase w false c c n) cycle (-3)=true := by
    have e := report h c c c k
    rw [lastDate,Ruler.add,show pick c c c=true by cases c <;> rfl] at e
    exact e
  rw [d] at j
  refine ⟨?_,?_,j⟩
  · simp [change,HiddenTile.Relay.put]
  intro r g
  simp [change,HiddenTile.Relay.put,g]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
