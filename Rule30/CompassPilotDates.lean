import Rule30.CompassPilotMachine

/-!
Actual clock dates. The script releases a digit one tick after its
last sample. There is space for the control input before any sample
of the next digit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Queue (Panel)
open Plan (pilot)

def endOf (q : Panel) (k : Nat) := date q k (2^k)+1

theorem spanPos (q : Panel) (k : Nat) : 0<span q k :=
  Nat.mul_pos (q.e.positive _) (Nat.two_pow_pos _)

theorem endTime (q : Panel) (k : Nat) : endOf q k=7*span q k+1 := by
  rw [endOf,←(traversed _ _ _ (Nat.le_refl _)).1,begin]
  unfold span;omega

theorem room (q : Panel) (k : Nat) : endOf q k<date q (k+1) 0 := by
  rw [endTime,spacing,begin]
  have := spanPos q k
  omega

theorem orderedEnd (q : Panel) {k l : Nat} (h : k<l) : endOf q k<endOf q l := by
  have a := gap q h (Nat.le_refl _)
  have := spanPos q l
  rw [begin] at a
  rw [endTime _ l,endOf]
  omega

theorem initial (q : Panel) (k : Nat) (h : q.e.site=0) :
    4*↑(span q k)≤route q k 0 ∧ route q k 0≤↑(date q k 0) := by
  have p := (q.e.bounds (q.i+k)).2
  rw [HeadContact.Train.spacing,Nat.pow_add,←Nat.mul_assoc q.e.period] at p
  rw [route,begin,Tally.Board.tap,HeadContact.Train.ray,h]
  unfold span Tally.Board.P HeadContact.Train.spacing
  omega

theorem reachableRing :
    15≤route HeadPilot.q 0 0 ∧
      route HeadPilot.q 0 0-15≤↑(date HeadPilot.q 0 0)-1 := by
  have a := initial HeadPilot.q 0 rfl
  have b : span HeadPilot.q 0=32 := rfl
  omega

def ringDate : Nat → Nat
  | 0 => 1
  | n+1 => endOf HeadPilot.q (4*n+2)

def queueDate (n : Nat) := endOf (Queue.panel pilot.prog) (3*n+2)

theorem ringOrder {i j : Nat} (h : i<j) : ringDate i<ringDate j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      rw [ringDate,ringDate,endTime]
      have := spanPos HeadPilot.q (4*j+2)
      omega
    | succ i => exact orderedEnd HeadPilot.q (by omega : 4*i+2<4*j+2)

theorem queueOrder {i j : Nat} (h : i<j) : queueDate i<queueDate j :=
  orderedEnd _ (by omega : 3*i+2<3*j+2)

end Rule30.Rotor.Front.Pair.Compass.Pilot
