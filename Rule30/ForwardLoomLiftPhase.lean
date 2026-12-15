import Rule30.ForwardLoomLiftAge

/-! Phase selection for any tape pair separated by a D/E rank
gap at position m, given a positive true-head strobe after J+3
commands. Only m and J are needed for the reference clock. -/
namespace Rule30.SparseTag.Lift
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (seed)

namespace Reference
variable (m J : Nat)

def adjust := (seed program).align (Duel.address J+1)
  (launch (Duel.address J) [true]) (Depth.gap m) (2^(Duel.address J-42*m-3)) (Duel.sense J)
def shift := adjust m J+Depth.gap m
def basis := Focus.age (seed program) (shift m J)

theorem both (l : 42*m+31≤3*J) :
    let c := seed program
    let a := Duel.address J
    c.row (adjust m J+launch a [true]) (c.tap (a+1))=(!Duel.sense J) ∧
    c.row (shift m J+launch a [true]) (c.tap (a+1))=Duel.sense J := by
  have e : 42*m+4+(Duel.address J-42*m-3)=Duel.address J+1 := by unfold Duel.address;omega
  have h : Depth.gap m*2^(Duel.address J-42*m-3)=2^(Duel.address J+1)*134217727 := by
    rw [Depth.gap,show Tuned.gap=2^4*134217727 by decide,←Nat.mul_assoc,←Nat.pow_add,
      Nat.mul_right_comm,←Nat.pow_add,e]
  exact (seed program).pair _ _ _ _ _ _ h (by decide)

theorem calibration (l : 42*m+31≤3*J) (u z : Nat) (w : Bits)
    (a : u+Depth.gap m+z=launch (Duel.address J) (true::w)) :
    let c := basis m J
    let p := c.tap (Duel.address J+1)
    c.row (u+z) p=(!Duel.sense J) ∧ c.row (u+Depth.gap m+z) p=Duel.sense J := by
  dsimp only [basis]
  rw [Focus.aged,Focus.aged,Focus.location,
    show shift m J+(u+z)=adjust m J+(u+Depth.gap m+z) by unfold shift;omega,a,
    Tuned.level J (adjust m J) w,Tuned.level J (shift m J) w]
  exact both _ _ l

end Reference

variable (d : Nat) (xs : Line)
def basis := Reference.basis (2^d-1) (joint d xs)

theorem phase :
    let c := basis d xs
    let p := c.tap (address d xs+1)
    c.row (launch 0 (raw d xs false)+age d xs) p=(!Duel.sense (joint d xs)) ∧
    c.row (launch 0 (raw d xs true)+age d xs) p=Duel.sense (joint d xs) := by
  have h := arrival d xs
  rw [difference] at h ⊢
  rw [Books.payload] at h
  exact Reference.calibration _ _ (lower d xs).2.1 _ _ _ h

end Rule30.SparseTag.Lift
