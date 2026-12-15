import Rule30.ForwardLoomSelectReturn
import Rule30.ForwardLoomPhaseErase

/-! Erasing the high head of the unmarked generated data
command can either suppress or create the later physical alarm. -/
namespace Rule30.SparseTag.Select
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (d : Nat) (xs : Line)

def altered : Row := fun i => edit d xs true (i+↑(station d xs).ticks)

theorem rightmost :
    Rightmost (altered d xs) ((clock d xs true).row (age d xs))
      ((clock d xs true).tap (address d xs+1)) := by
  have h (i : Int) : (clock d xs true).row (age d xs) i=
      run (start d xs true) (station d xs).ticks (i+↑(station d xs).ticks) := by
    rw [Clock.row,Ruler.frame,(actual d xs true).1]
    rfl
  have a := (actual d xs true).2.1
  constructor
  · rw [altered,h,a]
    exact (single ..).mpr rfl
  intro i hi
  rw [altered,h]
  exact Classical.byContradiction fun e => by
    have := (single ..).mp e
    omega

theorem noHigh (i : Nat) (v : Bits) :
    (clock d xs true).parse (altered d xs) i (true::v)=false := by
  have a : (clock d xs true).E+age d xs=launch (address d xs) (payload xs true) :=
    arrival d xs
  rw [payload] at a
  exact Clock.erased a (rightmost d xs) i v

theorem diagnostic (n : Nat) :
    let x := field (n+1) n
    let y := field n (n+1)
    detector.eventually (start d x true) ∧ ¬detector.eventually (edit d x true) ∧
    ¬detector.eventually (start d y true) ∧ detector.eventually (edit d y true) := by
  have h := bothDirections d true n
  dsimp only
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  decide

end Rule30.SparseTag.Select
