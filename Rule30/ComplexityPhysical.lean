import Rule30.BobbinLogicTailPrimeX
import Rule30.BobbinLogicTailPrimeZ
import Rule30.ComplexityTap

/-!
A five-cycle and a three-cycle on one common passive clock.
Each instruction works for all five possible entering profiles.
The final equation holds on a single unmodified binary Rule 30 orbit.
-/
namespace Rule30.Complexity.Actions

open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Prime

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem ygate (i : Cell) :
    Trio.Panel (pattern i) (pattern (yp i)) (tape Y) (span Y) (yg i) := by
  have e := (zgate i).follow (xgate (zp i))
  have p : ∀j : Cell,xp (zp j)=yp j ∧ zg j+xg (zp j)=yg j := by decide +kernel
  have f : (fun s => tape Z (tape X s))=tape Y := by
    funext s
    exact (tape_append Z X s).symm
  rw [(p i).1,(p i).2,f,←span_append] at e
  exact e

theorem gate (g : Gate) (i : Cell) :
    Trio.Panel (pattern i) (pattern (perm g i)) (tape (field g)) (size g) (gain g i) := by
  rw [←field_width]
  cases g
  · exact xgate i
  · exact ygate i

theorem issue (w : List Gate) (i : Cell) :
    Trio.Panel (pattern i) (pattern (run w i)) (layout w) (width w) (pulses w i) := by
  induction w generalizing i with
  | nil => exact Trio.Logic.idle (pattern i)
  | cons g w ih =>
    have f : layout (g::w)=(fun s => tape (field g) (layout w s)) := by
      funext s
      exact tape_append _ _ _
    rw [f,run,width,pulses]
    exact (gate g i).follow (ih (perm g i))

theorem physical (w : List Gate) :
    Rule30.run (board w) (12*pulses w 2+2)
      (↑(12*pulses w 2+2:Nat) - ↑(11+width w:Nat)) = decide (run w 2 = 2) :=
  finish w (issue w 2)

end Rule30.Complexity.Actions
