import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedWord
import Rule30.ComplexityPositive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The clipping, translation and persistent guard all preserve an incoming
assignment-independent stencil of uncomplemented input pins.
-/

namespace Field.Pair.Prime.Capped
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rotor
open Rotor.Cap (detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {α : Type} {x y s : Tape} {n b q e t : Nat}

open Rule30.Complexity

def stencil (p : Nat → Positive.Pin α) (n b e : Nat) (z : Int) : Positive.Pin α :=
  if z < -↑(stop e) then
    if HiddenTile.Restart.under Cap.drive 0 (stop e) Cap.checker z then .o else .z
  else
    let j := -10984+z-↑(Terminal.origin n 2)
    if 0<j then .z
    else if (-j).toNat≤Terminal.extent n b then p (-j).toNat else .z

theorem projection (p : Nat → Positive.Pin α) (a : α → Bool) (n b e : Nat) (z : Int)
    (h : ∀j,steps x 2 j=Positive.load a (p j)) :
    board x n b e z=Positive.load a (stencil p n b e z) := by
  rw [wiring,stencil]
  split
  · split <;> simp_all [Positive.load]
  rw [Terminal.board,RingScan.row]
  dsimp only
  split
  · rfl
  rw [Terminal.clip]
  split
  · exact h _
  rfl

end Field.Pair.Prime.Capped

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
