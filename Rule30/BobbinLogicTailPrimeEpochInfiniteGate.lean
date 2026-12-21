import Rule30.BobbinLogicTailPrimeEpochInfinite

/-!
A recurrent nonlinear update on four ordinary cells. This is a fixed
recurrence on the same four rays, with all initial values available.
There is no externally supplied sequence of gates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def transition (s : Tape) :=
  (!s 0, s 1 ^^ s 0, !s 2, s 3 ^^ !(s 0 && (s 1 ^^ s 2)))

def four (s : Tape) := (s 0,s 1,s 2,s 3)

private def bits (a b c d : Bool) : Tape
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem cases4 : ∀a b c d, four (fillTrace clock.reverse (bits a b c d))=
    transition (bits a b c d) := by decide +kernel

theorem law (s : Tape) : four (fillTrace clock.reverse s)=transition s := by
  have f : ∀j<4,s j=bits (s 0) (s 1) (s 2) (s 3) j := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl|rfl <;> rfl
  have g := fillLocalMany f clock.reverse
  rw [four,g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide)]
  exact cases4 _ _ _ _

theorem again (s : Tape) (j : Nat) :
    four (stateAt (source s) (7+24*(j+1))) =
      transition (stateAt (source s) (7+24*j)) := by
  rw [aligned,aligned,step,law]

theorem releaseGate (s : Tape) (j : Nat) :
    stateAt (source s) (7+(24*(j+1)+8)) =
      advance true (stateAt (source s) (7+(24*j+8))) := by
  rw [forever,forever,update]

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
