import Rule30.GridRevisitClockRailEightIdle

/-!
Sharpness of the one-column alarm against the unperturbed clock.
Every seven-bit word already occurs at every fixed column in every
full period, even after an arbitrarily long wait. A detector using
just a shorter window cannot exclude that background.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open Cap (Layout Line close)
open Machine (Safe value Cmd)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12500

variable {k i s n d p r t j l c z : Nat} {y : Row} {b : Bool} {u : List Cmd}

/-- Earliest phase of each seven-bit word, packed in 11-bit fields.
The least significant bit of the word is its earliest sample. -/
def slots : Nat := 0x606c08088c40202555b0c301e0d83209456a02c021a70fa038210353580fc361f205a2040533306400c3a9a60261f033006ae2104418341332018483e03a1ad9d9f10740b03781b0122706a3324fc0c40b8023de1d011a5e6080481c2b7088194060050fc2a82006d05c2780c87602801eb947f13520c0f2a8076070350d5674834f80244b00e42282b0fe1b81781a0113844d81f0e2358000254b26885f83002c080390013467b8108733480892e25d
def slot (w : Fin 128) := (slots >>> (11*w.val))%2048

set_option exponentiation.threshold 22000 in
theorem checkSlots : ∀w : Fin 128, ∀q : Fin 7,
    Vertical.cycleBits.testBit ((slot w+q.val)%10695) = w.val.testBit q.val := by
  decide +kernel

theorem seven (p : Int) (w : Fin 128) (after : Nat) :
    ∃t,after≤t ∧ t<after+10695 ∧
      ∀q<7,Rule30.run blank (t+q) p=w.val.testBit q := by
  let phase := (Vertical.offset p+after)%10695
  let t := after+(slot w+10695-phase)%10695
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_⟩
  intro q l
  rw [Vertical.column,Vertical.raw,
    show (Vertical.offset p+(t+q))%10695=(slot w+q)%10695 by unfold t phase;omega]
  exact checkSlots w ⟨q,l⟩

end Rule30.Grid.Revisit.ClockRail.Eight
