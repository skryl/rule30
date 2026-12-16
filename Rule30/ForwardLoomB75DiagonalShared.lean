import Rule30.ForwardLoomB75DiagonalPin

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Evaluate the six leading cones. Site 34 can use exactly the same guard for every live state.
Upper and lower strips are joined before the direct packed recurrence. -/

open Rule30.TrackChime.Trio (State)

def packed (s : State) (b : Bool) :=
  join 1 28 (code (encode s)) (join 1 6 36 (join 1 1 b.toNat 496))

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private theorem replay00 : probe (packed 0 false) 2=false := by decide +kernel

private theorem replay01 : probe (packed 0 true) 2=true := by decide +kernel

private theorem replay10 : probe (packed 1 false) 24=false := by decide +kernel

private theorem replay11 : probe (packed 1 true) 24=true := by decide +kernel

private theorem replay20 : probe (packed 2 false) 35=false := by decide +kernel

private theorem replay21 : probe (packed 2 true) 35=true := by decide +kernel

theorem sharedEvidence (s : State) (b : Bool) (l : s≠3) :
    probe (packed s b) (offset (encode s))=b := by
  rcases ((by decide +kernel : ∀s : State,s≠3 → s=0 ∨ s=1 ∨ s=2) s l) with rfl|rfl|rfl
  · rw [show offset (encode 0)=2 by decide]
    cases b
    · exact replay00
    exact replay01
  · rw [show offset (encode 1)=24 by decide]
    cases b
    · exact replay10
    exact replay11
  rw [show offset (encode 2)=35 by decide]
  cases b
  · exact replay20
  exact replay21

end Rule30.ForwardLoom.B75.Diagonal
