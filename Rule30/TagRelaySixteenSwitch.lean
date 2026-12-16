import Rule30.TagRelaySixteenSwitchChart
import Rule30.TagRelaySixteenSend

/-! A fixed-duration moving permutation and merge on the sixteen
Holly Four states. The incoming shell and western command are the
only assumptions. No padding on the old eastern side is required. -/
namespace Rule30.TagRelay.Sixteen.Switch
open HiddenTile
open HiddenTile.Holly.Home.Four (Nibble shell span Store)
open Fir (view)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join update)
open Ruler (frame)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

abbrev install := Direct.install
def feed := install 409 577
def supply (merge : Bool) := feed (face merge) (edges merge)

variable {x y : Row} {i j : Nibble} {z c cert t w : Nat} {merge : Bool}

theorem transmit (h : Store x (install t w z c y) i)
    (u : Receiver.history (join 1 w z (shell i)) c t=true)
    (v : Ending.check (span j) (shell j) t (w+span i)
        (join 1 w z (shell i)) 18446744073709551615 cert=true) :
    Store (view (run x t) (↑t-↑w)) y j := Direct.transmit h u v

theorem handoff (h : Store x (feed z c y) i)
    (u : Receiver.history (join 1 577 z (shell i)) c 409=true)
    (v : Ending.check (span j) (shell j) 409 (577+span i)
        (join 1 577 z (shell i)) 18446744073709551615 cert=true) :
    Store (view (run x 409) (-168)) y j :=
  transmit (t:=409) (w:=577) h u v

/-- Both commands restore an arbitrary western program at the next origin. -/
theorem step (h : Store x (supply merge y) i) :
    Store (view (run x 409) (-168)) y (move merge i) := by
  obtain ⟨u,_,v⟩ := verified merge i
  exact handoff h u v

theorem permutation (i j : Nibble) : move false i=move false j ↔ i=j := by
  decide +revert +kernel

theorem collision (i j : Nibble) :
    move true i=move true j ↔ i=j ∨ (i=0 ∧ j=15) ∨ (i=15 ∧ j=0) := by
  decide +revert +kernel

end Rule30.TagRelay.Sixteen.Switch
