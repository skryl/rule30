import Rule30.ForwardLoomB75DiagonalGate
import Rule30.TrackChimeTrioAlarm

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

/-! On a single column, a raw data bit followed by a raw live bit.
The three reachable pairs indicate quiet, high and already latched.
A latched receiver always regenerates the pair 00. -/

open Rule30.TrackChime.Trio (State)

def encode (s : State) : Nibble := [5,6,9,4][s.val]!
def sample (x : Row) := run x 13577 17
def live (x : Row) := run x 13578 17
def activeBit (s : State) (b : Bool) := if s=3 then false else b
def cue (x : Row) (s : State) := read x (encode s)

theorem valid (s : State) : accepts (encode s) := by
  unfold accepts
  decide +revert +kernel

theorem flag (s : State) (b : Bool) : result (encode s) b=5 ↔ s=3 :=
  by decide +revert +kernel

private theorem pairs (s : State) (b : Bool) :
    let i := result (encode s) b
    26≤span i ∧
    (evolve (code i) 7).testBit 10=activeBit s b ∧
    (evolve (code i) 8).testBit 9=decide (s≠3) := by decide +revert +kernel

variable {x y : Row} {s : State}

theorem report (g : Ready x (issue y) (encode s)) :
    sample x=activeBit s (cue x s) ∧ live x=decide (s≠3) := by
  have h := (returned g (valid s)).word
  obtain ⟨l,p,q⟩ := pairs s (cue x s)
  have f := h.after (m:=11) 7 (by exact Nat.le_trans (by decide) l)
  have k := h.after (m:=10) 8 (by exact Nat.le_trans (by decide) l)
  rw [←run_add] at f k
  exact ⟨(f 10 (by decide)).symm.trans p,(k 9 (by decide)).symm.trans q⟩

theorem forwards (g : Ready x (issue y) (encode s)) (l : s≠3) :
    sample x=cue x s := by rw [(report g).1,activeBit,if_neg l]

theorem latched (g : Ready x (issue y) (encode 3)) :
    sample x=false ∧ live x=false := report g

theorem regenerated (g : Ready x (issue y) (encode s)) :
    Ready (run x 13570) y (result (encode s) (sample x)) := by
  have e (s : State) (b : Bool) : result (encode s) (activeBit s b)=result (encode s) b :=
    by decide +revert +kernel
  rw [(report g).1,e]
  exact returned g (valid s)

end Rule30.ForwardLoom.B75.Diagonal
