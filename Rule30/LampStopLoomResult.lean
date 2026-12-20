import Rule30.LampStopLoomTape
import Rule30.LampStopLoomSites

/-!
For arbitrary prescribed depth and mixed input, a streamed projection
at the first cross-lane epoch and a stationary periodic signal on one
unedited orbit. The signal detects the resulting phase. It does not
test tape exhaustion or drive an unbounded succession of epochs.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def rounds (d : Nat) := Depth.maximum d-1
def code (d : Nat) := layout (rounds d)

theorem count (d : Nat) : rounds d+1=Depth.maximum d :=
  Nat.sub_add_cancel (Nat.two_pow_pos _)

theorem advance (d : Nat) (bs : Word) :
    read ((code d).row bs) (rounds d) bs.length=Code.epoch (Depth.source d bs) (2*d+4) := by
  rw [code,configuration,count,Depth.beyond]

theorem alarmPhase (n : Nat) (bs : Word) (t : Nat) :
    let x := (layout n).row bs
    pulse.fires (run x t) ↔ date n bs.length≤t ∧
      (t-date n bs.length)%17=0 ∧ (read x n bs.length).phase.val=4 := by
  dsimp only
  rw [report,configuration,Weave.start]
  dsimp only
  cases (Depth.scan (n+1) true bs).1 <;> simp [Weave.slot] <;> intros <;> decide

theorem fixed (d : Nat) (bs : Word) :
    let n := rounds d
    let x := (code d).row bs
    let c := Depth.source d bs
    let y := iterateSource CTS.next c (Code.elapsed c (2*d+4))
    read x n bs.length=y ∧
    (∀ t,pulse.fires (run x t) ↔ date n bs.length≤t ∧
      (t-date n bs.length)%17=0 ∧ y.phase.val=4) ∧
    (pulse.eventually x ↔ bs.count false%2=0) ∧
    (∀ sites : List Int,sites.length<bs.length →
      ∃ cs : Word,cs.length=bs.length ∧
        (∀ i∈sites,x i=(code d).row cs i) ∧
        (pulse.eventually ((code d).row cs) ↔ ¬pulse.eventually x)) := by
  dsimp only
  rw [Code.source,←advance]
  exact ⟨rfl,alarmPhase _ _,eventually _ _,probes _ _⟩

end Rule30.LampStop.Loom
