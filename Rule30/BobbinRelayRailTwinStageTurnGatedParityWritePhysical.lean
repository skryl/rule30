import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteDigit

/-!
At a common delay after the two repairs, the first differing higher digit drives a real update from the same old target.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Live (x : Row) (r : Nat) := layer x (start r)=cycle r
def after (r : Nat) := endAt r+10

variable {x y : Row} {m r s t i : Nat}

theorem live (h : Live x r) (l : 2*(38+t)≤i) :
    layer x (after r+t) i=steps (cycle r) (38+t) i := by
  rw [show after r+t=start r+(38+t) by unfold after endAt;omega,
    cone _ _ _ _ l]
  unfold Live at h
  rw [h]

theorem delay (h : Live x r) (k : Live y s) (g : Digit m r s) (l : 1≤m) :
    Separated x y (after r) (after s) (tap m) := by
  intro t u
  have p := deep l
  have d := safe _ p
  have w := (uncoupled g l).steps (38+t)
  rw [live h (by omega),live k (by omega),live h (by omega),live k (by omega)]
  exact ⟨w.head,w.same _ (by omega)⟩

theorem distinguish (h : Live x r) (k : Live y s) (g : Digit m r s) (l : 1≤m) :
    ∃t≤length (tap m)+4,Choice x y (after r+t) (after s+t) (tap m) := by
  apply via (deep l) (delay h k g l)
  have p : layer x (after r) 116=steps (cycle r) 38 116 := live h (t:=0) (by decide)
  have q : layer x (after r) 117=steps (cycle r) 38 117 := live h (t:=0) (by decide)
  rw [p,q]
  exact low r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
