import Rule30.BobbinRelayRailTwinSelectLow
import Rule30.BobbinRelayRailTwinSelectHigh

/-! Add eleven pulses plus the active bit and retain that bit exactly. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

theorem bitTrain (b : Bool) (i : Nat) : train pulse (Flip.mark b) i=Flip.line b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [train,Flip.line,ih]

theorem chosen {x : Tape} {n i : Nat} {b : Bool} (h : At x n (Flip.line b i))
    (w : Window x n 1687 selector) :
    At x (n+1687) (Flip.line b (i+11+b.toNat)) := by
  rw [←bitTrain] at h ⊢
  cases b
  · exact ProofLow.active h w
  · exact ProofHigh.active h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
