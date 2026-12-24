import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankRepair

/-!
Parameters of the small physical replay, independent of the square-size proof.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def demo (k : Nat) (c : Bool) := Reread.tape false true 3 0 (7+k) (stock c)

theorem demoReady {k : Nat} (l : k<64) (c : Bool) :
    Reread.Ready (demo k c) (Reread.depthAt 3 0) (1026+(k+1)) (72-k) false (stock c) := by
  have d : Turn.back true 3 0=79 := by decide
  have f : Turn.front false 3 0+(7+k)+(3*Turn.speed false+90)=1026+(k+1) := by
    simp only [Turn.front,Turn.speed,Bool.toNat_false]
    omega
  have h := Reread.prepared false true 3 0 (7+k) (by rw [d];omega) (stock c)
  rw [f,d,show 79-(7+k)=72-k by omega] at h
  exact h

theorem demoLength {k : Nat} (l : k<64) :
    Rear.cost (72-k)≤k+1 ∧ k+1-Rear.cost (72-k)=k ∧
    52+1026+credit (k+1) (72-k)+9=1088+k := by
  cases h : 72-k <;> simp [Rear.cost,credit] <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
