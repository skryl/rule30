import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveInput

/-!
The eastward count diagnostics remain valid in the presence of the westward program. Rear dates are exponential.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def bound (N : Nat) := 50000+5000000*N

theorem rear {N i j : Nat} (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool)
    (ws : List Cmd) (r : Nat) (e : r≤j) :
    Reread.observeAt (launch N i j c ws) (Reread.dateAt (bound N) c r)=(r==j) := by
  have a : depth N i j+1315≤bound N := by
    unfold depth Reread.depthAt Turn.last Stage.ray pre post bound
    omega
  have b : 1242+15*bias N≤bound N := by
    unfold bias bound
    omega
  rw [carried]
  exact (Bank.ready u v c).rearRead h e a b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
