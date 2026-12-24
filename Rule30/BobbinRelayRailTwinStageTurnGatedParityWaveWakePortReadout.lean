import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortSides

/-!
Both original arithmetic reads survive the memory load, at translated dates and sites.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def sample (y : Row) (D r t : Nat) :=
  Rule30.run y t (↑t+↑D+2*↑(skip r)-907)

theorem diagnosticAt (N i j : Nat) (c : Bool) (D r : Nat) (y : Tape) (t : Nat) :
    sample (load N i j c D r y) D r t=
      Reread.observeAt (Bank.initial N i j c) (skip r+t) := by
  rw [sample,load,flow,←diagnostic N i j c y]
  rw [show (↑t : Int)+↑D+2*↑(skip r)-907-↑D-↑(skip r)=↑(skip r+t : Nat)-907 by omega]
  rfl

theorem frontAt {N i j : Nat} (u : i≤N) (v : j≤N) (g : Rear.cost j≤i)
    (c : Bool) (D r : Nat) (y : Tape) (k : Nat) (l : k≤i-Rear.cost j) :
    sample (load N i j c D r y) D r (date N r+15*k)=(k != i-Rear.cost j) := by
  rw [diagnosticAt,←Nat.add_assoc,length,←carried N i j c []]
  exact front u v g c [] k l

theorem rearAt {N i j : Nat} (u : i≤N) (v : j≤N) (g : Rear.cost j≤i)
    (c : Bool) (D r : Nat) (y : Tape) (k : Nat) (l : k≤j)
    (e : skip r≤Reread.dateAt (bound N) c k) :
    sample (load N i j c D r y) D r (Reread.dateAt (bound N) c k-skip r)=(k==j) := by
  rw [diagnosticAt,Nat.add_sub_of_le e,←carried N i j c []]
  exact Wave.rear u v g c [] k l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
