import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetIssue

/-!
A ready accumulator can issue an independent target operation in 21 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def arm (w : Bool) : Feed := fun i => instruction (slot w (i/3)) (i%3)

def stage (x : Row) (o d : Int) (s : Nat) (w : Bool) := issue x o d s (arm w) 21

variable {x : Row} {o d : Int} {s : Nat} {b w : Bool}

theorem runThree (a : Delivers x o d s (arm w) 21) (i : Nat) (l : i<7) :
    cells x o d (s+3*(i+1))=perform (cells x o d (s+3*i)) (slot w i) := by
  have p (j : Nat) (q : j<3) : cells x o d (s+3*i+j+1)=
      push (cells x o d (s+3*i+j)) (instruction (slot w i) j) := by
    rw [next,Nat.add_assoc s,a _ (by omega),arm,
      show (3*i+j)/3=i by omega,show (3*i+j)%3=j by omega]
  rw [show s+3*(i+1)=s+3*i+2+1 by omega,p 2 (by decide),
    p 1 (by decide),p 0 (by decide),Nat.add_zero]
  rfl

theorem loadNow (a : Delivers x o d s (arm w) 21) (h : block x o d s=home b) :
    cells x o d (s+21)=loaded b w := by
  rw [runThree a 6 (by decide),runThree a 5 (by decide),runThree a 4 (by decide),
    runThree a 3 (by decide),runThree a 2 (by decide),runThree a 1 (by decide),
    runThree a 0 (by decide)]
  exact prepare (p:=cells x o d s) h w

theorem staged (h : block x o d s=home b) (w : Bool) :
    cells (stage x o d s w) o d (s+21)=loaded b w := by
  have p := issues x o d s (arm w) 21
  apply loadNow p.2
  exact (p.1.face (by omega)).trans h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
