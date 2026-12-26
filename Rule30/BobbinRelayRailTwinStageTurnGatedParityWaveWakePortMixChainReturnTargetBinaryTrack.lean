import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryTruth

/-!
The moving pair trace certifies that the next stage can use identical western controls.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def monitor (x : Row) (H : Int) : Nat → Nat → List Bool
  | _,0 => []
  | t,n+1 => Rule30.run x t (↑t+H) :: Rule30.run x t (↑t+H+1) :: monitor x H (t+1) n

theorem snapshot (x : Row) (o d : Int) (t n : Nat) :
    travel n (strip x o t (2*n+4) d)=
      (monitor x (intercept o d t) t n,strip x o (t+n) 4 (d+2*↑n)) := by
  induction n generalizing t d with
  | zero => rw [show d+2*↑(0:Nat)=d by omega];rfl
  | succ n ih =>
    rw [show 2*(n+1)+4=2*n+4+2 by omega,travel,←front_strip,ih,
      show intercept o (d+2) (t+1)=intercept o d t by unfold intercept;omega,
      show t+1+n=t+(n+1) by omega,show d+2+2*↑n=d+2*↑(n+1:Nat) by omega,
      monitor,show ↑t+intercept o d t=o-↑t+d by unfold intercept;omega,
      show o-↑t+d+1=o-↑t+(d+1) by omega]
    rfl

variable {x y : Row} {H o d : Int} {t n : Nat}

theorem extendBoundary (h : Boundary x y H t)
    (p : monitor x H t n=monitor y H t n) : Boundary x y H (t+n) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [monitor,monitor] at p
    simp only [List.cons.injEq] at p
    rw [show t+(n+1)=t+1+n by omega]
    apply ih _ p.2.2
    intro i l
    by_cases u : i=t
    · rw [u,p.1,p.2.1];exact ⟨rfl,rfl⟩
    exact h i (by omega)

theorem contact {b : Bool} (h : strip x o t 4 (d+7)=[true,true,false,b]) :
    block x (o+7) d t=home b := by
  simp only [strip,rail,List.cons.injEq,and_true] at h
  rw [block,rail,rail,rail,rail,
    show o+7-↑t+d=o-↑t+(d+7) by omega,
    show o+7-↑t+(d+1)=o-↑t+(d+7+1) by omega,
    show o+7-↑t+(d+2)=o-↑t+(d+7+1+1) by omega,
    show o+7-↑t+(d+3)=o-↑t+(d+7+1+1+1) by omega,
    h.1,h.2.1,h.2.2.1,h.2.2.2]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
