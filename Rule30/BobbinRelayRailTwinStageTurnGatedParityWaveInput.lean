import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveStart

/-!
A finite input between blank east and a fixed period-28 west. All program cells are independent of both counts and the guard bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Sweep.Mark.Join

def width (N k : Nat) := 48*(release N+k)

theorem complete {N i j : Nat} (u : i≤N) (v : j≤N) (h : Rear.cost j≤i)
    (c : Bool) (ws : List Cmd) :
    (∀z : Int,↑(depth N i j+407 : Nat)<z → launch N i j c ws z=false) ∧
    (∀q≥width N ws.length, launch N i j c ws (-908-↑q)=band 0 (q+20)) ∧
    (∀q : Nat,launch N i j c ws (-908-↑q)=stock N ws q) ∧
    (∀z : Int,-908<z → launch N i j c ws z=Bank.initial N i j c z) := by
  refine ⟨?_,?_,Gate.left _ _ _ _ _,Gate.right _ _ _ _ _⟩
  · intro z l
    unfold launch Gate.fit Double.config RingScan.row
    exact if_pos (by omega)
  intro q l
  have a := (runTo (starts u v h c ws)).2
  have b := retreat (j:=0) (x:=launch N i j c ws) (o:=origin N)
    (t:=release N+ws.length) (fun i _ => congrFun a i) (q+2*release N)
    (by unfold width at l;omega)
  rw [show origin N-↑(q+2*release N : Nat)= -908-↑q by unfold origin;omega] at b
  rw [b]
  apply rotation
  unfold release start base bias
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
