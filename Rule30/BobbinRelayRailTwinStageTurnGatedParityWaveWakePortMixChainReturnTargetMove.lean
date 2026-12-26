import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetLoad

/-!
A six-tick transfer of the physically written target to a fresh accumulator window.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def strip (x : Row) (o : Int) (t : Nat) : Nat → Int → List Bool
  | 0,_ => []
  | n+1,d => rail x o t d :: strip x o t n (d+1)

def front : List Bool → List Bool
  | a::b::c::r => (a ^^ (b || c)) :: front (b::c::r)
  | _ => []

theorem front_strip (x : Row) (o : Int) (t n : Nat) (d : Int) :
    strip x o (t+1) n (d+2)=front (strip x o t (n+2) d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [strip,tick,show d+2+1=d+1+2 by omega,ih (d+1)]
    rw [show d+2=d+1+1 by omega]
    rfl

def loadedStrip (b w u v : Bool) :=
  [true,true,false,true,false,true,true,false,b,true,b,b,false,w,u,v]

def sent (b k u v : Bool) :=
  [false,false,true,false,true,false,!b,true,!b,!b,false,k,u,v]

theorem send_bit : ∀b w u v,front (loadedStrip b w u v)=
    sent b (b ^^ w) (w || u) (w ^^ (u || v)) := by
  decide +kernel

/-- The value k at D+8 can vary independently of all the other live bits.
    It determines the new accumulator at D+10. -/
theorem shift_bit : ∀b k u v,
    let l := sent b k u v
    (front l).take 2=[true,true] ∧
    (front (front l)).take 2=[false,false] ∧
    (front (front (front l))).take 2=[true,true] ∧
    (front (front (front (front l)))).take 2=[false,false] ∧
    front (front (front (front (front l))))=[true,true,false,k] := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
