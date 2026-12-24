import Rule30.BobbinRelayRailTwinStageTurnGatedParityWavePulse

/-!
A single date and position for the entire square, with no choice of an address or starting time based on the computed value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Sweep.Mark.Join

def base (N : Nat) := 62+bias N
def release (N : Nat) := start (base N)
def origin (N : Nat) : Int := 2*↑(release N)-908
def stock (N : Nat) (ws : List Cmd) :=
  Repeat.unscan (Gate.script (base N)) (panel (release N) ws)

def launch (N i j : Nat) (c : Bool) (ws : List Cmd) :=
  Gate.fit N i j c (stock N ws)

theorem exactDate (N : Nat) : release N=Reread.finish (bias N) := by
  unfold release start base Reread.finish
  omega

variable {N i j : Nat}

theorem starts (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (ws : List Cmd) :
    west (launch N i j c ws) (origin N) (release N)=panel (release N) ws := by
  have e : base N≤pulses N i j := by
    unfold base pulses credit
    cases j <;> simp [Rear.cost] at h ⊢ <;> omega
  have a := Gate.loaded u v c (stock N ws) e
  rw [stock,Repeat.packed] at a
  funext i
  rw [west,rail,origin,show 2*↑(release N)-908-↑(release N)+(-↑i)=site (release N) i by
    unfold site;omega]
  exact congrFun a i

theorem carried (N i j : Nat) (c : Bool) (ws : List Cmd) (t : Nat) :
    Reread.observeAt (launch N i j c ws) t=
      Reread.observeAt (Bank.initial N i j c) t := by
  rw [launch,Gate.fit,Bank.initial,Reread.cell,Reread.cell]
  exact Gate.kept _ _ _ _ _ (by omega)

theorem front (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool)
    (ws : List Cmd) (r : Nat) (e : r≤i-Rear.cost j) :
    Reread.observeAt (launch N i j c ws) (release N+15*r)=(r != i-Rear.cost j) := by
  rw [carried,exactDate]
  exact (Bank.ready u v c).frontRead h e

theorem firing (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (ws : List Cmd) :
    rail (launch N i j c ws) (origin N) (release N) 1=(0 != i-Rear.cost j) := by
  rw [rail,origin,show 2*(release N : Int)-908-↑(release N)+1=↑(release N)-907 by omega]
  exact front u v h c ws 0 (Nat.zero_le _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
