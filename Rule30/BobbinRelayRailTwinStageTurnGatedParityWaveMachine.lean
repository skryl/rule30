import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveReach

/-!
An actual arithmetic answer is the first physical gate input, each new result supplies the next, and both original count diagnostics remain available.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def answer (i j : Nat) (ws : List Cmd) := fold (0 != i-Rear.cost j) ws

variable {N i j i' j' : Nat}

theorem program (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool)
    (l : List Cmd) (w : Cmd) (r : List Cmd) :
    let x := launch N i j c (l++w::r)
    let t := release N+l.length
    rail x (origin N) t 1=answer i j l ∧
    west x (origin N) t 0=w.a ∧ west x (origin N) t 1=w.b ∧
    rail x (origin N) (t+1) 1=w.play (rail x (origin N) t 1) := by
  obtain ⟨a,b⟩ := programPrefix l (starts u v h c (l++w::r))
  obtain ⟨d,e,f,_⟩ := execute b
  rw [firing u v h c] at a
  exact ⟨a,d,e,f⟩

theorem machine (u : i≤N) (v : j≤N) (h : Rear.cost j≤i) (c : Bool) (ws : List Cmd) :
    let x := launch N i j c ws
    let o := origin N
    let t := release N+ws.length
    rail x o (release N) 1=(0 != i-Rear.cost j) ∧
    (∀s,west x o (t+s)=band (t+s)) ∧
    (∀s,rail x o (t+4*s) 1=answer i j ws) ∧
    (∀r≤i-Rear.cost j,Reread.observeAt x (release N+15*r)=(r != i-Rear.cost j)) ∧
    (∀r≤j,Reread.observeAt x (Reread.dateAt (bound N) c r)=(r==j)) := by
  have d := firing u v h c ws
  obtain ⟨a,b⟩ := runTo (starts u v h c ws)
  rw [d] at a
  exact ⟨d,block b,fun s => (repeats b s).trans a,front u v h c ws,rear u v h c ws⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
