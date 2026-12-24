import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveMachine

/-!
When the front is one, changing the rear from zero to positive changes the output at all later dates for every nonconstant sequence of unary gates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {N i j i' j' : Nat}

theorem compare (u : i≤N) (v : j≤N) (h : Rear.cost j≤i)
    (a : i'≤N) (b : j'≤N) (e : Rear.cost j'≤i') (c c' : Bool) (ws : List Cmd) (s : Nat) :
    let x := launch N i j c ws
    let y := launch N i' j' c' ws
    let t := release N+ws.length
    rail x (origin N) (t+s) 1=rail y (origin N) (t+s) 1 ↔
      answer i j ws=answer i' j' ws := by
  obtain ⟨x,w⟩ := runTo (starts u v h c ws)
  obtain ⟨y,z⟩ := runTo (starts a b e c' ws)
  rw [firing u v h c] at x
  rw [firing a b e c'] at y
  exact (paired w z s).trans (by rw [x,y];rfl)

/-- Both launches have the same program and front count. Only
the rear count changes. At any later time a difference appears
in every pair of consecutive lanes within a bounded wait. -/
theorem changed (u : 1≤N) (v : j≤N) (l : j≠0)
    (c : Bool) (ws : List Cmd) (e : fold false ws≠fold true ws)
    (s k : Nat) :
    let x := launch N 1 0 c ws
    let y := launch N 1 j c ws
    let o := origin N
    let t := release N+ws.length+s
    rail x o t 1≠rail y o t 1 ∧
    ∃r≤k,rail x o (t+r) (1+↑k)≠rail y o (t+r) (1+↑k) ∨
      rail x o (t+r) (1+↑k+1)≠rail y o (t+r) (1+↑k+1) := by
  have z : Rear.cost j=1 := by simp [Rear.cost,l]
  have a := compare u (j:=0) (by omega) (by decide) u v (by omega) c c ws s
  have g : answer 1 0 ws≠answer 1 j ws := by
    rw [answer,answer,z]
    exact Ne.symm e
  have b := mt a.mp g
  exact ⟨b,distributed b k⟩

theorem test (i j : Nat) : answer i j [⟨false,true⟩]=(i-Rear.cost j==0) := by
  unfold answer
  generalize i-Rear.cost j=z
  cases z <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
