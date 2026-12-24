import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusPhase

/-!
One lane and one four-tick phase support unboundedly many nonlinear targets.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem colors {d : Nat} (f : Nat → Nat) (a : ∀n,f n<d) :
    ∃r<d,∀m,∃n,m<n ∧ f n=r := by
  induction d generalizing f with
  | zero => have := a 0; omega
  | succ d ih =>
    by_cases b : ∀m,∃n,m<n ∧ f n=d
    · exact ⟨d,by omega,b⟩
    have w : ∃m,¬∃n,m<n ∧ f n=d := by
      apply Classical.byContradiction
      intro g
      exact b (fun m => Classical.byContradiction (fun e => g ⟨m,e⟩))
    obtain ⟨m,h⟩ := w
    obtain ⟨r,u,g⟩ := ih (fun n => f (m+n+1)) (by
      intro n
      change f (m+n+1)<d
      have z : f (m+n+1)≠d := fun e => h ⟨_,by omega,e⟩
      have y := a (m+n+1)
      omega)
    refine ⟨r,by omega,?_⟩
    intro k
    obtain ⟨n,v,p⟩ := g k
    exact ⟨m+n+1,by omega,p⟩

variable {x : Row} {o : Int} {T : Nat}

theorem joint (h : Drifted x o T) :
    ∃p<2,∃r<4,∀m,∃n,m<n ∧ lane x o T n=p ∧ Odd x o T n r := by
  let g := fun n => Classical.choose (find h n)
  have u (n : Nat) : g n<4 ∧ Odd x o T n (g n) := Classical.choose_spec (find h n)
  have l (n : Nat) : lane x o T n<2 := by unfold lane;omega
  obtain ⟨v,e,b⟩ := colors (d:=8) (fun n => 4*lane x o T n+g n)
    (by intro n;change 4*lane x o T n+g n<8;have := (u n).1;have := l n;omega)
  refine ⟨v/4,by omega,v%4,by omega,?_⟩
  intro m
  obtain ⟨n,w,y⟩ := b m
  have := (u n).1
  refine ⟨n,w,by omega,?_⟩
  rw [show v%4=g n by omega]
  exact (u n).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
