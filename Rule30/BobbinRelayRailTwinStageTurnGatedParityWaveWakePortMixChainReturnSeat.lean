import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnUniform

/-!
The three reset lanes and the new accumulator fit a real tap of a reference register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A compatible three-cell end of a growing register. -/
def Key (x : Row) (o d : Int) (U : Nat) :=
  rail x o U (d-3)=true ∧ rail x o U (d-2)=true ∧ rail x o U (d-1)=false

/-- Terminal western half-line centred at the new origin z+3. -/
def goal (x : Row) (z o : Int) (T U : Nat) : Row :=
  fun i => rail x o U (i-(z+3)+↑T)

/-- Keep the complete eastern sample history and attach the west at T. -/
def restart (y x : Row) (z o d : Int) (T U : Nat) :=
  splice y (intercept z d T) T (goal x z o T U)

variable {x y : Row} {z o d : Int} {T U : Nat} {b : Bool}

theorem keep (y x : Row) (z o d : Int) (T U t : Nat) (j : Int)
    (l : d-2*(↑T-↑t)≤j) :
    rail (restart y x z o d T U) z t j=rail y z t j := by
  apply preserved
  unfold intercept
  omega

theorem shift (y x : Row) (z o d : Int) (T U : Nat) (j : Int) (l : d≤j+3) :
    rail (restart y x z o d T U) (z+3) T j=rail y z T (j+3) := by
  have h := keep y x z o d T U T (j+3) (by omega)
  unfold rail at *
  rw [show z+3-↑T+j=z-↑T+(j+3) by omega]
  exact h

theorem seat (h : block y z d T=home b) (g : Key x o d U) :
    Agrees (restart y x z o d T U) x (z+3) o T U (d-1) ∧
      rail (restart y x z o d T U) (z+3) T d=b := by
  have a : rail y z T d=true := congrArg Block.a h
  have c : rail y z T (d+1)=true := congrArg Block.b h
  have e : rail y z T (d+2)=false := congrArg Block.c h
  refine ⟨?_,(shift _ _ _ _ _ _ _ _ (by omega)).trans (congrArg Block.y h)⟩
  intro j l
  by_cases q : j<d-3
  · unfold rail restart
    rw [terminal _ _ _ _ _ (by unfold intercept;omega),goal,rail,
      show z+3-↑T+j-(z+3)+↑T=j by omega]
  rw [shift _ _ _ _ _ _ _ _ (by omega)]
  rcases (show j=d-3 ∨ j=d-2 ∨ j=d-1 by omega) with r|r|r
  · rw [r,show d-3+3=d by omega,a,g.1]
  · rw [r,show d-2+3=d+1 by omega,c,g.2.1]
  rw [r,show d-1+3=d+2 by omega,e,g.2.2]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
