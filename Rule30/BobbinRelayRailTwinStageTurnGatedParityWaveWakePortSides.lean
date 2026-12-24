import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortToffoli

/-!
At most six cells of the initial row can depend on both the data and count arguments.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Sweep.Mark.Join

variable {a b : Row} {z : Int}

theorem westCone (h : ∀q : Int,q≤z → a q=b q)
    (t : Nat) (q : Int) (l : q+↑t≤z) : Rule30.run a t q=Rule30.run b t q := by
  induction t generalizing q with
  | zero => exact h q (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem eastCone (h : ∀q : Int,z<q → a q=b q)
    (t : Nat) (q : Int) (l : z+↑t<q) : Rule30.run a t q=Rule30.run b t q := by
  induction t generalizing q with
  | zero => exact h q (by omega)
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem sameWest (N i j i' j' : Nat) (c c' : Bool) (D r : Nat) (y : Tape)
    (z : Int) (l : z≤↑D-908) :
    load N i j c D r y z=load N i' j' c' D r y z := by
  unfold load align
  apply westCone (z:= -908)
  · intro q a
    rw [show q= -908-↑(-908-q).toNat by omega,seed,seed,Gate.left,Gate.left]
  omega

theorem sameEast (N i j : Nat) (c : Bool) (D r : Nat) (y y' : Tape)
    (z : Int) (l : ↑D-908+2*↑(skip r)<z) :
    load N i j c D r y z=load N i j c D r y' z := by
  unfold load align
  apply eastCone (z:= -908)
  · intro q a
    rw [seed,seed,Gate.right _ _ _ _ _ _ a,Gate.right _ _ _ _ _ _ a]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
