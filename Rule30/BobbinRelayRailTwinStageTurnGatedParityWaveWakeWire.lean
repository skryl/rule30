import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceEarly

/-!
An exact eastward carry law. The XOR correction depends only on cells strictly east of the departure bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Agreement on the strict eastern continuation of an input cell. -/
def East (x y : Row) (o : Int) (t : Nat) (i : Int) :=
  ∀j : Int, i<j → rail x o t j=rail y o t j

def rise (i : Int) (k : Nat) := i+2*↑k

/-- All corrections experienced by a bit travelling east at speed one. -/
def mask (x : Row) (o : Int) (t : Nat) (i : Int) : Nat → Bool
  | 0 => false
  | k+1 => mask x o t i k ^^
      (rail x o (t+k) (rise i k+1) || rail x o (t+k) (rise i k+2))

variable {x y : Row} {o i : Int} {t : Nat}

theorem follow (h : East x y o t i) (k : Nat) :
    East x y o (t+k) (rise i k) := by
  induction k with
  | zero =>
    rw [show rise i 0=i by unfold rise;omega]
    exact h
  | succ k ih =>
    intro j l
    have a : rise i k<j-2 := by unfold rise at *;omega
    rw [←Nat.add_assoc,show j=j-2+2 by omega,tick,tick,
      ih _ a,ih _ (by omega),ih _ (by omega)]

theorem fixed (h : East x y o t i) (k : Nat) :
    mask x o t i k=mask y o t i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have w := follow h k
    rw [mask,mask,ih,w _ (by omega),w _ (by omega)]

theorem carry (x : Row) (o : Int) (t : Nat) (i : Int) (k : Nat) :
    rail x o (t+k) (rise i k)=(rail x o t i ^^ mask x o t i k) := by
  induction k with
  | zero =>
    rw [show rise i 0=i by unfold rise;omega,mask,Bool.xor_false];rfl
  | succ k ih =>
    rw [show rise i (k+1)=rise i k+2 by unfold rise;omega,←Nat.add_assoc,
      tick,ih,mask,Bool.xor_assoc]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
