import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldExact

/-! For any prescribed margin one can choose a terminating input this far
into the stock. A single fixed divergent input will serve for all comparisons. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

open Rule30.DoubleRelay.Bobbin

theorem exponent (p x y i s t : Nat) :
    y<Universal.pack p x y i s t := by
  induction y with
  | zero =>
    unfold Universal.pack
    repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide
  | succ y ih =>
    rw [Universal.Y]
    omega

theorem twice (k : Nat) : k<2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem encodeLarge (G m z : Nat) :
    z≤Spine.encode (Launch.factor G) (Launch.boot m z) := by
  have h : z≤Spine.value (Launch.factor G) (z+1) 1 := by
    have e : 13≤Launch.factor G := by unfold Launch.factor;omega
    have w := Nat.mul_le_mul_right (Two.Prime.pack (z+1) 1) e
    have k : Two.Prime.pack (z+1) 1=6*2^z := by
      rw [Two.Prime.pack,Nat.pow_succ,Nat.pow_one]
      omega
    have v := twice z
    unfold Spine.value
    omega
  rw [Spine.encode,Two.Residue.write,Launch.boot]
  dsimp only
  rw [Nat.zero_add]
  exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

def probeCode (x y : Nat) := Charged.instanceCode Two.CM.example3 ⟨0,x,y⟩

theorem long (x y : Nat) : y≤Launch.input (probeCode x y) := by
  have e : y<probeCode x y := by
    unfold probeCode Charged.instanceCode Universal.number
    exact exponent _ _ y _ _ _
  exact Nat.le_trans (Nat.le_of_lt e) (encodeLarge _ _ _)

theorem stops (y : Nat) : detect (install (probeCode 1 y)) :=
  (Mate.detector ..).mpr ((Two.CM.example3_result 1 y).mpr (by decide))

theorem silent (y : Nat) : ¬detect (install (probeCode 0 y)) := by
  intro h
  exact Nat.lt_irrefl _ ((Two.CM.example3_result 0 y).mp ((Mate.detector ..).mp h))

theorem running (z : Nat) : ¬Launch.program.done (Launch.input z) := by
  rw [Launch.program,Launch.input,Spine.test]
  simp [Launch.code,Launch.prep,Launch.boot,Two.stopped]

theorem aligned (z : Nat) : Launch.input z%Launch.program.d=0 :=
  Launch.aligned Launch.width (Two.Quotient.layout Universal.alphabet Universal.interpreter).length z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
