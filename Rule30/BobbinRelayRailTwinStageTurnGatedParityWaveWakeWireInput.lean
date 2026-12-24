import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWire

/-!
A single change at tick zero switches the departing sample and leaves every more easterly cell intact at the time of departure.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

def point (o : Int) (t : Nat) (i : Int) := o-2*↑t+i

def flipAt (x : Row) (a : Int) : Row := fun j => if j=a then !(x j) else x j

theorem oneCell (x : Row) (a : Int) :
    flipAt x a a≠x a ∧ ∀z,z≠a → flipAt x a z=x z := by
  refine ⟨?_,fun _ l => if_neg l⟩
  rw [flipAt,if_pos rfl]
  cases x a <;> decide

theorem depart (x : Row) (o : Int) (t : Nat) (i : Int) :
    let y := flipAt x (point o t i)
    East x y o t i ∧ rail y o t i=(!rail x o t i) := by
  let y := flipAt x (point o t i)
  let j := i-2*↑t
  have e : East x y o 0 j := by
    intro k l
    rw [rail,rail,Rule30.run,Rule30.run]
    exact Eq.symm ((oneCell x _).2 _ (by unfold point;unfold j at l;omega))
  have b : rail y o 0 j=(!rail x o 0 j) := by
    rw [rail,rail,Rule30.run,Rule30.run]
    exact if_pos (by unfold point j;omega)
  have z : rise j t=i := by unfold rise j;omega
  have a := follow e t
  have v := carry x o 0 j t
  have w := carry y o 0 j t
  rw [z,Nat.zero_add] at a v w
  rw [b,←fixed e t] at w
  refine ⟨a,?_⟩
  change rail y o t i=_
  rw [w,v]
  cases rail x o 0 j <;> cases mask x o 0 j t <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
