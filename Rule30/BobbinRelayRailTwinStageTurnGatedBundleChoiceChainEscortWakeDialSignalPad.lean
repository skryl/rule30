import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalHead

/-!
Move the start west by an integral number of program periods. The absolute exterior phase is unchanged and the east edge is now 12186 for all inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

namespace Signal
open Two.Ray (Table Label)

variable {M : Machine} {G i : Nat}

def units (G d i : Nat) := Balanced.period G d*i
def distance (G d i : Nat) := 2932*units G d i
def sheet (M : Machine) (G i : Nat) := patch M G (units G M.d i) (M.d*i)
def slide (x : Row) (s : Int) : Row := fun z => x (z+s)
def normalized (M : Machine) (G i : Nat) :=
  slide (sheet M G i) (distance G M.d i)

theorem enough (h : Room M G) (i : Nat) : M.d*i≤units G M.d i := by
  rw [units,Wake.width]
  exact Nat.mul_le_mul_right i (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) (Balanced.positive h)))

theorem loadedRow (h : Room M G) (i : Nat) : repeatable (sheet M G i) M G i :=
  active M G (enough h i)

theorem mulperiod (h : Room M G) (j z : Nat) :
    Flow.film (bank M G) 0 (Balanced.period G M.d*j+z)=Flow.film (bank M G) 0 z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm _ (Balanced.period G M.d),Nat.add_assoc]
    exact (Balanced.periodic h _).trans ih

theorem outside (h : Room M G) (i : Nat) :
    let s := distance G M.d i
    let x := normalized M G i
    (∀k : Nat,x (407-↑(s+k : Nat))=Flow.film (bank M G) 0 (s+k)) ∧
    (∀z>12186,x z=false) := by
  dsimp only [normalized,slide,sheet]
  constructor
  · intro k
    rw [show (407:Int)-↑(distance G M.d i+k : Nat)+↑(distance G M.d i)=407-↑k by omega,
      west,show distance G M.d i=Balanced.period G M.d*(2932*i) by
        rw [distance,units,Nat.mul_left_comm],mulperiod h]
  intro z l
  exact east _ _ _ _ _ (by unfold place distance;omega)

theorem moved (x : Row) (s : Int) (t : Nat) (z : Int) :
    Rule30.run (slide x s) t z=Rule30.run x t (z+s) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show z-1+s=z+s-1 by omega,show z+1+s=z+s+1 by omega]

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
