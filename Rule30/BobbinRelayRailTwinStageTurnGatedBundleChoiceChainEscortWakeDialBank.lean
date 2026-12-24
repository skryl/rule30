import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialResidue

/-!
For each digit, install one fixed ray on the same orbit. Every prefix of the bank is calibrated for all later visits.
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

variable {M : Machine} {G i k : Nat}

def base (G d : Nat) := Tandem.cycle G*d*3
def spacing (G d : Nat) := 15*base G d
def offset (x : Row) (G d i q : Nat) := site x G (d*i) (base G d*2^q)
def wires (x : Row) (G d i q : Nat) := ray x (offset x G d i q)
def bankAt (M : Machine) (G i : Nat) :=
  wires (Spine.rowAt M G i) G M.d i

theorem ready (h : Room M G) : 0<base G M.d := by
  have t : 0<Tandem.cycle G := by
    have := Balanced.positive h
    unfold Tandem.cycle Tandem.cost
    omega
  exact Nat.mul_pos (Nat.mul_pos t M.pos) (by decide)

theorem bit (h : Room M G) (i q : Nat) :
    let x := Spine.rowAt M G i
    let z := offset x G M.d i q
    left G (base G M.d*2^q)≤z ∧ z≤right (M.d*i) ∧ Rightmost x (spacing G M.d*2^q) 0 z := by
  have f : Active (Spine.rowAt M G i) M G (M.d*i) := Balanced.loadedRow ..
  have l : 0<base G M.d*2^q := Nat.mul_pos (ready h) (Nat.pow_pos (by decide))
  dsimp only [spacing]
  rw [Nat.mul_assoc 15]
  exact located h f (Balanced.east M G _) l

theorem installed (h : Room M G) (i : Nat) : banked (bankAt M G i) (spacing G M.d) :=
  fun q => flip (bit h i q).2.2

theorem ordered (h : Room M G) (i q : Nat) :
    let x := Spine.rowAt M G i
    offset x G M.d i (q+1)<offset x G M.d i q := by
  have e := (bit h i (q+1)).2.2
  rw [Nat.pow_succ,←Nat.mul_assoc] at e
  exact nested (bit h i q).2.2 e

theorem step (G d n : Nat) :
    (axis G d 0 (3*n)).1=spacing G d*n := by
  rw [(frame ..).1,Nat.mul_zero,Nat.zero_add,spacing,base,duration,
    Nat.mul_assoc 15 (Tandem.cycle G*d*3),Nat.mul_assoc (Tandem.cycle G*d) 3 n,Nat.mul_assoc]

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
