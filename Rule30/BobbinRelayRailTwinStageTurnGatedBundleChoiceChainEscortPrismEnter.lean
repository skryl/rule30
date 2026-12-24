import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismLeg

/-!
The startup, wait and stride displacements agree with the physical frames.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {d i j r k : Nat} {u : Mode}

theorem onset (g : 882≤d) (i j : Nat) :
    Flow.Paths.join (Dwell.hit d i j) (delta (first d))=Dwell.place d i j 1 1 := by
  have z := (levels g).2.2
  rw [Dwell.hit,Flash.wall,Beacon.stamp,Dwell.place,Beacon.stamp]
  apply Prod.ext <;>
    dsimp only [Flow.Paths.join,delta,Tandem.point,first,Dwell.frames,Dwell.cost,Dwell.budget,Dwell.stride,
      Nat.mul_one] <;> omega

theorem rollOver (g : 882≤d) (i j r : Nat) :
    Flow.Paths.join (Dwell.place d i j r 18) (delta (roll d))=Dwell.place d i j (r+1) 1 := by
  have z := (levels g).2.2
  rw [Dwell.place,Dwell.place,Beacon.stamp,Beacon.stamp]
  dsimp only [Dwell.frames,Dwell.cost]
  rw [Nat.mul_succ (Dwell.stride d),Nat.mul_succ (Dwell.budget d)]
  apply Prod.ext <;>
    dsimp only [Flow.Paths.join,delta,Tandem.point,roll,Dwell.budget,Dwell.stride] <;> omega

theorem sameStride (d i j r k : Nat) (u : Mode) :
    Flow.Paths.join (Dwell.place d i j r k) (delta (strideTo u))=Dwell.place d i j r (k+1) := by
  have e : delta (strideTo u)=Dwell.retreat := by
    rw [Dwell.retreat,Beacon.stamp]
    apply Prod.ext <;> dsimp only [delta,strideTo,Tandem.point] <;> omega
  rw [e,Dwell.more]

def entry (d i k : Nat) :=
  Flow.Paths.join (pivot (bias d i)) (Flash.wall (start d*k) (half d*k))

theorem moves (d i k : Nat) :
    Flow.Paths.join (entry d i k) (delta (boot d))=entry d i (k+1) := by
  have a : delta (boot d)=Flash.wall (start d) (half d) := by
    rw [Flash.wall,Beacon.stamp]
    apply Prod.ext <;> dsimp only [delta,Tandem.point,boot] <;> omega
  rw [entry,entry,a,Balanced.associating,Flash.add,Nat.mul_succ,Nat.mul_succ]

theorem aligned (g : 0<d) (i : Nat) : entry d i i=Dwell.hit d i (21*i) := by
  have b : start d*i=Dwell.frame d i (21*i) := by
    have e := Dwell.account g (show i≤21*i by omega)
    rw [start,Nat.sub_mul,Nat.mul_assoc]
    omega
  have y := doubled d i
  rw [entry,b,Dwell.hit,Flash.wall,Flash.wall,Beacon.stamp,Beacon.stamp]
  apply Prod.ext <;> dsimp only [pivot,Flow.Paths.join] <;> unfold bias at * <;> omega

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
