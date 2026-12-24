import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerPin

/-!
The trigger program and counter travel together on the same forward orbit. Every complete frame preserves the unused stock and the specified remaining count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Launch (guide flight)
open Spine (Growing)

def Active (x : Row) (G : Nat) (u : Flow.Program) (i : Nat) :=
  Tag.Return.Fresh x (bank G u) i

variable {u : Flow.Program} {G i r t n : Nat} {x : Row}

theorem threshold (h : Fits G u) (f : Active x G u i) (l : Tandem.cost G*r≤t) (m : t≤Tandem.cycle G*r+i) :
    tap x (Tandem.point G r t)=(t != Tandem.cycle G*r+i) := by
  obtain ⟨b,n,B,z,rfl⟩ := f
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Tandem.cycle,Nat.add_mul] at m
  have e := (Flow.screen z (bank G u) (Balanced.base G r)).1
  rw [(complete h r).2.1] at e
  have a := e q (by omega)
  rw [Flow.front,(span h r).1,(span h r).2] at a
  rw [Tandem.shape]
  refine Eq.trans a ?_
  apply Bool.eq_iff_iff.mpr
  rw [Tandem.cycle,Nat.add_mul]
  simp only [bne_iff_ne]
  omega

theorem fresh (h : Fits G u) (f : Active x G u i) (l : Tandem.cost G*r≤t)
    (m : t+n=Tandem.cycle G*r+i) :
    Active (Flow.Relay.move x (Tandem.point G r t)) G (Flow.after u r) n := by
  obtain ⟨b,L,B,z,rfl⟩ := f
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Tandem.cycle,Nat.add_mul] at m
  have pay : a+n=i+Balanced.scale G*r := by omega
  let k := Balanced.base G r
  let p := bank G u
  obtain ⟨e,C,w,y⟩ := Flow.walk z p k
  have b₁ : Flow.state p 0 k=0 := (complete h r).1
  have b₂ : Flow.earned p 0 k=Balanced.scale G*r := (complete h r).2.1
  have x₁ : Flow.elapsed p k=30840*(G*(4*r)) := (span h r).1
  have x₂ : Flow.distance p k=45279*(G*(4*r)) := (span h r).2
  rw [b₁,b₂] at w
  rw [b₁] at y
  rw [Tandem.shape,Active,←offset h]
  refine ⟨_,_,_,Flow.spending w pay,?_⟩
  change Flow.view (Double.config (Flow.ready b L B 0 p) L)
    (30840*(G*(4*r))+15*a) (45279*(G*(4*r)))=
    Double.config (Flow.ready e (L+Flow.distance p k) (C+a) 0 (Flow.after p k)) (L+Flow.distance p k)
  rw [Flow.later,←x₁,←x₂,steps_add,y,Flow.delay w pay]

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
