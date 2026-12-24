import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeacon

/-!
The true scalar lies in one arithmetic progression. Six unused program residues carry fixed stop and live data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table State)
variable {m F i j : Nat} {u : Table m}

def machine (u : Table m) := Spine.compile (table u)

def Valid (m j : Nat) :=
  ∃F : Nat,∃c : Two.Ray.State m,Spine.clean F ∧ j=Spine.encode F (state c)

theorem size (u : Table m) : (machine u).d=882*(m+1) := by
  change (pad m+1)*6=_
  unfold pad;omega

theorem large (u : Table m) : 882≤(machine u).d := by rw [size];omega

theorem supports (u : Table m) : Supported (machine u) := Dwell.supported (table u)

theorem valid (c : Two.Ray.State m) : Valid m (Spine.encode 13 (state c)) :=
  ⟨_,c,by unfold Spine.clean;decide,rfl⟩

theorem update (v : Valid m j) (l : ¬(machine u).done j) :
    Valid m ((machine u).next j) := by
  obtain ⟨F,c,h,rfl⟩ := v
  rw [machine,Spine.test] at l
  exact ⟨7*F,Two.step u c,Spine.multiply h,by rw [machine,Spine.action _ h _ l,commutes]⟩

theorem format (v : Valid m j) : ∃z,j=21*(7*z+1) := by
  obtain ⟨F,c,h,rfl⟩ := v
  let n := Spine.value F c.x c.y
  refine ⟨c.pc.val+(m+1)*n,?_⟩
  change 147*c.pc.val+21+(147*m+146+1)*n=_
  rw [show 147*m+146+1=147*(m+1) by omega,Nat.mul_assoc];omega

theorem residue (u : Table m) (j : Nat) :
    (Two.Residue.read (pad m) (j%(machine u).d)).val%7=j%7 := by
  change j%(machine u).d%(pad m+1)%7=j%7
  have a : pad m+1=7*(21*(m+1)) := by unfold pad;omega
  rw [size,a,Nat.mod_mul_right_mod,show 882*(m+1)=7*(126*(m+1)) by omega,Nat.mod_mul_right_mod]

theorem status (u : Table m) (e : j%7≠0) :
    (machine u).done j ↔ j%7≠1 := by
  have r := residue u j
  change Spine.order (j%(machine u).d/(pad m+1))
    (table u (Two.Residue.read (pad m) (j%(machine u).d)))=none ↔ _
  rw [table,r,if_neg e]
  by_cases a : j%7=1 <;> simp [a,Spine.order]

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
