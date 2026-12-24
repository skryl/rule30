import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismCycle

/-!
The actual two-arm transition system stops exactly on terminating computations.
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

variable {x : Row} {m i j n : Nat} {u : Table m} {s : State}

theorem sound (p : 12343 ∣ (Beacon.machine u).d) (a : 0<i) (b : 21*i≤j)
    (f : Dwell.ready x (Beacon.machine u) i) (v : Beacon.Valid m j) (w : Active (Beacon.machine u) i j s)
    (e : Ends (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d n s) :
    Halts (Beacon.machine u).next (Beacon.machine u).done j := by
  induction n using Nat.strongRecOn generalizing j s with
  | ind n ih =>
    by_cases l : (Beacon.machine u).done j
    · exact ⟨0,l⟩
    obtain ⟨y,t,s',r,g⟩ := cycle p a b f v w l
    obtain ⟨k,z,h⟩ := r.earlier e
    obtain ⟨j',v'⟩ := ih k z t y g h
    exact ⟨j'+1,v'⟩

theorem complete (p : 12343 ∣ (Beacon.machine u).d) (a : 0<i) (b : 21*i≤j)
    (f : Dwell.ready x (Beacon.machine u) i) (v : Beacon.Valid m j) (w : Active (Beacon.machine u) i j s)
    (e : Halts (Beacon.machine u).next (Beacon.machine u).done j) :
    stops (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d s := by
  obtain ⟨n,l⟩ := e
  induction n generalizing j s with
  | zero => exact ⟨0,.halt (halt f w l)⟩
  | succ n ih =>
    by_cases g : (Beacon.machine u).done j
    · exact ⟨0,.halt (halt f w g)⟩
    obtain ⟨y,t,s',r,h⟩ := cycle p a b f v w g
    exact r.follow (ih t y h l)

theorem event (p : 12343 ∣ (Beacon.machine u).d) (a : 0<i)
    (f : Dwell.ready x (Beacon.machine u) i) (v : Beacon.Valid m (21*i)) :
    stops (turn x (bias (Beacon.machine u).d i)) (Beacon.machine u).d startState ↔
      Halts (Beacon.machine u).next (Beacon.machine u).done (21*i) := by
  obtain ⟨s,r,w⟩ := setup a f
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨k,_,y⟩ := r.earlier e
    exact sound p a (Nat.le_refl _) f v w y
  exact fun l => r.follow (complete p a (Nat.le_refl _) f v w l)

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
