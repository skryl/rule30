import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismInitial

/-!
The first high switches immediately into the common return stride.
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

variable {d i j r k c : Nat} {x : Row}

def probe (k : Nat) : Mode := .wait ⟨k%19,Nat.mod_lt _ (by decide)⟩

theorem nextTest (b : 882≤d) (z : k<18) (l : Beacon.high x (Dwell.place d i j r k)=false) :
    Leg x d c (probe k) (Dwell.place d i j r k) (probe (k+1)) (Dwell.place d i j r (k+1)) := by
  have e : select d false false (probe k)=some (strideTo (probe (k+1))) := by
    have a : k%19=k := Nat.mod_eq_of_lt (by omega)
    rw [probe,probe,select]
    simp [a,z,Nat.mod_eq_of_lt (show k+1<19 by omega)]
  apply transfer b e _ (sameStride ..)
  intro s g
  rw [pinWait x g,l]

theorem row (b : 882≤d) (z : 0<k) (a : k≤18)
    (l : ∀m,0<m → m<k → Beacon.high x (Dwell.place d i j r m)=false) :
    Path x d c (.wait 1) (Dwell.place d i j r 1) (probe k) (Dwell.place d i j r k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases y : k=0
    · subst k;exact .inl ⟨rfl,rfl⟩
    have v := ih (by omega) (by omega) (fun _ u f => l _ u (by omega))
    exact .inr (v.link (nextTest b (by omega) (l _ (by omega) (by omega))))

theorem nextGroup (b : 882≤d)
    (l : ∀k,0<k → k≤18 → Beacon.high x (Dwell.place d i j r k)=false) :
    Leg x d c (.wait 1) (Dwell.place d i j r 1) (.wait 1) (Dwell.place d i j (r+1) 1) := by
  have v := row (c:=c) b (k:=18) (by decide) (by decide) (fun _ z h => l _ z (by omega))
  apply v.link
  apply transfer (m:=roll d) b (a:=false) (b:=false) rfl _ (rollOver b ..)
  intro s g
  rw [pinWait x g,l 18 (by decide) (by decide)]

theorem beginBack (b : 882≤d) (z : 0<k) (a : k≤18)
    (l : ∀m,0<m → m<k → Beacon.high x (Dwell.place d i j r m)=false)
    (v : Beacon.high x (Dwell.place d i j r k)=true) :
    Leg x d c (.wait 1) (Dwell.place d i j r 1) .back (Dwell.place d i j r (k+1)) := by
  apply (row b z a l).link
  apply transfer (m:=strideTo .back) b (a:=true) (b:=false) rfl _ (sameStride ..)
  intro s g
  rw [pinWait x g,v]

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
