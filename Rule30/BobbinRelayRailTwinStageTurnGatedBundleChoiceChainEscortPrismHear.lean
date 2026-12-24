import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismReturn

/-!
One to five primary pins choose the outgoing stride.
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

variable {x : Row} {p : Point} {d k h c : Nat}

def slot (k : Nat) : Fin 6 := ⟨k%6,Nat.mod_lt _ (by decide)⟩
def way (h : Nat) := direction (slot (h%7-1))

theorem name (a : Dwell.lane h) : (way h).val=h := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem heard (b : 882≤d) (g : Beacon.heard x d p h) (y : 0<k) (e : k≤h%7-1) :
    Path x d c (.hear 1) (Flow.Paths.join p (Beacon.receiver d 1))
      (.hear (slot k)) (Flow.Paths.join p (Beacon.receiver d k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases a : k=0
    · subst k;exact .inl ⟨rfl,rfl⟩
    refine .inr ((ih (by omega) (by omega)).link ?_)
    have v : select d true false (.hear (slot k))=some (receive d (slot (k+1))) := by
      have r : k%6=k := Nat.mod_eq_of_lt (by omega)
      simp [select,slot,r]
    apply transfer b v
    · intro s t
      have m := g.2.1 k (by omega) (by omega)
      rw [Beacon.test] at m
      rw [pinHear x t,m]
    rw [receiver,Balanced.associating,(Beacon.causalRead d).2 k]

def depart (p : Point) (h k : Nat) :=
  Flow.Paths.join p (Flash.wall ((21-h)*k) (h*k))

theorem takeoff (b : 882≤d) (k : Fin 6) :
    Flow.Paths.join (Beacon.receiver d k.val) (delta (relaunch d k))=
      Flash.wall ((21-(direction k).val)*Beacon.skip d) ((direction k).val*Beacon.skip d) := by
  have y := (factors b k (direction k)).1
  rw [Beacon.receiver,Flash.wall,Flash.wall,Beacon.stamp,Beacon.stamp]
  apply Prod.ext <;>
    dsimp only [Flow.Paths.join,delta,Tandem.point,relaunch] <;> omega

theorem read (b : 882≤d) (g : Beacon.heard x d p h) :
    Leg x d c (.hear 1) (Flow.Paths.join p (Beacon.receiver d 1))
      (.gate (way h)) (depart p h (Beacon.skip d)) := by
  have y := Beacon.between g.1
  have e : (slot (h%7-1)).val=h%7-1 := Nat.mod_eq_of_lt (by omega)
  apply (heard (c:=c) b g (k:=h%7-1) (by omega) (Nat.le_refl _)).link
  apply transfer (m:=relaunch d (slot (h%7-1))) b (a:=false) (b:=false) rfl
  · intro s t
    have z := g.2.2
    rw [Beacon.test] at z
    rw [pinHear x t,z]
  have t := takeoff b (slot (h%7-1))
  rw [e] at t
  rw [Balanced.associating,t]
  rw [←show way h=direction (slot (h%7-1)) from rfl,name g.1]
  rfl

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
