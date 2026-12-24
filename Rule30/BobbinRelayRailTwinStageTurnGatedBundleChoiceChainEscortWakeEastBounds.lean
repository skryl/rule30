import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastLift

/-!
Explicit dimensions for pulling a periodic interval from any fixed eastern offset back to the moving marker.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

variable {M : Machine} {x : Row} {G : Nat} {a b p : Int}

def windup (G d : Nat) (a : Int) := (a+↑(2*length G d:Nat)+53-408).toNat
def cost (G d : Nat) (a : Int) := duration G d*windup G d a
def ceiling (G d : Nat) (a p : Int) := mass p (cost G d a)
def lock (G d : Nat) (a p : Int) := (ceiling G d a p).toNat
def wait (G d : Nat) (a p : Int) := lock G d a p+windup G d a

def border (G d : Nat) (a p : Int) : Int :=
  408+margin (ceiling G d a p) (duration G d*lock G d a p)+
    ↑(length G d*wait G d a p:Nat)+Rule30.TrackFront.Wake.trim p (cost G d a)

theorem movement (h : Room M G) (k : Nat) :
    duration G M.d*k+speed G M.d*k=length G M.d*k ∧ k≤length G M.d*k := by
  have y : 0<length G M.d := by rw [spanEq];exact wide h
  rw [←Nat.add_mul,(stride h).2.2]
  exact ⟨rfl,Nat.le_mul_of_pos_left _ y⟩

theorem enough (h : Room M G) (a : Int) :
    a-↑(length G M.d*windup G M.d a:Nat)≤408-↑(2*length G M.d:Nat)-53 := by
  have e := (movement h (windup G M.d a)).2
  unfold windup at *
  omega

theorem shiftTile (h : Room M G) (k : Nat) (r : Tile (row x G M.d 0 k) a b p) :
    Tile (Rule30.run x (duration G M.d*k)) (a-↑(speed G M.d*k:Nat))
      (b-↑(speed G M.d*k:Nat)) p := by
  intro i l u
  have e : ∀j,row x G M.d 0 k j=
      Rule30.run x (duration G M.d*k) (j-↑(speed G M.d*k:Nat)) := by
    intro j
    simpa only [Nat.add_zero,Rule30.run] using position h x k 0 j
  have q := r (i+↑(speed G M.d*k:Nat)) (by omega) (by omega)
  rwa [e,e,show i+↑(speed G M.d*k)+p-↑(speed G M.d*k)=i+p by omega,
    show i+↑(speed G M.d*k)-↑(speed G M.d*k)=i by omega] at q

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
