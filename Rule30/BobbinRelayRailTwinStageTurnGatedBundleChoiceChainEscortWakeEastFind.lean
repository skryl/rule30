import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastMotion

/-!
The test is a predicate of a fixed finite word over the two-site alphabet. No predicted wake bits, other than the one followed by zeros, enter the comparison.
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

variable {M : Machine} {G d : Nat} {f g : Tape} {x y : Row} {z : Int}

theorem restrict (h : ∀s,z≤s → s≤through G d z → x s=y s) :
    test x G d z ↔ test y G d z := by
  have a : z≤through G d z := by unfold through;omega
  rw [test,test,h z (Int.le_refl _) a]
  constructor
  · exact fun u => ⟨u.1,fun j v w => by rw [←h j (by omega) w,u.2 _ v w]⟩
  exact fun u => ⟨u.1,fun j v w => by rw [h j (by omega) w,u.2 _ v w]⟩

def marginAt (G d : Nat) (z : Int) := (through G d z-408).toNat
def trajectory (G d : Nat) (z : Int) :=
  lane (duration G d) (speed G d) (marginAt G d z)

def recognizes (G d : Nat) (z : Int) (f : Tape) :=
  test (fun s => fetch (trajectory G d z) f (through G d z-s).toNat) G d z

theorem window (h : ∀t≤(through G d z-z).toNat,f t=g t) :
    recognizes G d z f ↔ recognizes G d z g := by
  apply restrict
  intro s l u
  exact finite _ (fun t y => h t (by omega))

theorem sight (h : Room M G) (x : Row) (s : 408≤z) :
    recognizes G M.d z (viewAt x (trajectory G M.d z)) ↔ test x G M.d z := by
  have b := stride h
  have g : Walk (trajectory G M.d z) := path b.1 b.2.1 _
  apply restrict
  intro a l u
  dsimp only
  rw [record g,trajectory,zero]
  exact congrArg x (by unfold marginAt;omega)

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
