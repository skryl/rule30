import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemTime

/-!
Simultaneous positions in the two scans and their connecting moves.
Only one of the two sensors reads cells in each phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {G d a c : Nat} {b : Bool}

def out (G d k : Nat) := point G (outward G d k) (depart G d k)
def clockOut (G d : Nat) (b : Bool) (k : Nat) := point G (seen G d b k) (depart G d k)
def settle (G d x : Nat) := point G (correction G d x) (wait G d x)

def reach (G d a c k t : Nat) :=
  outward G d k+correction G d (phase G k)+scan G d a c t
def common (G d a c k t : Nat) :=
  cycle G*(reach G d a c k t+d*coarse G k)+d*t
def track (G d a c k t : Nat) :=
  point G (reach G d a c k t+d*wheel G d a c t) (common G d a c k t)
def probe (G d : Nat) (b : Bool) (a c k t : Nat) :=
  point G (reach G d a c k t+drift G d b k) (common G d a c k t)
def endFrame (G d a c k t : Nat) :=
  reach G d a c k t+correction G d (residue G d a c t)
def finish (G d a c k t : Nat) := common G d a c k t+wait G d (residue G d a c t)
def main (G d a c k t : Nat) :=
  point G (endFrame G d a c k t+d*wheel G d a c t) (finish G d a c k t)
def side (G d : Nat) (b : Bool) (a c k t : Nat) :=
  point G (endFrame G d a c k t+drift G d b k) (finish G d a c k t)

theorem start (G d : Nat) (b : Bool) :
    out G d 0=(0,0) ∧ clockOut G d b 0=(0,0) := by
  cases b <;> simp [out,clockOut,point,depart,seen,drift,outward,extra,coarse]

private theorem same {G a b c d : Nat} (u : a=c) (v : b=d) : point G a b=point G c d := by rw [u,v]

theorem paired (g : 2≤G) (p : 0<d) (l : c<cycle G) (a k : Nat) (b : Bool) :
    Flow.Paths.join (out G d k) (settle G d (phase G k))=track G d a c k 0 ∧
    Flow.Paths.join (clockOut G d b k) (settle G d (phase G k))=probe G d b a c k 0 := by
  have e := (delay g d (phase G k)).2
  have u := identity G d k
  rw [out,clockOut,settle,track,probe,sum,sum,common,reach,(first p l a).1,(first p l a).2,
    Nat.mul_zero,Nat.add_zero,Nat.add_zero,depart,seen,Nat.mul_add (cycle G),Nat.mul_add (cycle G)]
  constructor <;> apply same <;> omega

theorem ends (G d a c k t : Nat) (b : Bool) :
    Flow.Paths.join (track G d a c k t) (settle G d (residue G d a c t))=main G d a c k t ∧
    Flow.Paths.join (probe G d b a c k t) (settle G d (residue G d a c t))=side G d b a c k t := by
  rw [track,settle,main,probe,side,sum,sum,endFrame,finish]
  constructor <;> apply same <;> omega

theorem timing (G d a c k t : Nat) (b : Bool) :
    (out G d k).1=(clockOut G d b k).1 ∧ (track G d a c k t).1=(probe G d b a c k t).1 ∧
    (main G d a c k t).1=(side G d b a c k t).1 := ⟨rfl,rfl,rfl⟩

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
