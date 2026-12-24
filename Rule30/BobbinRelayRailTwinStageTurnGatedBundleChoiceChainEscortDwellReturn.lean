import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellListen

/-!
The return is common to all commands. Its signed offset from the external reference decreases by one at each step.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d i j w m : Nat} {p q : Point}

def retreat := beat 3 1 12
def leave := beat 3 21 252
def back (p q : Point) := Ray (Flow.Paths.join p leave) retreat q ∧ Spine.On 3 q

def distance (d j w : Nat) := beta d*j+(base d-20)*w
def frames (d i j w m : Nat) := frame d i j+stride d*w+m
def cost (d i j w m : Nat) := 14*frame d i j+charge d*i+budget d*w+12*m
def place (d i j w m : Nat) := beat 3 (frames d i j w m) (cost d i j w m)

theorem exits (d i j w : Nat) :
    Flow.Paths.join (atSlot d i j w) leave=place d i j w 21 := by
  rw [atSlot,leave,hit,Flash.wall,Balanced.sum,Balanced.sum]
  rfl

theorem more (d i j w m : Nat) :
    place d i j w (m+1)=Flow.Paths.join (place d i j w m) retreat := by
  rw [place,place,retreat,Balanced.sum,frames,frames,cost,cost,Nat.mul_succ]
  congr 1 <;> omega

theorem options (d i j w : Nat) :
    Ray (Flow.Paths.join (atSlot d i j w) leave) retreat q ↔ ∃k,place d i j w (21+k)=q := by
  rw [exits]
  exact along (fun k => place d i j w (21+k)) rfl (fun k => more ..)

theorem relative (g : 0<d) (l : i≤j) (w m : Nat) :
    cost d i j w m+m=13*frames d i j w m+distance d j w := by
  have v := account g l
  have u := expense d w
  have y := (measures g).2.1
  have t : (base d-20)*w+40*w=stride d*w := by rw [←Nat.add_mul,stride,show base d-20+40=base d+20 by omega]
  unfold cost frames distance
  omega

theorem line (g : 0<d) (l : i≤j) :
    Spine.On 3 (place d i j w m) ↔ m=distance d j w := by
  rw [place,Spine.onLine (by decide),show scale 3-1=13 by decide]
  have := relative g l w m
  omega

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
