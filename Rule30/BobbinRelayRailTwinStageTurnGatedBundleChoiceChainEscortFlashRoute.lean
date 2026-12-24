import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashLine

/-!
A finite command selects one hop and one stride. Both respect the light cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

open GuardRun (guard)
variable {M : Machine} {d i j r a b t z u v : Nat} {x : Row}

def reach (d t z : Nat) := beta d*z-units d*t
def clear (d t z : Nat) := units d*t<beta d*z
def course (d t z : Nat) := wall (reach d t z) (units d*t)
def test (d t z : Nat) := atGate (reach d t z) (units d*t)
def route (d r a b k : Nat) := test d (r+d*k) (b+a*k)

theorem clearAt (p : 0<d) (a : t≤d) (b : 2*d≤z) : clear d t z := by
  have u := Nat.mul_le_mul_left (units d) a
  have v := Nat.mul_le_mul_left (beta d) b
  rw [Nat.mul_left_comm] at v
  have e : units d*d+54*d=2*(beta d*d) := by
    rw [units,Nat.add_mul,beta,Nat.add_mul];omega
  unfold clear;omega

theorem direct (g : Fast M) (l : ¬M.done j) :
    clear M.d (j%M.d) (Charged.line M j).b ∧ clear M.d M.d (Charged.line M j).a :=
  ⟨clearAt M.pos (Nat.le_of_lt (Nat.mod_lt _ M.pos)) (Nat.le_trans (g.2 j l)
    (Nat.le_of_lt (g.1.2 j l))),clearAt M.pos (Nat.le_refl _) (g.2 j l)⟩

theorem together (h : clear d t z) (k : clear d u v) :
    clear d (t+u) (z+v) ∧ reach d (t+u) (z+v)=reach d t z+reach d u v := by
  unfold clear at *
  unfold reach
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem alongPath (h : clear d r b) (k : clear d d a) (m : Nat) : clear d (r+d*m) (b+a*m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact (together ih k).1

theorem stride (h : clear d r b) (k : clear d d a) (m : Nat) :
    route d r a b (m+1)=Flow.Paths.join (route d r a b m) (course d d a) := by
  rw [route,route,test,test,course,linear,Nat.mul_succ,Nat.mul_succ,
      ←Nat.add_assoc,←Nat.add_assoc,(together (alongPath h k m) k).2,Nat.mul_add (units d)]

theorem safeCourse (d t z : Nat) : localStep (test d t z) ∧ localStep (course d t z) := by
  refine ⟨?_,Balanced.localBeat ..⟩
  have e : localStep (course d t z) := Balanced.localBeat ..
  change localStep (Flow.Paths.join (course d t z) GuardRun.gate)
  dsimp only [Flow.Paths.join,localStep,GuardRun.gate] at *
  omega

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
