import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashRestart

/-!
The path determined by the contact word has its next first split exactly at the successor.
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

open GuardRun (guard First)
variable {M : Machine} {d i j t : Nat} {x : Row} {p q : Point}

def path (M : Machine) (i j k : Nat) := Flow.Paths.join (launch M.d i j)
  (route M.d (j%M.d) (Charged.line M j).a (Charged.line M j).b k)

def scan (x : Row) (d r a b : Nat) (q p : Point) :=
  First x (course d d a) (Flow.Paths.join q (test d r b)) p

theorem slope (g : Fast M) (l : ¬M.done j) (i k : Nat) :
    path M i j (k+1)=Flow.Paths.join (path M i j k) (course M.d M.d (Charged.line M j).a) := by
  obtain ⟨a,b⟩ := direct g l
  rw [path,path,stride a b,Balanced.associating]

theorem atEnd (g : Fast M) (b : i≤j) (l : ¬M.done j) :
    path M i j (j/M.d)=strike M.d i (M.next j) := by
  obtain ⟨u,v⟩ := direct g l
  have w := alongPath u v (j/M.d)
  rw [path,route]
  rw [Nat.mod_add_div,Nat.add_comm (Charged.line M j).b,←Launch.value l] at w ⊢
  exact impact b w

theorem early (f : ready x M i) (b : i≤j) (a : t<j/M.d) :
    guard x (path M i j t)=(true,true) := by
  have w := Nat.mul_lt_mul_of_pos_left a M.pos
  have := Nat.mod_add_div j M.d
  exact before f b (by omega : j%M.d+M.d*t<j) _

theorem contact (f : ready x M i) (g : Fast M) (b : i≤j) (l : ¬M.done j) :
    scan x M.d (j%M.d) (Charged.line M j).a (Charged.line M j).b (launch M.d i j) p ↔
      p=strike M.d i (M.next j) := by
  have h := GuardRun.walk (x:=x) (p:=p) (path M i j) (course M.d M.d (Charged.line M j).a)
    (j/M.d) (slope g l i) (fun _ => early f b)
      (by rw [atEnd g b l];exact (reports f (Nat.le_trans b (Nat.le_of_lt (grows g l)))).1)
  rw [atEnd g b l] at h
  simpa only [scan,path,route,Nat.mul_zero,Nat.add_zero] using h

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
