import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellLaunch

/-!
Five fixed directions suffice. Every earlier pair is 11 and the first split lands on the next status.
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

variable {M : Machine} {i j h : Nat} {x : Row} {p q : Point}

def course (h : Nat) := Flash.wall (21-h) h
def point (p : Point) (h k : Nat) := Flow.Paths.join p (Flash.atGate ((21-h)*k) (h*k))
def scan (x : Row) (p : Point) (h : Nat) (q : Point) :=
  GuardRun.First x (course h) (Flow.Paths.join p GuardRun.gate) q

theorem series (p : Point) (h k : Nat) :
    point p h (k+1)=Flow.Paths.join (point p h k) (course h) := by
  rw [point,point,course,Balanced.associating,Flash.linear,Nat.mul_succ,Nat.mul_succ]

theorem fromLine (r h k : Nat) :
    point (Spine.beam 3 r) h k=Flow.Paths.join
      (beat 3 (r+(21-h)*k) (13*r+(14*((21-h)*k)+h*k))) GuardRun.gate := by
  rw [point,Spine.beam,Flash.atGate,Flash.wall,←Balanced.associating,Balanced.sum]
  rfl

theorem silence (f : ready x M i) (s : Supported M) (v : i≤j) (l : ¬M.done j)
    {k : Nat} (a : k<length M.d (M.next j)) :
    GuardRun.guard x (point (origin M.d i j (delay M j)) (key M j) k)=(true,true) := by
  have u := quantity s v l
  have y := (bounds (s.2.2 j l).1).1
  have b := Nat.mul_lt_mul_of_pos_left a (show 0<key M j by omega)
  rw [origin,fromLine,pair f _ (by omega),if_neg (by omega)]

theorem land (s : Supported M) (v : i≤j) (l : ¬M.done j) :
    point (origin M.d i j (delay M j)) (key M j) (length M.d (M.next j))=
      strike M.d i (M.next j) := by
  have u := quantity s v l
  have y := (bounds (s.2.2 j l).1).2
  have a := account M.pos (Nat.le_trans v (Nat.le_of_lt (Flash.grows s.1 l)))
  have t : 21*length M.d (M.next j)=beta M.d*M.next j := by
    rw [length,beta,←Nat.mul_assoc,←Nat.mul_assoc 21]
  have k : (21-key M j)*length M.d (M.next j)+key M j*length M.d (M.next j)=
      21*length M.d (M.next j) := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [origin,fromLine,strike,hit,Flash.wall]
  congr 2 <;> omega

theorem contact (f : ready x M i) (s : Supported M) (v : i≤j) (l : ¬M.done j) :
    scan x (origin M.d i j (delay M j)) (key M j) q ↔ q=strike M.d i (M.next j) := by
  have y := GuardRun.walk (x:=x) (p:=q)
    (point (origin M.d i j (delay M j)) (key M j)) (course (key M j))
    (length M.d (M.next j)) (series _ _) (fun _ => silence f s v l)
    (by rw [land s v l];exact (reports f _).1)
  rw [land s v l] at y
  simpa only [scan,point,Nat.mul_zero,show Flash.atGate 0 0=GuardRun.gate from rfl] using y

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
