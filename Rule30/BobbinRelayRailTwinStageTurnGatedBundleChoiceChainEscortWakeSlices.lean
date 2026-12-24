import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeClock

/-!
Finite physical slices recover the count via a moving periodicity break. Their length can be any common upper bound on the later clock date plus one stock period.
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

variable {M : Machine} {x : Row} {G N n : Nat} {p q : Point}

/-- Two equally long windows, in order. Their absolute starting dates and their time
separation are not arguments to this function. -/
def count (G d N : Nat) (a b : Tape) :=
  (estimate b (length G d) N-estimate a (length G d) N)/(speed G d*3)

theorem readsFinite {a b c e : Tape} {d : Nat}
    (h : ∀t≤N+length G d,a t=c t) (k : ∀t≤N+length G d,b t=e t) :
    count G d N a b=count G d N c e := by
  rw [count,count,short h,short k]

theorem exactRange (h : Room M G) (f : Active (Flow.Relay.move x p) M G 0)
    (u : reachable p) (l : p.1≤N) :
    estimate (station x p.1) (length G M.d) N=p.2-p.1 := by
  rw [placed x u.1]
  have a := u.2
  unfold localStep at a
  exact registered h f (by omega)

theorem gap (h : Room M G) (u : reachable p) (k : Nat)
    (e : q=Flow.Paths.join p (axis G M.d 0 k)) :
    p.1≤q.1 ∧ q.2-q.1-(p.2-p.1)=speed G M.d*k := by
  have a := congrArg (·*k) (stride h).2.2
  dsimp only at a
  rw [Nat.add_mul] at a
  have z := u.1
  subst q
  dsimp only [Flow.Paths.join]
  rw [(frame ..).1,(frame ..).2]
  constructor <;> omega

theorem across (h : Room M G) (f : Active (Flow.Relay.move x p) M G 0)
    (u : reachable p) (w : q=Flow.Paths.join p (axis G M.d 0 (3*n))) (l : q.1≤N) :
    count G M.d N (station x p.1) (station x q.1)=n := by
  obtain ⟨z,a⟩ := gap h u _ w
  have y : Active (Flow.Relay.move x q) M G 0 := by
    rw [w,←Flow.Relay.joined]
    exact present h f _
  have b : reachable q := by rw [w];exact more h u _
  rw [count,exactRange h y b l,exactRange h f u (Nat.le_trans z l),a,
    ←Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.mul_pos (drift h).1 (by decide))]

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
