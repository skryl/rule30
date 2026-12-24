import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellSurface

/-!
A premature or late turn can also produce a valid first split. The unused delay changes the destination.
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

variable {M : Machine} {x : Row} {d i j n m h r b : Nat} {p q : Point}

theorem extend (d i j w m t : Nat) :
    place d i j w (m+t)=Flow.Paths.join (place d i j w m) (beat 3 t (12*t)) := by
  rw [place,place,Balanced.sum,frames,frames,cost,cost,Nat.mul_add]
  congr 1 <;> omega

theorem flight (r b h k : Nat) :
    point (beat 3 r b) h k=Flow.Paths.join
      (beat 3 (r+(21-h)*k) (b+(14*((21-h)*k)+h*k))) GuardRun.gate := by
  rw [point,Flash.atGate,Flash.wall,←Balanced.associating,Balanced.sum]

theorem closing (f : ready x M i) (u : 0<h) (a : b+h*m=14*r+charge M.d*i)
    (t : r+(21-h)*m=frame M.d i n) :
    scan x (beat 3 r b) h q ↔ q=strike M.d i n := by
  have l (k : Nat) (y : k<m) : GuardRun.guard x (point (beat 3 r b) h k)=(true,true) := by
    have := Nat.mul_lt_mul_of_pos_left y u
    rw [flight,pair f _ (by omega),if_neg (by omega)]
  have e : point (beat 3 r b) h m=strike M.d i n := by
    rw [flight,strike,hit,Flash.wall,t]
    congr 2;omega
  have y := GuardRun.walk (x:=x) (p:=q) (point (beat 3 r b) h) (course h) m
    (series _ _) l (by rw [e];exact (reports f _).1)
  rw [e] at y
  simpa only [scan,point,Nat.mul_zero,show Flash.atGate 0 0=GuardRun.gate from rfl] using y

theorem atFrame (s : Supported M) (l : i≤j) (u : ¬M.done j) :
    initialFrame M.d i j (delay M j)+(21-key M j)*length M.d (M.next j)=frame M.d i (M.next j) := by
  have e := quantity s l u
  have y := (bounds (s.2.2 j u).1).2
  have a := account M.pos (Nat.le_trans l (Nat.le_of_lt (Flash.grows s.1 u)))
  have t : 21*length M.d (M.next j)=beta M.d*M.next j := by
    rw [length,beta,←Nat.mul_assoc,←Nat.mul_assoc 21]
  have k : (21-key M j)*length M.d (M.next j)+key M j*length M.d (M.next j)=
      21*length M.d (M.next j) := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  omega

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
