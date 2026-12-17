import Rule30.TrackQuorumPursuitQuiet

/-! Eliminate small periods of the two-site selector without
enumerating candidate trajectories. A pair of dates where the
forced directions disagree excludes their time difference as
a period. -/
namespace Rule30.TrackQuorum.Pursuit.Conflict
open Scan
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def gather (m v : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,f => f
  | n+1,t,x,f =>
    let a := if 64≤t ∧ ((x >>> (t+1)) &&& m)=v then f ||| (1 <<< t) else f
    gather m v n (t+1) (act x) a

def west := gather 15 2 11385 0 (act start) 0
def east := gather 7 4 11385 0 (act start) 0

def conflict (u v p : Nat) := ((u >>> p) &&& v) ||| ((v >>> p) &&& u)

def survey : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,u,v => decide (conflict u v (n+2) ≠ 0) && survey n u v

theorem checked : survey 9999 west east=true := by decide +kernel

end Rule30.TrackQuorum.Pursuit.Conflict
