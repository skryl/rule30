import Rule30.CompassQueueFlareRunwayBarrier
import Rule30.CompassQueueFlareRunwayZeroRead

/-! At the Runway payload every nonempty head at index four or
later is blocked, with no restriction on the continued tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Barrier (Late LateOne contact)
open Quick.Seven.Library.Steer (Present)
open Quick.Seven.Library.Steer.Barrier (cutoff guard)
open Tower.Sentry.Canal.East (position Responds)
open Pulse (Word)
open Fast (Clock)
open Zero (host)

theorem front (b : Bool) (s : Tape) : Present (host b s).x 0 true := by
  rw [(Zero.geometry b s).1]
  cases b <;> exact prepared _

theorem ageBound (b : Bool) (s : Tape) : (host b s).E≤55 := by
  rw [(Zero.geometry b s).2.2.2]
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a c => cases a <;> cases c <;> decide

theorem cutoffTime : cutoff 0 alarm=28644 := by decide

theorem blockedTime (b : Bool) (s : Tape) (t : Nat) :
    (26219≤t → Late (host b s) 0 2593 t) ∧
    (22006≤t → LateOne (host b s) 0 2593 t) := by
  have h := ageBound b s
  unfold Late LateOne
  rw [(Zero.geometry b s).2.1,
    show Quick.Seven.Library.Steer.Barrier.limit 0 2593=28644 by decide]
  omega

variable {b : Bool} {s : Tape} {u i : Nat} {v : Word}

theorem late (l : 4≤i) (h : (host b s).E+u=launch (3*i) v) (e : v≠[]) :
    Late (host b s) 0 2593 ((host b s).P*u) := by
  apply (blockedTime b s _).1
  have a := ageBound b s
  have d : 4≤body v := by
    cases v with
    | nil => contradiction
    | cons => rw [body];omega
  have j : 4096≤2^(3*i) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤3*i)
  have k := Nat.mul_le_mul_left (2^(3*i)) (by omega : 5≤body v+1)
  rw [formula] at h
  rw [(Zero.geometry b s).2.1]
  omega

theorem neverReturns (l : 4≤i) (h : (host b s).E+u=launch (3*i) v) (e : v≠[])
    (d : Nat) :
    let c := host b s
    ¬Responds (run c.x (c.P*u)) (position c (3*i) u) 2593 d :=
  Barrier.forever (front b s) h (.inl ⟨e,late l h e⟩) d

def fromFour (c : Clock) (t : Nat) (j : Int) :=
  ∃ i u v, 4≤i ∧ c.E+u=launch (3*i) v ∧ v≠[] ∧
    c.P*u=t+1 ∧ position c (3*i) u≤j

theorem simultaneous {z : Nat → Row} (p : z 0=Programs.layout b s)
    (g : ∀ t j,z (t+1) j≠Rule30.step (z t) j → fromFour (host b s) t j) :
    (∀ n,∀ j≤2593,z n j=run (Programs.layout b s) n j) ∧
    ∀ n,alarm.fires (z n) ↔ alarm.fires (run (Programs.layout b s) n) := by
  have a : ∀ n,∀ j≤2593,z n j=run (Programs.layout b s) n j := by
    rw [←(Zero.geometry b s).1]
    apply Barrier.allContacts (front b s) (p.trans (Zero.geometry b s).1.symm)
    intro t j e
    obtain ⟨i,u,v,l,h,y,d,f⟩ := g t j e
    refine ⟨3*i,u,v,h,d,f,.inl ⟨y,?_⟩⟩
    rw [←d]
    exact late l h y
  refine ⟨a,fun n => Quick.Seven.Library.Steer.Barrier.reads _ ?_⟩
  intro j _ l
  exact a n j l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
