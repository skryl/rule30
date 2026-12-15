import Rule30.ForwardLoomRecallSwap

/-! The stationary period-two heartbeat persists from tick zero
through the write, common clearing interval and storage probe. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched.Control

theorem sustain (k x : Nat) (p : Rail) (j : Nat) (e : j<k) :
    run (line (wait k) p x) j 0=true := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    have u : run (line (wait (k+1)) p x) 1=line (wait k) p (Watched.tick true x) := by
      rw [wait,List.replicate_succ]
      exact Watched.Control.one _ _ _ (by simp)
    cases j with
    | zero => rfl
    | succ j => rw [Nat.add_comm j 1,run_add,u];exact ih _ _ (by omega)

theorem prelude (a d k r : Nat) (b : Bool) (j : Nat) (e : 2*j+1<startTime a d k) :
    Seam.beat (board a d k r b) j=true := by
  rw [Seam.beat]
  unfold startTime at e
  let u := data a d b
  let p := checkRail a d k r
  have h : 20*u.length=20*groups a d := by unfold u;rw [counts]
  by_cases l : 2*j+1<20*u.length
  · apply beat (even _) (valid (full a d b))
    rw [size];exact l
  have w := (wrote (full a d b) (pre (wait k) p)).1.eq
  change run (writer u (pre (wait k) p)) (2*j+1) 0=true
  rw [show 2*j+1=20*u.length+(2*j+1-20*u.length) by omega,run_add,w]
  exact sustain k _ p _ (by omega)

variable {x y r : Nat} (s : Probe.Split x y r) (m : Probe.extra x y r=false)
include s m

theorem always (j : Nat) : Seam.beat (Probe.source x y r) j=true := by
  rw [Seam.beat]
  by_cases l : j<r
  · rw [Probe.source,Probe.west,m]
    exact Probe.high r x Probe.settle j l
  exact s.signal.2.2.2 _ (by rw [Probe.stop,m,Bool.toNat_false];omega)

theorem preceding (j : Nat) (e : j<r) : Seam.beat (Probe.second x y r) j=true := by
  have u := s.minimum (Probe.west x y r) (2*j+1) (by rw [Probe.stop,m,Bool.toNat_false];omega)
  exact u.symm.trans (always s m j)

end Rule30.ForwardLoom.Recall
