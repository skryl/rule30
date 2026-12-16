import Rule30.WatchHeadCanalSoloWaitPulse

/-! No deadline for an autonomous sender satisfying the port
condition. Only the external specification uses the moving site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def visit (j : Int) (k : Nat) := j+2*↑k
def Stream (x : Row) (j : Int) := ∀k : Nat,
  Waiting (run x (22*k)) (visit j k) →
    Miss (run x (22*k)) (visit j k) ∨ Signal (run x (22*k)) (visit j k)
def Hit (x : Row) (j : Int) := ∃k : Nat,Signal (run x (22*k)) (visit j k)

variable {x : Row} {j : Int} {k : Nat}

theorem cycle (h : Waiting x j)
    (e : ∀i<k,Miss (run x (22*i)) (visit j i)) :
    Waiting (run x (22*k)) (visit j k) := by
  induction k with
  | zero => simpa [run,visit]
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show visit j (k+1)=visit j k+2 by unfold visit;omega]
    exact (ih (fun i l => e i (by omega))).next (e k (by omega))

theorem before (l : 137≤j) (a : Waiting (run x (22*k)) (visit j k))
    {d : Nat} (u : d<22) : run x (22*k+d) 0=beatAt j (22*k+d) 0 := by
  rw [run_add,a.shield d 0 (by unfold visit;omega)]
  unfold visit beatAt Steer.wall Steer.base
  congr 2;omega

theorem silence (h : Waiting x j) (l : 137≤j)
    (e : ∀i : Nat,Miss (run x (22*i)) (visit j i)) : Quiet x j := by
  intro t
  have q := before l (cycle (k:=t/22) h (fun i _ => e i)) (d:=t%22) (by omega)
  rwa [show 22*(t/22)+t%22=t by omega] at q

theorem waitingOrAlarm (h : Waiting x j) (l : 137≤j) (g : Stream x j)
    (k : Nat) : Waiting (run x (22*k)) (visit j k) ∨ Alarm x := by
  induction k with
  | zero => exact .inl (by simpa [run,visit])
  | succ k ih =>
    rcases ih with a|a
    · rcases g k a with e|e
      · rw [Nat.mul_succ,run_add,show visit j (k+1)=visit j k+2 by unfold visit;omega]
        exact .inl (a.next e)
      exact .inr (Retry.later (a.report e (by unfold visit;omega)))
    exact .inr a

theorem detector (h : Waiting x j) (l : 137≤j) (g : Stream x j) :
    Alarm x ↔ Hit x j := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro f
    have misses : ∀k : Nat,Miss (run x (22*k)) (visit j k) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih => exact (g k (cycle h ih)).resolve_right (fun e => f ⟨k,e⟩)
    exact Armed.quiet (silence h l misses) a
  rintro ⟨k,e⟩
  rcases waitingOrAlarm h l g k with a|a
  · exact Retry.later (a.report e (by unfold visit;omega))
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
