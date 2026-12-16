import Rule30.CompassQueueFlareResendSharp

/-! Flip the generated high on a diagnostic trajectory. The
third qualified low is delayed by 1,408 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

def cut (n : Nat) := Copy.flip (run (board n true) 98) (site n+111)
def reset (n : Nat) := run (cut n) 1

private def verify (z : Nat) :=
  (Rounds.cycle z%16==8) &&
  scan (fun _ => false) (fun i => decide (i≠182)) 0 183 (Rounds.depart 10 111 z 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem tested : waits verify 8 (fuel true)=true := by decide +kernel

variable (n : Nat)

theorem runEdit (j : Nat) (l : j≤182) :
    sample (reset n) (site n) j false (decide (j≠182)) := by
  obtain ⟨z,q,b,c,_⟩ := Rounds.through (ready n true) (top n true) tested
  rw [verify,Bool.and_eq_true,beq_iff_eq] at q
  have g := Rounds.rearmFlip (i:=10) (r:=1) (e:=111) b c q.1 (by decide) (by decide)
  have v := Rounds.track (i:=10) (e:=111) b c 1 (by decide) (by decide)
  have u := checked g v q.2 j (by omega)
  rw [←run_add,Nat.zero_add] at u
  exact u

theorem start : Port.Rest (reset n) (site n) := (runEdit n 0 (by decide)).1

theorem later :
    Port.firstDouble (reset n) (site n) 182 ∧
    Port.firstPulse (reset n) (site n) 2011 ∧
    first (reset n) (2042+26*n) ∧
    Column.Heartbeat.breaks (reset n) (2041+26*n) := by
  have u (i : Nat) (l : i<182) : ¬data (reset n) (site n) i := by
    intro r
    have z := (runEdit n i (by omega)).2.2.symm.trans r
    rw [decide_eq_true (by omega)] at z;contradiction
  exact nextData (k:=182) (start n) (fun i l p => u i (by omega) p.2)
    (by decide) (runEdit n 182 (by decide)).2.2 (fun i _ l => u i l)

theorem deferred (t : Nat) (l : t≤2011) :
    arrival (run (reset n) t) (site n) ↔ t=2011 := by
  rw [arrived (start n) (later n).1 l,(runEdit n (t/11) (by omega)).2.2,
    decide_eq_false_iff_not]
  omega

theorem removed :
    ¬arrival (run (cut n) (702-98)) (site n) ∧
    Port.Rest (run (cut n) (704-98)) (site n) := by
  rw [show 702-98=1+603 from rfl,show 704-98=1+11*55 from rfl,run_add,run_add]
  exact ⟨fun v => absurd ((deferred n 603 (by decide)).mp v) (by decide),
    (runEdit n 55 (by decide)).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example
