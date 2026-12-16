import Rule30.CouplerCrownArrival

/-! The fixed two-tick report is exact on the two-bit comparison,
including perpetual silence. The early and delivery edits below
are separate diagnostics. -/
namespace Rule30.Coupler.Corridor.Crown
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)

open Column.Heartbeat (breaks intact)
variable (a b : Bool) (r : Nat)

theorem projection (i : Nat) (h : live source (input a b) i) :
    let y : Row := fun j => run (row a b r) (moment (records a b) i)
      (center a b r+j+↑(moment (records a b) i))
    (mount a b r).clock.State (config source (input a b) i) y ∧
    ((∃ t,(mount a b r).clock.Move source.size (Queue.data source).length y t)
      ↔ atStep a b i≠[]) := by
  dsimp only
  have z : (mount a b r).clock.State (config source (input a b) i) (fun j =>
      run (row a b r) (moment (records a b) i) (center a b r+j+↑(moment (records a b) i))) :=
    ⟨3*i,(Focus.Path.reaches h).1,funext (physical a b r i h)⟩
  exact ⟨z,((mount a b r).clock.transition (mount a b r).enabled z).1⟩

theorem detects : Column.detects (row a b r) ↔ expires a b := by
  rw [row,(landed a b r).alarm (by decide) (span ..),Ne,generatedHead,Classical.not_not]

theorem report : rings (row a b r) ↔ expires a b :=
  (Column.equivalence (corridor a b r).start.ready.armed).symm.trans (detects ..)

theorem fixed : Column.detects ((code r).row [a,b]) ↔ ∃ t,
    halted (iterateSource next (initial source (input a b)) t) := by
  rw [encoded];exact detects ..

theorem first (h : expires a b) :
    breaks (row a b r) (605*depth a b r+171) ∧
    Column.initialPair (row a b r) (605*depth a b r+170) := by
  have v : breaks (row a b r) (605*depth a b r+171) :=
    (landed a b r).first (by decide) (span ..) (fun e => (generatedHead ..).mp e h)
  exact ⟨v,(Column.Heartbeat.pair_time (corridor a b r).start.ready.armed).mp v⟩

theorem protectedClock (h : ¬expires a b) : intact (row a b r) :=
  (landed a b r).silent (by decide) (span ..) ((generatedHead ..).mpr h)

def edited (a b : Bool) (r t : Nat) := Copy.flip (run (row a b r) t) (track a b r t)

theorem changed (t : Nat) (h : t≤length (depth a b r)) :
    Rightmost (run (edited a b r t) (length (depth a b r)-t))
      (run (row a b r) (length (depth a b r))) (pin (depth a b r)) := by
  have g : Rightmost (edited a b r t) (run (row a b r) t) (track a b r t) := by
    constructor
    · simp [edited,Copy.flip]
    intro i l
    rw [edited,Copy.flip,if_neg (by omega)]
  have v := g.after (length (depth a b r)-t)
  rw [←run_add,Nat.add_sub_of_le h,
    show track a b r t+↑(length (depth a b r)-t:Nat)=pin (depth a b r) by
      unfold track Terminal.ray;omega] at v
  exact v

theorem earlyEdit :
    run (edited a b r (visit a b 0)) (length (depth a b r)-visit a b 0)
      (pin (depth a b r))=(!(a==b)) := by
  have e := (changed a b r _ (Nat.le_of_lt (before ..))).1
  rw [arrival] at e
  exact Bool.eq_not_of_ne e

theorem veto : rings (edited a b r (length (depth a b r))) ↔ ¬expires a b := by
  rw [edited,track,Terminal.ray,Int.sub_add_cancel,←report a b r]
  exact (landed a b r).diagnostic (by decide) (span ..)

end Rule30.Coupler.Corridor.Crown
