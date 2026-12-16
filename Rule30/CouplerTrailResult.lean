import Rule30.CouplerTrailArrival

/-! The autonomous fixed receiver is exact on every labelled
comparison, with no upper bound on prior generated work. -/
namespace Rule30.Coupler.Corridor.Trail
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
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

open Column.Heartbeat (breaks intact)
variable (w : Word) (a b : Bool) (r : Nat)

theorem projection (i : Nat) (h : live source (input w a b) i) :
    let y : Row := fun j => run (row w a b r) (moment (records w a b) i)
      (center w a b r+j+↑(moment (records w a b) i))
    (mount w a b r).clock.State (config source (input w a b) i) y ∧
    ((∃ t,(mount w a b r).clock.Move source.size (Queue.data source).length y t)
      ↔ atStep w a b i≠[]) := by
  dsimp only
  have z : (mount w a b r).clock.State (config source (input w a b) i) (fun j =>
      run (row w a b r) (moment (records w a b) i) (center w a b r+j+↑(moment (records w a b) i))) :=
    ⟨3*i,(Focus.Path.reaches h).1,funext (physical w a b r i h)⟩
  exact ⟨z,((mount w a b r).clock.transition (mount w a b r).enabled z).1⟩

theorem detects : Column.detects (row w a b r) ↔ expires w a b := by
  rw [row,(landed w a b r).alarm (by unfold rankAt date;omega) (timings w a b r).1,Ne,Trail.head,Classical.not_not]

theorem report : rings (row w a b r) ↔ expires w a b :=
  (Column.equivalence (corridor w a b r).start.ready.armed).symm.trans (detects ..)

theorem fixed : Column.detects ((code r).row (a::b::w)) ↔ ∃ t,
    halted (iterateSource next (initial source (input w a b)) t) := by
  rw [encoded];exact detects ..

theorem first (h : expires w a b) :
    breaks (row w a b r) (605*depth w a b r+171) ∧
    Column.initialPair (row w a b r) (605*depth w a b r+170) := by
  have v : breaks (row w a b r) (605*depth w a b r+171) :=
    (landed w a b r).first (by unfold rankAt date;omega) (timings w a b r).1 (fun e => (head a b w).mp e h)
  exact ⟨v,(Column.Heartbeat.pair_time (corridor w a b r).start.ready.armed).mp v⟩

theorem protectedClock (h : ¬expires w a b) : intact (row w a b r) :=
  (landed w a b r).silent (by unfold rankAt date;omega) (timings w a b r).1 ((head a b w).mpr h)

def edited (w : Word) (a b : Bool) (r t : Nat) := Copy.flip (run (row w a b r) t) (track w a b r t)

theorem changed (t : Nat) (h : t≤length (depth w a b r)) :
    Rightmost (run (edited w a b r t) (length (depth w a b r)-t))
      (run (row w a b r) (length (depth w a b r))) (pin (depth w a b r)) := by
  have g : Rightmost (edited w a b r t) (run (row w a b r) t) (track w a b r t) := by
    constructor
    · simp [edited,Copy.flip]
    intro i l
    rw [edited,Copy.flip,if_neg (by omega)]
  have v := g.after (length (depth w a b r)-t)
  rw [←run_add,Nat.add_sub_of_le h,
    show track w a b r t+↑(length (depth w a b r)-t:Nat)=pin (depth w a b r) by
      unfold track Terminal.ray;omega] at v
  exact v

theorem earlyEdit :
    run (edited w a b r (visit w a b 0)) (length (depth w a b r)-visit w a b 0)
      (pin (depth w a b r))=(!(a==b)) := by
  have e := (changed w a b r _ (Nat.le_of_lt (delayed ..))).1
  rw [arrival] at e
  exact Bool.eq_not_of_ne e

theorem veto : rings (edited w a b r (length (depth w a b r))) ↔ ¬expires w a b := by
  rw [edited,track,Terminal.ray,Int.sub_add_cancel,←report w a b r]
  exact (landed w a b r).diagnostic (by unfold rankAt date;omega) (timings w a b r).1

end Rule30.Coupler.Corridor.Trail
