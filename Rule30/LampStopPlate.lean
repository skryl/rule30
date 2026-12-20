import Rule30.LampStopShuttleSwitchSource
import Rule30.TrackSpoolSwitchTurn

/-!
Start after the length-only selection of Track letters. A third
state remembers that no live symbol has arrived. On the first
one the index supplies the current phase. Every later zero toggles
it. This works on every binary word including empty.
-/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def substitution (P w : Word) :=
  TrackSpool.Switch.config P false false (w.flatMap (Track.emit P))
def thinning (P w : Word) :=
  TrackSpool.Switch.config P (TrackSpool.Switch.finish false w) false
    (TrackSpool.Switch.writes P false false w)
def clear (w : Word) := ∀ b∈w,b=false
def phase (i : Bool) (s : Fin 3) := if s=2 then i else decide (s=1)
def select (i b : Bool) : Commands :=
  if b then if i then [0,2,0,1,0] else [0,0,2,0,1] else [0,0,0,0,0]
def next (i b : Bool) (s : Fin 3) := trit.execute s (select i b)
def scan (i : Bool) (s : Fin 3) : Word → Fin 3
  | [] => s
  | b::w => scan (!i) (next i b s) w

theorem follows (P w : Word) (e : P.length%2=0) :
    thinning P w=Code.epoch (substitution P w) 2 := by
  have a := TrackSpool.Switch.next e false false w
  have q := Weave.at_round (Track.machine P).compile (false,w.flatMap (Track.emit P)) 1
  rw [Weave.Machine.simulated] at q
  have t : (Track.machine P).state (false,w.flatMap (Track.emit P)) 1 =
      (TrackSpool.Switch.finish false w,TrackSpool.Switch.writes P false false w) := a
  rw [t] at q
  exact q.symm

theorem size (i b : Bool) : (select i b).length=5 := by cases i <;> cases b <;> rfl

theorem step : ∀ i b : Bool,∀ s : Fin 3,
    phase (!i) (next i b s)=TrackSpool.Cross.next (phase i s) b ∧
    (next i b s=2 ↔ s=2 ∧ b=false) := by decide +kernel

theorem count (i : Bool) (l : Nat) : ((!i) ^^ decide (l%2=1)) = (i ^^ decide ((l+1)%2=1)) := by
  by_cases d : l%2=1
  · rw [decide_eq_true d,decide_eq_false (by omega)];cases i <;> rfl
  rw [decide_eq_false d,decide_eq_true (by omega)];cases i <;> rfl

theorem carry (i : Bool) (s : Fin 3) (w : Word) :
    phase (i ^^ decide (w.length%2=1)) (scan i s w)=TrackSpool.Switch.finish (phase i s) w := by
  induction w generalizing s i with
  | nil => cases i <;> rfl
  | cons b w ih =>
    rw [scan,List.length_cons,←count,ih,(step _ _ _).1,TrackSpool.Switch.finish]

theorem silent (i : Bool) (s : Fin 3) (w : Word) :
    scan i s w=2 ↔ s=2 ∧ clear w := by
  induction w generalizing s i with
  | nil => simp [scan,clear]
  | cons b w ih =>
    rw [scan,ih,(step _ _ _).2]
    simp [clear,and_assoc]

end Rule30.LampStop.Plate
