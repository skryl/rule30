import Rule30.CopperGuardFieldPlan

/-!
Physical alarm on one width-selected installation of Bobbin.
The reserved contact uses a capacity bound at the common read
command R. The installer does not calculate the actual duration
of a sweep, the halt command or any output bit.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)
open GuardScreen (modulus)
open Queue.Tower.Sentry.Canal (Lower)
open Queue.Tower.Sentry.Canal.Repetition (Failed)

def bound (m n : Nat) := 5*N m n+31*R m n+6
def ref (m n : Nat) := zeros (bound m n)
def rig (m n : Nat) := GuardScreen.rail (setup m n) (E m n) (ref m n)
def T (m n : Nat) := (rig m n).socket.tick
def start (x y : Word) := CTS.initial source (code x y)
def row (x y : Word) := (rig x.length y.length).row (code x y)
def edited (x y : Word) := (rig x.length y.length).edited (code x y)

theorem floor (m n : Nat) :
    2^(R m n+bound m n+2)≤GuardScreen.target (setup m n) (ref m n) := by
  have e := GuardBobbin.lower (R m n) (false::ref m n)
  rw [List.length_cons,show (ref m n).length=bound m n from List.length_replicate] at e
  rw [show R m n+bound m n+2=R m n+(bound m n+1)+1 by omega]
  exact e

theorem fits (m n : Nat) : E m n≤GuardScreen.target (setup m n) (ref m n) := by
  apply Nat.le_trans _ (floor m n)
  apply Nat.le_trans (Nat.le_of_lt (GuardBobbin.upper 0 _))
  rw [load.length,zeros,List.length_replicate]
  exact Nat.pow_le_pow_right (by decide) (by unfold bound;omega)

variable (x y : Word)

theorem bit :
    (rig x.length y.length).bit (code x y)=false ↔ true∉x := by
  refine Iff.trans (GuardScreen.gate _ _ _ _ _ (fits _ _) (pin x y) (allowed x y) ?_)
    (test x y)
  change increment x y%modulus (r x.length y.length)≤2^bits x.length y.length
  rw [screened]
  exact small x y

theorem halts : Halts CTS.next CTS.halted (start x y) ↔ true∉x := stop _ _ _ x y

theorem exactAlarm :
    Watched.alarm.eventually (row x y) ↔ Halts CTS.next CTS.halted (start x y) := by
  rw [row,Rail.exactAlarm,bit,halts]

theorem broken :
    Failed (run (row x y)) 0 ↔ Halts CTS.next CTS.halted (start x y) := by
  rw [row,Rail.broken,bit,halts]

theorem value : (rig x.length y.length).bit (code x y)=flag x := by
  have h := (bit x y).trans (falseFlag x).symm
  exact (show ∀ p q : Bool, (p=false ↔ q=false) → p=q by decide) _ _ h

theorem capture :
    run (row x y) (T x.length y.length) (rig x.length y.length).origin=flag x :=
  ((rig x.length y.length).capture _).trans (value _ _)

theorem report (h : true∉x) :
    Watched.Control.First (row x y) (rig x.length y.length).due :=
  (rig x.length y.length).report _ ((bit x y).mpr h)

theorem quiet (h : true∈x) (t : Nat) : ¬Watched.alarm.fires (run (row x y) t) :=
  (rig x.length y.length).quietForever _ ((value x y).trans ((trueFlag x).mpr h)) t

theorem uniform (t : Nat) (l : t≤(rig x.length y.length).due) :
    Lower (run (row x y) t) 0 (GuardCompact.base (rig x.length y.length).lodge+t) :=
  (rig x.length y.length).uniform (code x y) _ l

theorem veto (h : true∉x) (t : Nat) : ¬Watched.alarm.fires (edited x y t) :=
  (rig x.length y.length).veto _ ((bit x y).mpr h) t

theorem ignite (h : true∈x) :
    Watched.alarm.fires (edited x y (rig x.length y.length).due) ∧
      ∀ t<(rig x.length y.length).due, ¬Watched.alarm.fires (edited x y t) :=
  (rig x.length y.length).ignite _ ((value x y).trans ((trueFlag x).mpr h))

end Rule30.Copper.GuardField
