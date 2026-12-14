import Rule30.CompassLift
import Rule30.CompassLane

/-!
With one preparation for every starting count the zero flag becomes
the position of an eastbound signal. From a positive count any strictly
smaller positive count can be reached by a command independent of the
starting value, with a cost of five source cells per unit removed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Motion (Tape)
open Schedule (atTime)
open FiniteDriver (Machine)

def raise := Line.load Lift.patch 931 1252
def subtract (n : Nat) := Line.load (stock 0) (230*n) (5*n)

variable {x : Row} {w : Tape} {c n : Nat}

theorem Ready.raise (h : Ready c (Port.raise w) x) :
    Ready (Lift.store c) w (atTime x 931 1252) := by
  have e := Lift.raised h.1
  exact Line.Active.next (p:=Lift.patch) h (by unfold Lift.store; split <;> decide)
    (by decide) e.1 e.2

theorem Ready.subtract (h : Ready c (Port.subtract n w) x) (lt : n<c) :
    Ready (c-n) w (atTime x (230*n) (5*n)) := by
  have a := h.1.noKick
  rw [form,if_neg (by omega : c≠0),
    show (full false x)=Line.install (stock 0) x by funext j;simp [full,Line.install]] at a
  have e := a.right (23*n)
  rw [Nat.zero_add,show 10*(23*n)=230*n by omega,
    show gap c-9*↑(23*n:Nat)=gap (c-n)-↑(5*n:Nat) by
      rw [gap,if_neg (by omega),gap,if_neg (by omega)];omega] at e
  refine Line.Active.next (p:=stock 0) h (by omega) (by omega) e.1 ?_
  intro t ht j lo
  have g := gap_nonneg (c-n)
  exact e.2 t ht j (by omega)

def raiseCode := Line.machine Lift.patch 931 1252
def subtractCode (n : Nat) := Line.machine (stock 0) (230*n) (5*n)

theorem raise_ok (w : Tape) : raiseCode.run w=raise w := Line.machine_eq _ _ _ _
theorem subtract_ok (n : Nat) (w : Tape) :
    (subtractCode n).run w=subtract n w := Line.machine_eq _ _ _ _

theorem raise_delayed : raiseCode.delayed := Line.delayed _ _ _ (by decide)

end Rule30.Rotor.Front.Pair.Compass.Port
