import Rule30.CopperGuardDuet

/-!
A uniform source for the outlet. Every intermediate state can be
read on two physical cells. No output bit is used to form the row.
-/
namespace Rule30.Copper.GuardDuet
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Watched.Control (build)
open Watched.Control.Motion (start journey result)
open Watched.Control.Motion.Duet (Map State second compute Holds word literal)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks prepare prep started)
set_option maxRecDepth 8192

open Watched.Control.Motion (part)
open Watched.Control.Motion.Duet (prime init_size)
open Watched.Control.Motion.Duet.Sync (cycle)

def span (n : Nat) := ticks n + 4
def operand (c : Row) (fs : List Map) (s : State) :=
  start (prepare fs) (rail c) (literal s 0)
def plate (c : Row) (fs : List Map) (s : State) :=
  place (operand c fs s) (2-↑(span fs.length))
def core (fs : List Map) (s : State) := result (prepare fs) (literal s 0)
def offset (n k : Nat) : Int := ↑(span n)-2+↑(1056*k:Nat)

variable (c : Row) (fs : List Map) (s : State)

theorem holds : Holds (core fs s) (compute fs s) := (started fs s _).2

theorem signal : frame (plate c fs s) (span fs.length)=out c (core fs s) := by
  funext i
  rw [plate,frame,translate,show 2-↑(span fs.length)+(i+↑(span fs.length))=i-2+↑(4:Nat)
    by omega,span,run_add,operand,←(show
      Watched.Control.Motion.time (prepare fs)=ticks fs.length from (prep fs).2),
    journey (started fs s 0).1]
  rfl

theorem cells (f g : List Map) (e : fs=f++g) :
    let y := run (plate c fs s) (ticks f.length)
    let k := offset fs.length g.length
    y (k+4)=primary (compute f s) ∧ y (k+36)=second (compute f s) := by
  subst fs
  dsimp only
  rw [plate,translate,translate,offset,
    show ∀a b d : Int, 2-a+(a-2+b+d)=b+d by intros;omega,
    show ∀a b d : Int, 2-a+(a-2+b+d)=b+d by intros;omega,
    operand,ticks,run_add,prepare,←init_size.2,part (prime s 0).1]
  exact cycle (prime s 0).2 f g _

end Rule30.Copper.GuardDuet
