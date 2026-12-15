import Rule30.WatchHeadSieveMachine
import Rule30.WatchHeadFirstRow

/-! The two-phase table appends 1 then 0. Phase 1 is marked. Keep tap 4
and the actual four-tick moving header above a common fixed spacer.
The moving reader supplies a simulation proof only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
open FirstMark (prog goal)

inductive Tape where
  | blank | zero | one

def tape : Tape → Word
  | .blank => []
  | .zero => [false]
  | .one => [true]

def roof (w : Word) := Ray.walk (55<<<10) (1+4*launch 0 w)
def charge (w : Word) := 0x7c980+2^19*roof w
def start (w : Word) := station (charge w)
def encode := Watched.Control.encoding (fun _ => []) (fun w => seed (charge w))

theorem mounted (w : Word) : encode.row w=start w := by
  rw [encode,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

theorem enabled (w : Word) : allowed (charge w) := by
  rw [allowed,show charge w%32=0 by unfold charge;omega];decide

theorem top (w : Word) : Fast.Top (start w) 46 (roof w) := by
  intro i
  change Watched.Control.build (Watched.Control.ground 0) (seed (charge w)) (46+↑i)=_
  rw [show (46:Int)+↑i=1+↑(45+i:Nat) by omega,Watched.Control.right,
    ←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
    show seed (charge w)/2^45=roof w by
      have h : (profile 0).1<2^26 := by decide
      rw [seed,charge];omega]

theorem wall (w : Word) : Tail (start w) 0 := by
  intro i
  change Watched.Control.build (Watched.Control.ground 0) (seed (charge w)) (0-↑i)=_
  rw [Int.zero_sub,Watched.Control.left]

def clock (k : Tape) : Fast.Clock where
  x := start (tape k)
  d := 56
  P := 4
  E := launch 0 (tape k)
  B := fun j => witness 0 56 (2^(j+2))
  H := Fast.Top.returns (k:=10) (top _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (wall _).changed 56 _

theorem table (k : Tape) : (clock k).Enabled prog := by
  apply (clock k).calibration (k:=10) (top _) rfl
  rw [FirstMark.commands]
  cases k <;> decide +kernel

theorem reader (k : Tape) :
    FirstMark.marked (tape k) ↔ ∃ m, (clock k).Report 2 (Queue.data prog).length 1 m 0 :=
  (clock k).observer (p:=goal) (table k) rfl

theorem senderRay (k : Tape) : (clock k).tap 4=46 := by
  apply (clock k).locate (top _) 4
  cases k <;> decide +kernel

theorem generated :
    (clock .one).Move 2 (Queue.data prog).length ((clock .one).row 0) 49 ∧
    (clock .one).Mark 2 1 ((clock .one).row 49) ∧
    Rightmost ((clock .one).row 49) ((clock .one).row 33) 46 ∧
    run (start [true]) 196 242=false := by
  refine ⟨((clock .one).move (table .one) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    ((clock .one).mark (p:=goal) (s:=FirstMark.source [true] 1) (n:=49)
      ⟨3,rfl,rfl⟩).mp FirstMark.made.2,?_,?_⟩
  · rw [←senderRay .one]
    exact (clock .one).contrast (j:=3) (w:=[]) rfl rfl
  exact ((top [true]).run 196 0).trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven
