import Rule30.WatchHeadRearmQueue
import Rule30.WatchHeadRearmFollow
import Rule30.WatchHeadFirstRow

/-! An actual four-tick Queue program on a common six-bit spacer.
The whole upper field, including the generated symbol, is live. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
open FirstMark (Input tape prog goal)

def roof (w : Word) := Ray.walk (55<<<10) (1+4*launch 0 w)
def charge (w : Word) := 43+2^6*roof w
def start (d : Option Nat) (w : Word) := install d (charge w)
def encode (d : Option Nat) := code (fun _ => d) charge

theorem mounted (d : Option Nat) (w : Word) : (encode d).row w=start d w :=
  placed _ _ _

theorem top (d : Option Nat) (w : Word) : Fast.Top (start d w) 16 (roof w) := by
  intro i
  rw [start,show (16:Int)+↑i=10+↑(6+i:Nat) by omega,suffix,charge,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 43<2^6),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem wall (d : Option Nat) (w : Word) : Tail (start d w) (-↑(width d)) := by
  intro i
  rw [start,show (-↑(width d):Int)-↑i= -↑(i+width d:Nat) by omega,tail]

def clock (d : Option Nat) (k : Input) : Fast.Clock where
  x := start d (tape k)
  d := 26
  P := 4
  E := launch 0 (tape k)
  B := fun j => witness (-↑(width d)) 26 (2^(j+2))
  H := Fast.Top.returns (k:=10) (top d _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (wall d _).changed 26 _

theorem table (d : Option Nat) (k : Input) : (clock d k).Enabled prog := by
  apply (clock d k).calibration (k:=10) (top d _) rfl
  rw [FirstMark.commands,show (clock d k).P=4 by rfl]
  cases k <;> decide +kernel

theorem reader (d : Option Nat) (k : Input) :
    FirstMark.marked (tape k) ↔ ∃ m, (clock d k).Report 2 (Queue.data prog).length 1 m 0 :=
  (clock d k).observer (p:=goal) (table d k) rfl

theorem generated (d : Option Nat) :
    (clock d .i).Move 2 (Queue.data prog).length ((clock d .i).row 0) 49 ∧
    (clock d .i).Mark 2 1 ((clock d .i).row 49) ∧
    Rightmost ((clock d .i).row 49) ((clock d .i).row 33) 16 ∧
    run (start d [true]) 196 212=false := by
  refine ⟨((clock d .i).move (table d .i) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    ((clock d .i).mark (p:=goal) (s:=FirstMark.source [true] 1) (n:=49)
      ⟨3,rfl,rfl⟩).mp FirstMark.made.2,?_,?_⟩
  · have e : (clock d .i).tap 4=16 := by
      apply (clock d .i).locate (top d _) 4
      rw [show (clock d .i).P=4 by rfl]
      decide +kernel
    rw [←e]
    exact (clock d .i).contrast (j:=3) (w:=[]) rfl rfl
  exact ((top d [true]).run 196 0).trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm.Trial
