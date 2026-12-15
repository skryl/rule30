import Rule30.WatchHeadCanalCode
import Rule30.WatchHeadFirstRow

/-! A four-tick Queue on the 533-site medium. The same spacer is
used for every input and every separation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control.Motion.Vault (Ray.walk)
open FirstMark (Input tape prog goal)

def roof (w : List Bool) := Ray.walk (55<<<10) (1+4*launch 0 w)
def fuel (w : List Bool) := 0x2f7200151329c+2^51*roof w
def board (n : Nat) (w : List Bool) := lay (site n) 0 (fuel w)
def code (n : Nat) := encode (fun _ => site n) fuel

theorem placed (n : Nat) (w : List Bool) : (code n).row w=board n w :=
  encoded _ _ _

theorem installed (n : Nat) (w : List Bool) : Fast.Top (board n w) (site n+52) (roof w) := by
  intro i
  rw [board,show site n+52+↑i=site n+1+↑(51+i:Nat) by omega,upper,fuel,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x2f7200151329c<2^51),if_neg (by omega),
    Nat.add_sub_cancel_left]

def sender (n : Nat) (k : Input) : Fast.Clock where
  x := board n (tape k)
  d := site n+62
  P := 4
  E := launch 0 (tape k)
  B := fun j => witness (site n) (site n+62) (2^(j+2))
  H := Fast.Top.returns (k:=10) (installed n _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (lower (site n) 0 (fuel (tape k))).changed (site n+62) _

theorem table (n : Nat) (k : Input) : (sender n k).Enabled prog := by
  apply (sender n k).calibration (k:=10) (installed n _) rfl
  rw [FirstMark.commands,show (sender n k).P=4 by rfl]
  cases k <;> decide +kernel

theorem reader (n : Nat) (k : Input) :
    FirstMark.marked (tape k) ↔ ∃ m, (sender n k).Report 2 (Queue.data prog).length 1 m 0 :=
  (sender n k).observer (p:=goal) (table n k) rfl

theorem generated (n : Nat) :
    (sender n .i).Move 2 (Queue.data prog).length ((sender n .i).row 0) 49 ∧
    (sender n .i).Mark 2 1 ((sender n .i).row 49) ∧
    Rightmost ((sender n .i).row 49) ((sender n .i).row 33) (site n+52) ∧
    run (board n [true]) 196 (site n+248)=false := by
  refine ⟨((sender n .i).move (table n .i) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    ((sender n .i).mark (p:=goal) (s:=FirstMark.source [true] 1) (n:=49)
      ⟨3,rfl,rfl⟩).mp FirstMark.made.2,?_,?_⟩
  · have e : (sender n .i).tap 4=site n+52 := by
      apply (sender n .i).locate (installed n _) 4
      rw [show (sender n .i).P=4 by rfl]
      decide +kernel
    rw [←e]
    exact (sender n .i).contrast (j:=3) (w:=[]) rfl rfl
  have e := (installed n [true]).run 196 0
  rw [show site n+248=site n+52+↑(196:Nat)+↑(0:Nat) by omega]
  exact e.trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
