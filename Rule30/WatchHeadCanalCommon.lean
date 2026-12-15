import Rule30.WatchHeadCanalProbeRun
import Rule30.CompassQueueFastRaw

/-! The same western strip for both physical input bits.
Only site b+38 differs, and every other input cell is identical.
The loaded tap for address seven is that very ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
open Watched.Control.Motion.Vault (Ray.walk)
open Compass.Pulse (Word)

def tape (a : Bool) := [false,false,a]
def roof (w : Word) := Ray.walk (3<<<24) (2*launch 0 w)
def fuel (w : Word) := 0x7e498f29c+2^37*roof w
def board (n : Nat) (a : Bool) := lay (site n) 0 (fuel (tape a))
def code (n : Nat) := encode (fun _ => site n) fuel

theorem placed (n : Nat) (a : Bool) : (code n).row (tape a)=board n a :=
  encoded _ _ _

theorem physical (a : Bool) : fuel (tape a)=0x66f47f07e498f29c+2^37*a.toNat := by
  cases a <;> decide +kernel

theorem common (n : Nat) : board n true=flip (board n false) (site n+38) := by
  rw [board,board,show site n+38=site n+1+↑(37:Nat) by omega,complement,
    physical,physical]
  rfl

theorem installed (n : Nat) (a : Bool) : Fast.Top (board n a) (site n+38) (roof (tape a)) := by
  intro i
  rw [board,show site n+38+↑i=site n+1+↑(37+i:Nat) by omega,upper,fuel,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x7e498f29c<2^37),if_neg (by omega),
    Nat.add_sub_cancel_left]

def sender (n : Nat) (a : Bool) : Fast.Clock where
  x := board n a
  d := site n+62
  P := 2
  E := launch 0 (tape a)
  B := fun j => witness (site n) (site n+62) (2^(j+1))
  H := Fast.Top.returns (k:=24) (installed n a) (by cases a <;> decide +kernel)
  L := by
    intro j
    rw [←Nat.pow_succ']
    exact (lower (site n) 0 (fuel (tape a))).changed (site n+62) _

theorem focus (n : Nat) (a : Bool) : (sender n a).tap 7=site n+38 := by
  apply (sender n a).locate (installed n a) 7
  rw [show (sender n a).P=2 by rfl]
  cases a <;> decide +kernel

theorem pin (n : Nat) (a : Bool) : run (board n a) 54 (site n+92)=(!a) := by
  have e := (installed n a).run 54 0
  rw [show site n+92=site n+38+↑(54:Nat)+↑(0:Nat) by omega]
  exact e.trans (by cases a <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
