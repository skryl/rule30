import Rule30.QueueDialBatonTail

/-! On the unshifted clock, the data input now lies three sites inside the shifted packet. It supplies both physical uses in the first Drum data gate. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word

def pinBit (x : Row) (k : Nat) := run x (39*k) (-1-18*↑k)
def socket (x : Row) (k : Nat) := (pinBit x (k+65),pinBit x (k+67))

theorem literal (x : Row) (k : Nat) : pinBit x k=stepBy x k (-1) := by
  unfold pinBit stepBy Recurrent.frame
  congr 1 <;> omega

theorem previous (x : Row) (u k : Nat) : pinBit x (u+k)=pinBit (stepBy x u) k := by
  rw [literal,Print.split,literal]

theorem aligned (h : Held x entrance s) (n : Nat) :
    pinBit x (6+n)=(Five.packet (phase (carry s) n)).testBit 3 := by
  have g := rotate (receivedAt h) n
  have z := g.data 3 (by decide)
  rw [literal,Print.split]
  rw [commute,west4,show (0:Int)+↑(3:Nat)-4= -1 by decide] at z
  exact z.symm

def state (b : Bool) : Digit := if b then 0 else 4

theorem two (b : Bool) (h : Held x entrance (state b)) (t : Nat) (l : t%5=0) :
    socket x t=dual b := by
  rw [socket,show t+65=6+(t+59) by omega,show t+67=6+(t+61) by omega,aligned h,aligned h]
  have e : turn (t+59)=4 := by apply Fin.ext;simp only [turn];omega
  have f : turn (t+61)=1 := by apply Fin.ext;simp only [turn];omega
  rw [phase,phase,e,f]
  cases b <;> decide +kernel

theorem repeated (b : Bool) (h : Held x entrance (state b)) (n : Nat) :
    socket x (5*n)=dual b :=
  two b h _ (by omega)

end Rule30.Penta.Dial.Baton
