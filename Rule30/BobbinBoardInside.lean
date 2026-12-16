import Rule30.BobbinBoardEarly

/-! For a test writing five cells, the fresh word buys a longer
interval for the local response than the single-zero write. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Binary (age body bounds)
set_option Elab.async false

variable {b : Board} {w : Word}

theorem triggerDate (b : Board) :
    b.trigger=b.unit*(9+4*(b.size+b.k))+2 := by
  rw [Board.trigger,Board.land,Board.release,b.duration.2,Nat.mul_comm 4 b.unit,←Nat.mul_add]
  congr 2
  omega

theorem reserve (b : Board) : 74<b.unit := by
  have h : QueueVeto.Bobbin.rate≤b.unit := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [QueueVeto.Bobbin.rateEq] at h
  omega

theorem nextDate (m : b.Matches w) :
    Board.commandAt w (b.index+1)=b.unit*(2*(2*body (line source w (b.index+1))+5)) := by
  rw [date b m.active,Board.unit,Board.scale,QueueVeto.Bobbin.rateEq,age,Nat.pow_succ,
    Nat.mul_assoc (2^b.index),Nat.mul_assoc]

theorem inside (m : b.Matches w) (l : (line source w (b.index+1)).length=b.width+4)
    (s : b.k≤14*b.size) : b.trigger+72<Board.commandAt w (b.index+1) := by
  have g := (bounds (line source w (b.index+1))).1
  rw [l,Nat.pow_add,show (2^4:Nat)=16 from rfl] at g
  have a : 0<b.size := Nat.two_pow_pos _
  have q : 9+4*(b.size+b.k)+1≤2*(2*body (line source w (b.index+1))+5) := by
    unfold Board.size at *
    omega
  have z := Nat.mul_le_mul_left b.unit q
  rw [Nat.mul_add b.unit _ 1,Nat.mul_one] at z
  rw [triggerDate,nextDate m]
  have := reserve b
  omega

end Rule30.ForwardLoom.Bobbin.BoardBound
