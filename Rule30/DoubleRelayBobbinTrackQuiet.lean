import Rule30.TrackBeaconClock
import Rule30.ForwardLoomSpurWalker

/-! A binary Queue with an infinite zero extension. There is no
sentinel in the rank. Empty and a low trailing digit must agree,
including the scheduling of the next sample. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackBeacon (clock pair)
set_option Elab.async false

def number : Word → Nat
  | [] => 0
  | b::w => b.toNat+2*number w

def age (k : Nat) (w : Word) := 2^k*(3+2*number w)
def board (w : Word) := clock.row (age 0 w)
def skip (k : Nat) (b : Bool) := 2^k*(if b then 1 else 3)

theorem append (u v : Word) : number (u++v)=number u+2^u.length*number v := by
  induction u with
  | nil => simp [number]
  | cons b u ih =>
    rw [List.cons_append,number,number,ih,List.length_cons,Nat.pow_succ',
      Nat.mul_assoc 2,Nat.mul_add 2]
    omega

theorem pop (k : Nat) (b : Bool) (u : Word) :
    age k (b::u)+skip k b=age (k+1) u := by
  rw [age,number,skip,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
  congr 1
  cases b <;> simp [Bool.toNat] <;> omega

theorem vacant (k : Nat) : age k []+skip k false=age (k+1) [] := by
  exact pop k false []

theorem write (k : Nat) (u v : Word) :
    age k u + 2^(k+u.length)*(2*number v) = age k (u++v) := by
  rw [age,age,append,Nat.mul_add 2,←Nat.add_assoc 3,Nat.mul_add (2^k) (3+2*number u),
    Nat.pow_add,Nat.mul_assoc (2^k),Nat.mul_left_comm (2^u.length)]

theorem blank (w : Word) (i : Int) (e : i< -1-2*↑(age 0 w) ∨ 0<i) :
    board w i=false := by
  rcases e with e|e
  · rw [board,Clock.row,Ruler.frame,show clock.P=1 by rfl,Nat.one_mul]
    exact (TrackBeacon.edge _).2 _ (by omega)
  rw [board,clock.fixed _ i (show (0:Int)≤i by omega)]
  change pair i=false
  exact decide_eq_false (by omega)

theorem reference (k : Nat) : clock.x (clock.tap (k+1))=false := by
  have d := clock.decreasing (show 0<k+1 by omega)
  have e : clock.tap 0<0 := by decide +kernel
  change pair _=_
  exact decide_eq_false (by omega)

theorem reads (k : Nat) (u : Word) :
    clock.row (age k u+2^k) (clock.tap (k+1))=u.headD false := by
  have f : age k u+2^k=0+2^(k+1)*(2+number u) := by
    rw [age,Nat.zero_add,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1
    omega
  rw [f,clock.stride,clock.zero,reference,Bool.false_xor]
  cases u with
  | nil => rfl
  | cons b u => cases b <;> simp [number,Bool.toNat] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet
