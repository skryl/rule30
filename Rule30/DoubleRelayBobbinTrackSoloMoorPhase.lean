import Rule30.DoubleRelayBobbinTrackSoloDrift

/-! For a common western edge, the displacement has a negative copy of twice the input body. Its unknown part affects neither the extraction of the adjacent timing bit nor the data calibration. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

def delay (u w : Word) := pack u-2*Queue.body w

def Fits (u w : Word) := 2*Queue.body w≤pack u

/-- A nonnegative representative of the displacement, using only
the consumed input prefix and the bits of the address seen so far. -/
def bias (n : Nat) (v : Word) (r : Nat) := r+2^(3*n)*4-2*Queue.body v

variable {w v u : Word} {d e i n a b : Nat}

theorem compare (p : CTS.Program)
    (h : Queue.launch 0 w+d+2^i*a=Queue.launch 0 v+e+2^i*b) :
    (seen p d w (tick p (east p) i) ^^ seen p e v (tick p (east p) i))=
      (decide (a%2=1) ^^ decide (b%2=1)) := by
  have l := Drift.compare (w:=w) (d:=d+2^i*a) (u:=w) (r:=d) (j:=i) (b:=a) p
    (Nat.add_assoc ..).symm
  have r := Drift.compare (w:=w) (d:=d+2^i*a) (u:=v) (r:=e) (j:=i) (b:=b) p
    ((Nat.add_assoc ..).symm.trans h)
  rw [←l,←r]
  simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem split_body (w : Word) (n : Nat) :
    Queue.body w=Queue.body (w.take n)+2^(3*n)*Queue.body (w.drop n) := by
  by_cases l : n≤w.length
  · have u := Queue.append (w.take n) (w.drop n)
    rwa [List.take_append_drop,List.length_take,Nat.min_eq_left l] at u
  rw [List.take_of_length_le (by omega : w.length≤n),
    List.drop_eq_nil_of_le (by omega : w.length≤n),Queue.body,Nat.mul_zero,Nat.add_zero]

theorem restore (w : Word) (n r : Nat) :
    bias n (w.take n) r+2*Queue.body (w.take n)=r+2^(3*n)*4 := by
  have b := Nat.lt_of_lt_of_le (Queue.bounded (w.take n))
    (Nat.pow_le_pow_right (show 0<2 by decide) (show 3*(w.take n).length≤3*n by
      rw [List.length_take];omega))
  unfold bias
  omega

theorem reveal (p : CTS.Program) (h : Fits u w) (n : Nat) :
    (seen p (delay u w) w (sentinel p n) ^^
      seen p (bias n (w.take n) (pack u%2^(3*n))) (w.take n) (sentinel p n))=
      decide (pack u/2^(3*n)%2=1) := by
  have b := restore w n (pack u%2^(3*n))
  have y := split_body w n
  have t := Nat.mod_add_div (pack u) (2^(3*n))
  have r : Queue.launch 0 w+delay u w+2^(3*n)*(4+Queue.body (w.drop n))=
      Queue.launch 0 (w.take n)+bias n (w.take n) (pack u%2^(3*n))+
      2^(3*n)*(pack u/2^(3*n)) := by
    rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,Nat.mul_add]
    unfold delay
    unfold Fits at h
    omega
  have z := Queue.twice (w.drop n)
  rw [sentinel,compare p r,decide_eq_false (show (4+Queue.body (w.drop n))%2≠1 by omega),
    Bool.false_xor]

theorem lower (p : CTS.Program) (h : Fits u w) (n : Nat) :
    seen p (delay u w) w (data p n)=
      seen p (bias n (w.take n) (pack u%2^(3*(n+1)))) w (data p n) := by
  have b := restore w n (pack u%2^(3*(n+1)))
  have y := split_body w n
  have t := Nat.mod_add_div (pack u) (2^(3*(n+1)))
  have k := Nat.mul_left_comm (2^(3*n)) 2 (Queue.body (w.drop n))
  have z := Queue.twice (w.drop n)
  let q := pack u/2^(3*(n+1))
  have r : Queue.launch 0 w+delay u w+2^(3*n+1)*(2+Queue.body (w.drop n))=
      Queue.launch 0 w+bias n (w.take n) (pack u%2^(3*(n+1)))+2^(3*n+1)*(4*q) := by
    have v : 2^(3*(n+1))*q=2^(3*n)*8*q := by
      rw [Nat.mul_succ 3 n,Nat.pow_add]
    have f : 2^(3*n+1)*(4*q)=2^(3*(n+1))*q := by
      rw [v,Nat.pow_succ,←Nat.mul_assoc, Nat.mul_assoc _ 2 4]
    rw [f,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc _ 2 (Queue.body (w.drop n)),
      Nat.mul_assoc _ 2 2,k]
    unfold delay
    unfold Fits at h
    unfold q
    omega
  have g := compare p r
  rw [decide_eq_false (show (2+Queue.body (w.drop n))%2≠1 by omega),
    decide_eq_false (show 4*q%2≠1 by omega)] at g
  have key (x y : Bool) (e : (x ^^ y)=(false ^^ false)) : x=y := by
    cases x <;> cases y <;> first | rfl | contradiction
  exact key _ _ g

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
