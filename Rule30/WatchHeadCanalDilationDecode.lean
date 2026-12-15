import Rule30.WatchHeadCanalDilationTwins

/-! The observer needs just the common all-high loss time and
a launch rank. Its arithmetic inverse recovers every mode and
the true command index without enumerating assignments. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass (Gray.index)
open Rotor.Front.Pair.Compass.Queue (launch formula selected)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (breaks)
open Pivot (domain)
set_option maxRecDepth 4500

def unpack : Nat → Nat → Bits
  | 0,_ => []
  | k+1,v => v.testBit 1::unpack k (v/8)
def remove (r : Nat) := r/2^(Rotor.Front.Pair.Compass.Gray.index (r-1))-1
def shiftedRank (n b t : Nat) :=
  launch 0 (Bars.input (base b) (intact n))+(Bars.stamp n (base b)-t)/2^28
def decode (n b t : Nat) := read b (unpack (extent n b) (remove (shiftedRank n b t)))

theorem digits (w : Bits) : unpack w.length (digit w)=w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.length_cons,unpack,digit,Nat.add_mul_div_left _ _ (by decide : 0<8),
      show (4+2*p.toNat)/8=0 by cases p <;> rfl,Nat.zero_add,ih,Nat.testBit]
    cases p <;> simp <;> omega

theorem recovered (w : Bits) (k : Nat) : remove (launch k w)=digit w := by
  have h : Rotor.Front.Pair.Compass.Gray.index (launch k w-1)=k := by
    rw [launch,Nat.add_sub_cancel,←selected]
  rw [remove,h,formula,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.add_sub_cancel]

variable (n : Nat) (xs : Bits)

theorem rank :
    shiftedRank n xs.length (stamp n xs)=launch (order xs) (raw xs (intact n)) := by
  rw [shiftedRank,←lossShift,Nat.add_sub_cancel,offset,Nat.mul_div_cancel_left _ (by decide),
    balance n xs _ (.inl (.inl rfl)),formula,formula,Nat.pow_zero,Nat.one_mul];rfl

theorem inverse : decode n xs.length (stamp n xs)=xs := by
  have d : domain n (intact n) := .inl (.inl rfl)
  rw [decode,rank,recovered,←length n xs _ d,digits]
  exact (recover n xs _ d).1

theorem recoverBreak (w : Bits) (p : domain n w) (t : Nat)
    (h : breaks ((code xs.length).row (raw xs w)) t) : decode n xs.length t=xs := by
  rw [installed n xs w p,exactBreak n xs w p] at h
  rw [h.1,inverse]

theorem distinct (ys : Bits) (e : xs.length=ys.length) (d : xs≠ys) :
    contact n xs≠contact n ys ∧ stamp n xs≠stamp n ys := by
  have a : stamp n xs≠stamp n ys := by
    intro l
    have g := inverse n xs
    rw [e,l,inverse] at g
    exact d g.symm
  refine ⟨?_,a⟩
  have j := headTime n xs
  have k := lossShift n xs
  rw [e,←headTime n ys] at j
  rw [e,←lossShift n ys] at k
  omega

end Rule30.SparseTag.Square.Dilation
