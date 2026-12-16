import Rule30.DoubleRelayBobbinTrackThree
import Rule30.ForwardLoomSpurWalker

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- No input, tape, scale, phase or head bits are supplied to this
test. A date marks a single read on the external command clock. -/
def accepts (d : Nat) := d%7=0 ∨ d%7=1 ∨ d%7=2 ∨ d%7=4
def gap (f : Nat → Nat) (j : Nat) := f (j+1)-f j
def hit (f : Nat → Nat) (j : Nat) :=
  accepts (gap f j) ∧ accepts (gap f (j+10)) ∧ accepts (gap f (j+20))
def reports (f : Nat → Nat) := ∃j,hit f j


theorem translated (f : Nat → Nat) (a : Nat) :
    reports (fun k => a+f k) ↔ reports f := by
  simp only [reports,hit,gap,Nat.add_sub_add_left]

theorem eight (k : Nat) : 2^(3*k)%7=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem scaled (d n : Nat) : accepts (2^n*d) ↔ accepts d := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,←ih]
    unfold accepts
    omega

theorem panelScale (p : CTS.Program) (d : Nat) :
    accepts ((panel p).P*d) ↔ accepts d := by
  change accepts (2*2^((data p).length+2-3)*2^4*d) ↔ _
  rw [←Nat.pow_succ',←Nat.pow_add,scaled]

theorem headSkip (k : Nat) : skip (3*k) false=3*2^(3*k) := by
  rw [skip,if_neg (by decide),Nat.pow_succ]
  omega

theorem margin (k : Nat) :
    skip (3*(k+1)) false=skip (3*k) false+21*2^(3*k) := by
  rw [headSkip,headSkip,Nat.mul_succ,Nat.pow_add]
  change 3*(2^(3*k)*8)=_
  omega


end Rule30.TrackClock
