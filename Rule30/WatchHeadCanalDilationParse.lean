import Rule30.WatchHeadCanalDilationRhythm

/-! The whole raw parse test at the genuine contact is a dyadic
restriction of the common orbit's parse test. High negative contacts
still fail all nonempty raw parses. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits) (p : domain n w)
include p

theorem scaled :
    let q := clock n xs w
    let c := Bars.clock n (base xs.length) w
    c.E+Bars.epoch n (base xs.length)=factor xs*(q.E+epoch n xs) := by
  dsimp only
  rw [Bars.initialRank n _ w p,←transfer,←Nat.add_assoc,balance n xs w p,initialRank,Nat.mul_add]

theorem parsedAt (j : Nat) (v : Bits) :
    let q := clock n xs w
    let c := Bars.clock n (base xs.length) w
    q.parse (q.row (epoch n xs)) j v=true ↔
      c.parse (c.row (Bars.epoch n (base xs.length))) (order xs+j) v=true := by
  dsimp only
  rw [Clock.parse,Clock.test,Clock.parse,Clock.test,scaled n xs w p,
    show precision (order xs+j) v=order xs+precision j v by unfold precision;omega,
    Nat.pow_add,factor,Nat.mul_mod_mul_left,formula (order xs+j),Nat.pow_add,Nat.mul_assoc,
    Nat.mul_mod_mul_left,←formula]
  exact ⟨fun h => congrArg (2^order xs*·) h,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)⟩

theorem rejected (e : w≠intact n) (j : Nat) (b : Bool) (v : Bits) :
    let q := clock n xs w
    q.parse (q.row (epoch n xs)) j (b::v)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have u := (parsedAt n xs w p j _).mp h
  exact Bool.false_ne_true ((Bars.rejected n _ w p e _ b v).symm.trans u)

end Rule30.SparseTag.Square.Dilation
