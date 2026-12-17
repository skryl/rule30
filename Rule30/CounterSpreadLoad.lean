import Rule30.CounterSpreadDigit

/-!
Load an arbitrary word on the existing finite clock code and add
one common high at its right boundary. Every message of the same
length now has the same two edges. The marker is outside the closed
prefix so it cannot change any stored digit.
-/
namespace Rule30.CounterSpread.Load
open Carrier Clock Counter Fanout

def row (w : List Bool) : Row := fun i =>
  if i=↑(width w.length) then true else seed w i

variable {w v : List Bool} {n p j : Nat}

theorem initial (w : List Bool) : Agree (width w.length-1:Int) (row w) (seed w) := by
  intro i hi
  rw [row,if_neg (by omega)]

theorem input (w : List Bool) (i : Nat) (l : i<w.length) : row w (tap i)=w[i] := by
  have e := tap_lt l
  rw [initial _ _ (by omega),stored _ _ l]

theorem west (w : List Bool) : Root (row w) := by
  have l := room w.length
  have a := root.after (phase w)
  constructor
  · intro i hi
    rw [initial _ _ (by omega),prepared_prefix _ _ (by omega),a.blank _ hi]
  rw [initial _ _ (by omega),prepared_prefix _ _ (by omega),a.high]

theorem east (w : List Bool) (i : Int) (h : width w.length<i) : row w i=false := by
  rw [row,if_neg (by omega),Fanout.blank w _ (by omega)]

theorem returns (w : List Bool) : Returns (row w) (width w.length-1:Int) 0 (2^w.length) :=
  left_cycle w (initial w)

theorem storedWord (h : w.length=v.length) (t : Nat)
    (e : Agree (width w.length-1:Int) (ray (row w) t) (ray (row v) t)) : w=v := by
  have q : t≤2^w.length*t := Nat.le_mul_of_pos_left t (Nat.two_pow_pos _)
  have d := e.after (2^w.length*t-t)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le q] at d
  have a := (returns w).times t
  have b := (returns v).times t
  rw [Returns,Nat.zero_add] at a b
  rw [←h] at b
  apply List.ext_getElem h
  intro i l r
  have x := tap_lt l
  have m : (tap i:Int)≤width w.length-1 := by omega
  have f := (a _ m).symm.trans ((d _ m).trans (b _ m))
  rw [← input w _ l,←input v _ r]
  simpa only [ray,run,Int.natCast_zero,Int.sub_zero] using f

theorem outside (h : Tap (row w) (2^n) j) (l : w.length≤n) :
    width w.length ≤ j := by
  obtain ⟨m,e⟩ := Nat.pow_dvd_pow 2 l
  have r := (returns w).times m
  rw [←e] at r
  have := h.outside r
  omega

end Rule30.CounterSpread.Load
