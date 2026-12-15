import Rule30.SparseTagOffset
import Rule30.CompassBellReflect

/-!
On an aligned tape, U and D have the same signed update as in the
six-phase comparator. E marks on the low half of the cycle. On the
high half it restores phase zero and is copied after the body.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
abbrev Pass (i : Phase) (u : Line) (j : Phase) (v : Line) (p : Prop) :=
  Sweep i (stream u) j (stream v) p
def gate (z : Int) : Phase := if z%2=0 then 7 else 0
def letters (xs : Bits) : Line := xs.map some
def closed (xs : Bits) : Line := letters xs++[none]

theorem stream_append (xs ys : Line) : stream (xs++ys)=stream xs++stream ys :=
  List.flatMap_append

theorem lineSize (xs : Line) : (stream xs).length=7*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : (token x).length=7 := by cases x with
      | none => rfl
      | some b => cases b <;> rfl
    rw [show stream (x::xs)=token x++stream xs from rfl,List.length_append,e,ih,List.length_cons]
    omega

theorem join {i j k : Phase} {u v x y : Line} {p q : Prop}
    (a : Pass i u j v p) (b : Pass j x k y q) :
    Pass i (u++x) k (v++y) (p ∨ q) := by
  rw [Pass,stream_append,stream_append]
  exact a.join b

theorem app {i j k : Phase} {u v x y : Line}
    (a : Pass i u j v False) (b : Pass j x k y False) :
    Pass i (u++x) k (v++y) False := (join a b).iff (by simp)


theorem unitPass (z : Int) (x : Bool) :
    Pass (gate z) [some x] (gate (put z x)) (letters (emit z x)) False := by
  have e : gate (put z x)=flip (gate z) := by
    cases x <;> by_cases h : z%2=0 <;> unfold gate put <;>
      split <;> split <;> first | rfl | omega
  rw [e]
  have r : (read (gate z) [some x]).queue=letters (emit z x) ∧
      true∉(read (gate z) [some x]).flags := by
    cases x <;> by_cases h : z%2=0 <;> simp only [gate,emit,h,if_true,if_false,
      Bool.false_eq_true] <;> decide +kernel
  have t := check (gate z) [some x]
  rw [r.1] at t
  exact t.iff (iff_of_false r.2 id)

theorem copy : Pass 7 [none] 0 [none] False :=
  (check 7 [none]).iff (by decide +kernel)

theorem alarm : Pass 0 [none] 7 [] True :=
  (check 0 [none]).iff (by decide +kernel)

theorem update (z : Int) (xs : Bits) :
    Pass (gate z) (letters xs) (gate (xs.foldl put z)) (letters (retain z xs)) False := by
  induction xs generalizing z with
  | nil => exact idle _
  | cons x xs ih =>
    simpa only [letters,List.map_cons,List.foldl_cons,retain,List.map_append,List.cons_append,
      List.nil_append] using app (unitPass z x) (ih (put z x))

end Rule30.SparseTag
