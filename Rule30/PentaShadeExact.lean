import Rule30.PentaShadeShape

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

/-- A fixed prefix of the pad may have already been spent. -/
theorem remaining (q : Panel) (u : Word) (d : w.length+u.length=k) (v : Word)
    (i : Nat) :
    v[i]?=some (Veil.drop (Veil.mask q w.length (start q w (u++v))) k i) ∨ v.length≤i := by
  by_cases h : i<v.length
  · left
    have l : u.length+i<(u++v).length := by simp [h]
    have e := extra q w (u++v) l
    rw [List.getElem_append_right (by omega)] at e
    simp only [Nat.add_sub_cancel_left] at e
    rw [List.getElem?_eq_getElem h,Veil.drop,←d,Nat.add_assoc,e]
  exact Or.inr (by omega)

/-- Once there is no original data left, even the absolute time of the
actual read has this simple expression, before any calendar repeats. -/
theorem exactTime (q : Panel) (u : Word) (d : w.length+u.length=k)
    (h : line p w k≠[]) (l : (line p w k).length=v.length) :
    instant p q w (u++v) k=exposed k (xor (line p w k) v) := by
  have g := loaded q w (u++v)
  have a := Veil.earlier_live p w k h
  have f := (Veil.layout p q w g k a).1
  have c := (Veil.certified p q w g k a).2
  rw [instant,alignment,Veil.readAt,f,c,←Nat.add_assoc,Nat.add_comm (base _),
    Veil.phase,Nat.sub_eq_zero_of_le (by omega),encrypted l (remaining q u d v),
    ←Nat.mul_succ,exposed]
  rfl

/-- The possible first dates for fixed k and fixed queue length
do not depend on the contents. There is exactly one active pad
per date, for any values at the retired positions. -/
theorem permutation (q : Panel) (u : Word) (d : w.length+u.length=k)
    (h : line p w k≠[]) (l : (line p w k).length=v.length)
    (y : Word) (a : (line p w k).length=y.length) :
    instant p q w (u++v) k=exposed k y ↔ v=xor (line p w k) y := by
  rw [exactTime q u d h l]
  constructor
  · intro e
    rw [←exposedUnique e,xorUndo l]
  intro e
  rw [e,xorUndo a]

end Rule30.Penta.Shade
