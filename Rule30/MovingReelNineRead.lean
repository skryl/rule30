import Rule30.MovingReelNineLink

/-!
A reader can recover the original timing word on the same pin
without knowing any prefix populations. Each letter tells the
reader whether the next letter is 88 or 176 ticks away.
-/
namespace Rule30.MovingReel.Nine
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Nine (initialIndex index)
open Sieve (field)
open Horn (Live Open)

def cursor (z : Row) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let n := cursor z i
    n+(1+(letters z n).toNat)

def decode (z : Row) (n : Nat) := (List.range n).map (fun i=>letters z (cursor z i))

variable {w e : Word} {b : Bool} {i m n : Nat} {z y : Row}

theorem readAt (f : Live z (field y n (tape e))) (a : Open y) (l : i<e.length) :
    letters z (cost (e.take i))=e[i] := by
  have g : e=e.take i++e[i]::e.drop (i+1) := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  conv at f => rhs;arg 3;arg 1;rw [g]
  exact (record f a).1

theorem position (f : Live z (field y n (tape e))) (a : Open y) (l : i≤e.length) :
    cursor z i=cost (e.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cursor,ih (by omega),readAt f a (by omega),List.take_succ_eq_append_getElem (by omega),
      extend,cons,show cost []=0 from rfl,Nat.add_zero]

theorem recover (b : Bool) (e : Word) (m : Nat) :
    decode (board b e m) e.length=e := by
  have f := prepared b e m
  have a := loaded [!b]
  apply List.ext_getElem
  · simp [decode]
  intro i _ l
  have g : i<(timing e m).length := by simp [timing];omega
  simp only [decode,List.getElem_map,List.getElem_range]
  rw [position f a (Nat.le_of_lt g),readAt f a g]
  exact List.getElem_append_left l

theorem finish (b : Bool) (e : Word) (m : Nat) :
    cursor (board b e m) (initialIndex e m)=index e m := by
  rw [←length e m,position (prepared b e m) (loaded _) (Nat.le_refl _),List.take_length,price]

end Rule30.MovingReel.Nine
