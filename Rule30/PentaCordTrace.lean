import Rule30.PentaCordSequence

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

abbrev Film := Nat → Pair
def record (x : Row) (w : Word) : Film := fun j =>
  tap (play x (plain (w.take j))) (w[j]?.getD false)

def skip (f : Film) (n : Nat) : Film := fun i => f (n+i)
def read (f : Film) : Frame := [f 8,f 13,f 18,f 23,f 28]

theorem skip_word (x : Row) (u v : Word) :
    skip (record x (u++v)) u.length=record (play x (plain u)) v := by
  funext i
  unfold skip record
  rw [List.take_append,
      List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left,plain,List.map_append,play_append]

theorem measure (h : Ready x s) (w : Word) (i : Nat) :
    record x w i=Rail.dual (beam (w[i]?.getD false) (Five.eval (w.take i) s)) :=
  level (runPlain h _) _

def symbol (w : Word) (s : Digit) : Film :=
  fun i => Rail.dual (beam (w[i]?.getD false) (Five.eval (w.take i) s))

theorem agree (h : Ready x s) (w : Word) :
    record x w=symbol w s := funext (measure h w)

theorem before {i : Nat} (x : Row) (u v : Word) (l : i<u.length) :
    record x (u++v) i=record x u i := by
  rw [record,record,List.take_append_of_le_length (by omega),List.getElem?_append_left l]


theorem shifted (s : Digit) (u v : Word) :
    skip (symbol (u++v) s) u.length=symbol v (Five.eval u s) := by
  funext j
  unfold skip symbol
  rw [List.take_append,Five.compose,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem within {i : Nat} (s : Digit) (u v : Word) (l : i<u.length) :
    symbol (u++v) s i=symbol u s i := by
  rw [symbol,symbol,List.take_append_of_le_length (by omega),List.getElem?_append_left l]

theorem copied (b : Bool) (s a : Digit) :
    read (symbol (Print.glyph b a) s)=Rail.frame (Rail.child b (s+a)) := by
  decide +revert +kernel

theorem printed (b : Bool) (s a : Digit) (v : Word) :
    read (symbol (Print.glyph b a ++ v) s)=Rail.frame (Rail.child b (s+a)) := by
  have g := Print.glyphLength b a
  rw [←copied,read,read,within s (Print.glyph b a) v (show 8<_ by omega),within s (Print.glyph b a) v (show 13<_ by omega),
    within s (Print.glyph b a) v (show 18<_ by omega),within s (Print.glyph b a) v (show 23<_ by omega),
    within s (Print.glyph b a) v (show 28<_ by omega)]

end Rule30.Penta.Cord
