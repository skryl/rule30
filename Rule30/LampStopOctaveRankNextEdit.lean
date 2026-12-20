import Rule30.LampStopOctaveRankNext

/-!
The freshly decoded operand and the first unary marker feed the
very next step. Forcing the operand replaces it on every input.
Forcing the marker changes the result when the intervening
cell is clear.
-/
namespace Rule30.LampStop.Octave.Rank.Next
open HiddenTile.Relay (put)
open Ruler (frame)

variable {y : Row} {a b c d : Bool}

theorem choose (h : Lane y a b c d) (v : Bool) :
    frame (put (frame y 19) (-21) v) 1 (-21)=(v ^^ (a || b || c)) := by
  have p : (-21:Int)+1= -20 := by decide
  have q : (-21:Int)+2= -19 := by decide
  rw [show 1=0+1 from rfl,HiddenTile.advance,Ruler.origin,p,q]
  simp only [put,if_true,if_neg (by decide : (-20:Int)≠ -21),if_neg (by decide : (-19:Int)≠ -21),
    h.2.2.1,h.1.1]
  cases a <;> cases b <;> cases c <;> rfl

theorem command (h : Lane y a b c d) (r : Bool) :
    frame (put (frame y 19) (-19) r) 1 (-21)=(d ^^ ((a || (b && c)) || r)) := by
  have p : (-21:Int)+1= -20 := by decide
  have q : (-21:Int)+2= -19 := by decide
  rw [show 1=0+1 from rfl,HiddenTile.advance,Ruler.origin,p,q]
  simp only [put,if_true,if_neg (by decide : (-20:Int)≠ -19),if_neg (by decide : (-21:Int)≠ -19),
    h.2.1,h.2.2.1,localRule]

end Rule30.LampStop.Octave.Rank.Next
