import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadFuture

/-!
An operand-independent continuation sends the full Toffoli bit into another arithmetic program. The receiving marker is on the same orbit and leaves its entire unread suffix intact.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Full
open Field.Link

def finish := parse "1010000"
def rest (s : Tape) := Repeat.unscan prior (prefixTape finish (reserve 6 s))
def board (b c : Bool) (s : Tape) := Rec.concat (header b c).testBit 124 (rest s)

variable {x s : Tape} {n : Nat} {b c h : Bool}

private theorem z0 : Works (digits "20202") (digits "2002121") [true] 1 := by
  apply Field.single;decide +kernel

private theorem z1 : Works (digits "2002121") (digits "20020") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z2 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem z3 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z4 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z5 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single;decide +kernel

private theorem z6 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y0 : Works (digits "20201220") (digits "20020201220") [true] 1 := by
  apply Field.single;decide +kernel

private theorem y1 : Works (digits "20020201220") (digits "20212122") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y2 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply Field.single;decide +kernel

private theorem y3 : Works (digits "2002122121") (digits "20020200") [false] 1 := by
  apply Field.single;decide +kernel

theorem follow (v : Bool) : Works (mark v) (Field.register v) finish 6 := by
  intro x s n
  cases v
  · exact z0.follow (z1.follow (z2.follow (z3.follow (z4.follow (z5.follow z6)))))
  · exact y0.follow (y1.follow (y2.follow (y3.follow (z3.follow (z4.follow z5)))))

theorem release (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b c s) :
    Running (steps x 163) (n+234) 0 (value h b c) ∧ drop (steps x 163) (n+234)=s := by
  have q : Window x n 124 (header b c).testBit := by
    intro j l
    exact (congrFun p j).trans (if_pos l)
  obtain ⟨a,t⟩ := Live.split (future hn q f)
  have v : trace (steps x 91) (n+124) 91=prior := a
  have z : drop x (n+124)=rest s := by rw [Rec.split,p,board,Rec.tail]
  have y : drop (steps x 91) (n+124)=prefixTape finish (reserve 6 s) := by
    rw [Repeat.before,v,z,rest,Repeat.packed]
  obtain ⟨u,r⟩ := packet (follow (value h b c)) (by omega) ⟨t⟩ y
  have e : drop (steps x 91) (n+234)=reserve 6 s := Field.endStock y
  have j : trace (steps (steps x 91) 72) (n+234) 72=stack 6 := u
  rw [show 163=91+72 by decide,steps_add]
  exact ⟨⟨rfl,r⟩,by rw [Repeat.before,j,e,reserve,Repeat.packed]⟩

theorem role (b c : Bool) (s : Tape) : Low (board b c s) (repr b c true false) := by
  have q : Window (board b c s) 0 124 (header b c).testBit := by
    intro j l
    rw [Nat.zero_add]
    exact if_pos l
  have e := front q
  rw [Hidden.zero] at e
  exact e

theorem independent (b c : Bool) (s : Tape) (j : Nat) :
    board b c s j=if j=38 then b else if j=39 then c else board false false s j := by
  have m : ∀b c : Bool,∀r : Fin 124,(header b c).testBit r.val=
      if r.val=38 then b else if r.val=39 then c else (header false false).testBit r.val := by
    decide +kernel
  by_cases l : j<124
  · rw [board,board,Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact m b c ⟨j,l⟩
  rw [board,board,Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega),if_neg (by omega)]

end Quad.Pulse.Full

end Rule30.Grid.Revisit.Visit
