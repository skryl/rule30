import Rule30.GridRevisitVisitQuadPulseFuture

/-!
A common continuation regenerates the standard field marker carrying B AND H. Its time, position and complete remaining suffix are independent of both operands.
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

namespace Quad.Pulse.Route
open Field.Link

def finish := parse "00010000"
def rest (s : Tape) := Repeat.unscan prior (prefixTape finish (reserve 7 s))
def board (b : Bool) (s : Tape) := Rec.concat (header b).testBit 72 (rest s)

variable {x s : Tape} {n : Nat} {b h : Bool}

private theorem z0 : Works (digits "201220021221201") (digits "2012200001") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z1 : Works (digits "2012200001") (digits "2012200") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z2 : Works (digits "2012121221") (digits "201220021") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z3 : Works (digits "201220021") (digits "2012200") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z4 : Works (digits "2012200") (digits "2012") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z5 : Works (digits "2012") (digits "20020200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem z6 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y0 : Works (digits "2012121220001220") (digits "2012200020201") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y1 : Works (digits "2012200020201") (digits "2012202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y2 : Works (digits "2012202121") (digits "20212121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y3 : Works (digits "20212121") (digits "20021222120") [true] 1 := by
  apply Field.single;decide +kernel

theorem follow (h b : Bool) : Works (mark h b) (Field.register (h && b)) finish 7 := by
  have z : Works (digits "2012200") (Field.register false) (parse "010000") 5 :=
    z4.follow (z5.follow (e10.follow (z6.follow (e2.follow e26))))
  intro x s n
  cases b
  · cases h <;> exact z0.follow (z1.follow z)
  cases h
  · exact z2.follow (z3.follow z)
  exact y0.follow (y1.follow (y2.follow (y3.follow
    (e34.follow (e19.follow (e39.follow e6))))))

theorem release (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b s) :
    Running (steps x 142) (n+190) 0 (h && b) ∧ drop (steps x 142) (n+190)=s := by
  have q : Window x n 72 (header b).testBit := by
    intro j l
    exact (congrFun p j).trans (if_pos l)
  obtain ⟨a,t⟩ := Live.split (future hn q f)
  have v : trace (steps x 58) (n+72) 58=prior := a
  have z : drop x (n+72)=rest s := by rw [Rec.split,p,board,Rec.tail]
  have y : drop (steps x 58) (n+72)=prefixTape finish (reserve 7 s) := by
    rw [Repeat.before,v,z,rest,Repeat.packed]
  obtain ⟨u,r⟩ := packet (follow h b) (by omega) ⟨t⟩ y
  have e : drop (steps x 58) (n+190)=reserve 7 s := Field.endStock y
  have j : trace (steps (steps x 58) 84) (n+190) 84=stack 7 := u
  rw [show 142=58+84 by decide,steps_add]
  exact ⟨⟨rfl,r⟩,by rw [Repeat.before,j,e,reserve,Repeat.packed]⟩

theorem independent (b : Bool) (s : Tape) (j : Nat) :
    board b s j=if j=38 then b else board false s j := by
  have m : ∀b : Bool,∀r : Fin 72,(header b).testBit r.val=
      if r.val=38 then b else (header false).testBit r.val := by decide +kernel
  by_cases l : j<72
  · rw [board,board,Rec.concat,Rec.concat,if_pos l,if_pos l]
    exact m b ⟨j,l⟩
  rw [board,board,Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega)]

end Quad.Pulse.Route

end Rule30.Grid.Revisit.Visit
