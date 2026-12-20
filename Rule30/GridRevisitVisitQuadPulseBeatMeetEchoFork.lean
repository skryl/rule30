import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchRecover

/-!
Two independent raw inputs meet a pulse train. The six-tick Boolean gate and the counter transfer use the same 262-ray field. The clear branch restores every pulse, and the set branch emits a low marker with zero pulses.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage

def word (u v : Bool) := 0xf8aa8+64*u.toNat+256*v.toNat
def fire (u v : Bool) := u || !v
def tail := parse "10000" ++ Wake.gain
def core := [true,false] ++ tail
def more (s : Tape) := prefixTape tail (reserve 14 s)
def load (u v : Bool) (s : Tape) :=
  Rec.concat (word u v).testBit 20 (Rec.concat (0x3e28 : Nat).testBit 14 (more s))

def head (a : Bool) := if a then digits "200212" else digits "200202"
def touch := digits "200"
def bridge := digits "2002020"

private theorem x0 : Works fence (digits "2002020001220200202020202020202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem x1 : Works (digits "2002020001220200202020202020202") (digits "20212121212020021200212212002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem x2 : Works (digits "20212121212020021200212212002") (digits "20021222120122020212122121221200212") [true] 1 := by
  apply Field.single;decide +kernel

private theorem x3 : Works (digits "20021222120122020212122121221200212") (digits "2002020202122001220122012122120") [false] 1 := by
  apply Field.single;decide +kernel

private theorem x4 : Works (digits "2002020202122001220122012122120") (digits "2021220121212121222121200202020") [false] 1 := by
  apply Field.single;decide +kernel

private theorem x5 : Works (digits "2021220121212121222121200202020") (digits "1222220212012212012121201220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem x6 : Works (digits "1222220212012212012121201220") (Field.register true) [false] 0 := by
  apply Field.single;decide +kernel

theorem pass : Works fence (Field.register true) core 14 :=
  x0.follow (x1.follow (x2.follow (x3.follow (x4.follow (x5.follow (x6.follow (Wake.gainWord true)))))))

private theorem y0 : Works bridge (digits "20020200") [true] 1 := by
  apply Field.single;decide +kernel

private theorem y1 : Works (digits "20020200") (digits "2021212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y2 : Works (digits "2021212") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y3 : Works (digits "1220") (Field.register true) [false] 0 := by
  apply Field.single;decide +kernel

private theorem y4 : Works (Field.register true) (Field.register false) [false] 1 := by
  apply Field.single;decide +kernel

theorem reset : Works bridge (Field.register false) tail 13 :=
  y0.follow (y1.follow (y2.follow (y3.follow (y4.follow (Wake.gainWord false)))))

variable {x s : Tape} {n i : Nat} {u v : Bool}

theorem pins (d : drop x n=load u v s) : x (n+6)=u ∧ x (n+8)=v := by
  have f (u v : Bool) : (word u v).testBit 6=u ∧ (word u v).testBit 8=v := by
    cases u <;> cases v <;> decide
  have q : Window x n 20 (word u v).testBit :=
    (Stage.unpack (w:=(word u v).testBit) (l:=20)
      (s:=Rec.concat (0x3e28 : Nat).testBit 14 (more s)) d).1
  rw [q 6 (by decide),q 8 (by decide)]
  exact f _ _

theorem lead (h : Future x n ((stack i).reverse++fence)) :
    Future x n (head (decide (0<i))) := by
  cases i with
  | zero =>
    rw [show ((stack 0).reverse++fence)=head false++fence.drop 6 by rfl] at h
    apply gathered
    intro t l
    have a := sample h (t:=t) (by change t<6 at l;change t<26;omega)
    rw [List.getElem_append_left (show t<(head false).length from l)] at a
    exact a
  | succ i =>
    rw [stack,append_train,List.reverse_append,List.append_assoc,
      show (Twin.train history [] 1).reverse=head true++digits "201220" by rfl,List.append_assoc] at h
    rw [decide_eq_true (by omega : 0<i+1)]
    apply gathered
    intro t l
    have a := sample h (t:=t) (by simp;omega)
    rw [List.getElem_append_left l] at a
    exact a

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
