import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoClamp

/-!
A dropped high gate returns the same 26-trit terminator through the ordinary 354-ray recoder. Here the first field is already four ticks old, so the new input has only five trits guaranteed.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp
open Twin.Stage

def lead := digits "2002"
def stopped := digits "02020"
def left := digits "12201220"
def resume := digits "200202000202"
def front := (0x71f84 : Nat).testBit
def body := Reset.route.drop 1
def load (s : Tape) := prefixTape Reset.route (reserve 16 s)

private theorem u1 : Works resume (digits "2002020001212120") [true] 1 := by
  apply Field.single;decide +kernel

private theorem u2 : Works (digits "2002020001212120") (digits "202121212201212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem u3 : Works (digits "202121212201212") (digits "200212221201220122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem u4 : Works (digits "200212221201220122") (digits "212012") [true] 2 := by
  apply Field.single;decide +kernel

theorem route_ok : Works resume fence body 19 :=
  u1.follow (u2.follow (u3.follow (u4.follow Reset.lateRoute)))

theorem span : Field.width body=334 := rfl

variable {x y s : Tape} {n : Nat}

theorem prepare (hn : 2≤n) (h : Future x n lead) (d : drop x n=load s) :
    Window (steps x 4) n 20 front ∧
    drop (steps x 4) (n+20)=fillTrace lead.reverse (prefixTape body (reserve 16 s)) := by
  have w : Window x n 20 (0xf8ba8 : Nat).testBit :=
    (Stage.unpack (l:=20) (s:=prefixTape body (reserve 16 s)) d).1
  have t : drop x (n+20)=prefixTape body (reserve 16 s) :=
    (Stage.unpack (l:=20) (w:=(0xf8ba8 : Nat).testBit) d).2
  have k : examine 18 0xf8ba8 (trace x n 4) lead lead=true := by
    rw [past_irrelevant (u:=lead) (by decide) _ _ _ []]
    decide +kernel
  have g : Future x (n+20) lead := examine_ok (l:=18) hn w rfl h k
  refine ⟨?_,by rw [Repeat.before,show trace (steps x 4) (n+20) 4=lead.reverse from g,t]⟩
  have e : ∀i : Fin 20,fillTrace lead.reverse (0xf8ba8 : Nat).testBit i.val=front i.val := by
    decide +kernel
  intro i hi
  change drop (steps x 4) n i=_
  rw [Repeat.before,show trace (steps x 4) n 4=lead.reverse from h]
  exact (fillLocalMany (x:=drop x n) (y:=(0xf8ba8 : Nat).testBit) w _ _ hi).trans (e ⟨i,hi⟩)

theorem contact (hn : 2≤n) (w : Window y n 20 front) (h : Future y n stopped) :
    trace (steps y 8) (n+20) 8=left.reverse ∧ Future (steps y 8) (n+20) resume := by
  have k : examine 18 0x71f84 (trace y n 4) stopped (left++resume)=true := by
    rw [past_irrelevant (u:=stopped) (by decide) _ _ _ []]
    decide +kernel
  have f := examine_ok (l:=18) hn w rfl h k
  exact Live.split (u:=left.reverse) (a:=resume) f

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp

end Rule30.Grid.Revisit.Visit
