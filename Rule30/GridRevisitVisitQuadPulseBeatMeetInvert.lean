import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

/-!
One common word inverts the marker without changing the pulse count. Its delay is independent of the marker, the count and the following tape.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Reset
open Twin.Stage

def turn := parse "010000"
def invert (s : Tape) := prefixTape turn (reserve 5 s)

private theorem a0 : Works (Field.register false) (digits "202121212") [false] 1 := by
  apply Field.single;decide +kernel
private theorem a1 : Works (digits "202121212") (digits "20021222120") [true] 1 := by
  apply Field.single;decide +kernel
private theorem a2 : Works (digits "20021222120") (digits "200202020") [false] 1 := by
  apply Field.single;decide +kernel
private theorem a3 : Works (digits "200202020") (digits "2021220") [false] 1 := by
  apply Field.single;decide +kernel
private theorem a4 : Works (digits "2021220") (digits "12222") [false] 1 := by
  apply Field.single;decide +kernel
private theorem a5 : Works (digits "12222") (Field.register true) [false] 0 := by
  apply Field.single;decide +kernel

private theorem b0 : Works (Field.register true) (Field.register false) [false] 1 := by
  apply Field.single;decide +kernel
private theorem b1 : Works (Field.register false) (digits "2002020001220") [true] 1 := by
  apply Field.single;decide +kernel
private theorem b2 : Works (digits "2002020001220") (digits "20212121212") [false] 1 := by
  apply Field.single;decide +kernel
private theorem b3 : Works (digits "20212121212") (digits "1220212212") [false] 1 := by
  apply Field.single;decide +kernel
private theorem b4 : Works (digits "1220212212") (digits "200212200020202021220") [false] 0 := by
  apply Field.single;decide +kernel
private theorem b5 : Works (digits "200212200020202021220") (Field.register false) [false] 1 := by
  apply Field.single;decide +kernel

theorem flip (b : Bool) : Works (Field.register b) (Field.register (!b)) turn 5 := by
  cases b
  · exact a0.follow (a1.follow (a2.follow (a3.follow (a4.follow a5))))
  · exact b0.follow (b1.follow (b2.follow (b3.follow (b4.follow b5))))

variable {x s : Tape} {n i m : Nat} {b : Bool}

theorem invert_ok (hn : 2≤n) (h : Running x n i b) (d : drop x n=invert s) :
    Running (steps x 60) (n+90) i (!b) ∧ drop (steps x 60) (n+90)=s := by
  have a := elapsed (flip b) hn h (s:=reserve 5 s) d
  rw [show Field.width turn=90 by rfl,Nat.add_comm i 5] at a
  have u : trace (steps x 60) (n+90) 60=stack 5 := a.pulses.split.1
  have e : drop x (n+90)=reserve 5 s := Field.endStock (w:=turn) d
  exact ⟨a.delay,by rw [Repeat.before,u,e,reserve,Repeat.packed]⟩

theorem add (hn : 2≤n) (h : Running x n i b) (d : drop x n=Charge.bank m s) :
    Running (steps x (96*m)) (n+152*m) (i+(if b then 0 else m)) b ∧
    drop (steps x (96*m)) (n+152*m)=s := by
  obtain ⟨a,q⟩ := Charge.fuel (j:=m) (s:=reserve (8*m) s) hn h d
  rw [show i+(8+(!b).toNat)*m=8*m+(i+(if b then 0 else m)) by cases b <;> simp <;> omega] at a
  rw [show 96*m=12*(8*m) by omega]
  have f : trace (steps x (12*(8*m))) (n+152*m) (12*(8*m))=stack (8*m) :=
    a.pulses.split.1
  exact ⟨a.delay,by rw [Repeat.before,f,q,reserve,Repeat.packed]⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane.Reset

end Rule30.Grid.Revisit.Visit
