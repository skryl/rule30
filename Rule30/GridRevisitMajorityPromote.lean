import Rule30.GridRevisitMajorityScriptPins

/-!
A physical outlet for two live low digits. The first digit is the M marker, the second is the parity of the unsampled pulse count.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Promote
open Ripple (history)
variable {q : Bool} {z : Nat}

def wire := parse "1101100101"
def neck (b : Bool) := digits (if b then "200212200020201222120021222021212"
    else "20021220122020020200121202001212")
def burst (q b : Bool) := (stack q.toNat).reverse++neck b
def plate (a : Bool) := if a then 22952 else 13672
def load (a : Bool) (s : Tape) := prefixTape wire (Rec.concat (plate a).testBit 15 s)

structure Arrives (x : Tape) (n z : Nat) (q b a : Bool) : Prop where
  time : Distance x n (2*z)
  future : Future (steps x (24*z)) n (burst q b)
  word : Window x n 15 (plate a).testBit

private theorem t00 : Works (digits "20020201222") (digits "2002020001220") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t01 : Works (digits "2002020001220") (digits "2002020001220122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t02 : Works (digits "2002020001220122") (digits "202121212121212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t03 : Works (digits "202121212121212") (digits "2002122212012202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t04 : Works (digits "2002122212012202") (digits "212012") [true] 2 := by
  apply Field.single;decide +kernel

private theorem t05 : Works (digits "212012") (digits "2002122012212002") [false] 0 := by
  apply Field.single;decide +kernel

private theorem t06 : Works (digits "2002122012212002") (digits "200212200212212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t07 : Works (digits "200212200212212") (digits "200212200122012212") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t08 : Works (digits "200212200122012212") (digits "2002020021220122") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t09 : Works (digits "2002020021220122") (digits "20021220122020020200121202001212") [true] 0 := by
  apply Field.single;decide +kernel

private theorem t10 : Works (digits "200212200020") (digits "20021220002020122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t11 : Works (digits "20021220002020122") (digits "200212200020201222") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t12 : Works (digits "200212200020201222") (digits "2002020122212122") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t13 : Works (digits "2002020122212122") (digits "2002020001220200202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t14 : Works (digits "2002020001220200202") (digits "2002020001220122121220") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t15 : Works (digits "2002020001220122121220") (digits "202121212121212121212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t16 : Works (digits "202121212121212121212") (digits "12202122121212200") [false] 1 := by
  apply Field.single;decide +kernel

private theorem t17 : Works (digits "12202122121212200") (digits "1222121222201212020") [true] 1 := by
  apply Field.single;decide +kernel

private theorem t18 : Works (digits "1222121222201212020") (digits "20021220002020201220000121212") [false] 0 := by
  apply Field.single;decide +kernel

private theorem t19 : Works (digits "20021220002020201220000121212") (digits "200212200020201222120021222021212") [true] 1 := by
  apply Field.single;decide +kernel

theorem link (b : Bool) : Works (Field.register b) (neck b) wire 9 := by
  cases b
  · exact t00.follow (t01.follow (t02.follow (t03.follow (t04.follow (t05.follow (t06.follow (t07.follow (t08.follow (t09)))))))))
  · exact t10.follow (t11.follow (t12.follow (t13.follow (t14.follow (t15.follow (t16.follow (t17.follow (t18.follow (t19)))))))))

theorem bridge (hn : 2≤n) (h : Running x n i b) (d : drop x n=load a s)
    (v : i+9=2*z+q.toNat) :
    Arrives x (n+176) z q b a := by
  rw [load] at d
  have t : drop (steps x (12*i)) n=prefixTape wire
      (fillTrace (stack i) (Rec.concat (plate a).testBit 15 s)) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (link b) hn h.mark t
  have w : Distance x (n+Field.width wire) (i+9) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,Field.across h.pulses t,Nat.add_comm i,append_train]
  have f : Future x (n+Field.width wire) ((stack (i+9)).reverse++neck b) := w.future.join (by
    rw [List.length_reverse,stack,train_size,Nat.mul_add,steps_add];exact y.future)
  rw [v,Nat.add_comm (2*z),stack,append_train,List.reverse_append,List.append_assoc] at f
  obtain ⟨u,r⟩ := Live.split f
  rw [Fifteen.At,train_size] at u
  rw [train_size,show 12*(2*z)=24*z by omega] at r
  rw [show 176=Field.width wire by rfl]
  have e := Field.endStock (w:=wire) d
  exact ⟨u,r,(Stage.unpack e).1⟩

end Promote
end Signed

end Rule30.Grid.Revisit.Majority
