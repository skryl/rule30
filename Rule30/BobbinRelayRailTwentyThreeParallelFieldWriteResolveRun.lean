import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteResolvePin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The receiver uses the generated operand, without needing
the old value, a delay bound, or another copy of the input.
A fixed 86 ticks later the resulting marker can itself drive
another command.
-/

namespace Field.Write.Resolve
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}


private theorem r0 : Works (digits "20200212200122") (digits "2012200001") [false] 1 := by
  apply single
  decide +kernel

private theorem r1 : Works (digits "2012200001") (digits "2012200") [false] 1 := by
  apply single
  decide +kernel

private theorem r2 : Works (digits "2012200") (digits "2012") [false] 1 := by
  apply single
  decide +kernel

private theorem r3 : Works (digits "2012") (digits "20020200") [true] 1 := by
  apply single
  decide +kernel

private theorem r4 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem r5 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem r6 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem r7 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

private theorem r8 : Works (digits "2020021220021") (digits "201220002122") [false] 1 := by
  apply single
  decide +kernel

private theorem r9 : Works (digits "201220002122") (digits "2012202021") [false] 1 := by
  apply single
  decide +kernel

private theorem r10 : Works (digits "2012202021") (digits "20212122") [false] 1 := by
  apply single
  decide +kernel

private theorem r11 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply single
  decide +kernel

private theorem r12 : Works (digits "2002122121") (digits "20020200") [false] 1 := by
  apply single
  decide +kernel

theorem follow (b : Bool) : Works (marker b) (register b) finish 7 := by
  cases b
  · exact r0.follow (r1.follow (r2.follow (r3.follow (r4.follow (r5.follow (r6.follow (r7)))))))
  · exact r8.follow (r9.follow (r10.follow (r11.follow (r12.follow (r4.follow (r5.follow (r6)))))))

theorem receive (hn : 2≤n) (h : Future x (n+2) (rest c z))
    (w : Window x (n+2) 17 (present b).testBit) (p : drop x (n+19)=receiver s) :
    Running (steps x 86) (n+137) 0 b ∧ drop (steps x 86) (n+137)=s := by
  have l : 4≤(rest c z).length := by cases c <;> cases z <;> decide
  have q := emitted c z b
  rw [past_irrelevant l _ _ _ (trace x (n+2) 4)] at q
  have g := examine_ok (l:=15) (by omega) w rfl h q
  rw [Nat.add_assoc] at g
  obtain ⟨a,t⟩ := Live.split g
  have v : trace (steps x 2) (n+19) 2=next := a
  have y : drop (steps x 2) (n+19)=prefixTape finish (reserve 7 s) := by
    rw [Repeat.before,v,p,receiver,Repeat.packed]
  obtain ⟨u,r⟩ := packet (follow b) (by omega) ⟨t⟩ y
  have e : drop (steps x 2) (n+137)=reserve 7 s := Field.endStock y
  have j : trace (steps (steps x 2) 84) (n+137) 84=stack 7 := u
  rw [show 86=2+84 by decide,steps_add]
  exact ⟨⟨rfl,r⟩,by rw [Repeat.before,j,e,reserve,Repeat.packed]⟩

theorem branch (hn : 2≤n) (h : Running x n i c) (p : drop x n=load pol s) :
    Running (steps x 92) (n+137) 0 (bit pol i c) ∧ drop (steps x 92) (n+137)=s := by
  rw [show 92=6+86 by decide,steps_add]
  exact receive hn (inlet hn (headTrace h) p) (window (headTrace h) p) (after hn p)

end Field.Write.Resolve

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
