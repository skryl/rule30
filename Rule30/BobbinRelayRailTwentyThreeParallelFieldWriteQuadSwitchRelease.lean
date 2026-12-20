import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchTrace
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchPin

/-!
On the untouched orbit, the three operands determine the next marker through a single Toffoli site. Assigning either bit there in a diagnostic run makes that bit the next marker, with the same full continuation.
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

namespace Quad.Pulse.Switch
open Field.Link

variable {x s : Tape} {n m l w : Nat} {a t : Trace} {b c h z : Bool}

private theorem pass (q : Window x (n+39) 77 (code b c z).testBit)
    (f : Future x (n+39+m) a) (u : examine l w [] a t=true) (e : 4≤a.length)
    (r : m+(l+2)≤77)
    (p : ∀j : Fin (l+2),(code b c z).testBit (m+j.val)=w.testBit j.val) :
    Future x (n+39+m+(l+2)) t := by
  have g : Window x (n+39+m) (l+2) w.testBit := by
    intro j k
    rw [Nat.add_assoc,q _ (by omega)]
    exact p ⟨j,k⟩
  rw [past_irrelevant e _ _ _ (trace x (n+39+m) 4)] at u
  exact examine_ok (by omega) g rfl f u

theorem Ready.result (p : Ready x n h b c z s) :
    Future x (n+116) (prior.reverse ++ mark z) := by
  have a := pass (m:=0) p.2.1 p.1 (check1 h b c z)
    (by cases h <;> cases b <;> decide) (by decide)
    (by intro i; rw [Nat.zero_add])
  have d := pass (m:=14) p.2.1 a (check2 h b c z)
    (by cases h <;> cases b <;> cases c <;> cases z <;> decide) (by decide)
    (by intro i; rw [Nat.testBit_shiftRight])
  have e := pass (m:=28) p.2.1 d (check3 h b c z)
    (by cases h <;> cases b <;> cases c <;> cases z <;> decide) (by decide)
    (by intro i; rw [Nat.testBit_shiftRight])
  have j := pass (m:=42) p.2.1 e (check4 h b c z)
    (by cases h <;> cases b <;> cases c <;> cases z <;> decide) (by decide)
    (by cases b <;> cases c <;> cases z <;> decide +kernel)
  have k := pass (m:=56) p.2.1 j (check5 h b c z)
    (by cases h <;> cases b <;> cases c <;> cases z <;> decide) (by decide)
    (by cases b <;> cases c <;> cases z <;> decide +kernel)
  exact pass (m:=70) p.2.1 k (check6 h b c z)
    (by cases h <;> cases b <;> cases c <;> cases z <;> decide) (by decide)
    (by cases b <;> cases c <;> cases z <;> decide +kernel)

private theorem z0 : Works (digits "22202") (digits "200121202") [true] 1 := by
  apply Field.single;decide +kernel

private theorem z1 : Works (digits "200121202") (digits "2020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z2 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem z3 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply Field.single;decide +kernel

private theorem z4 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem y0 : Works (digits "22201220") (digits "2001220122") [true] 1 := by
  apply Field.single;decide +kernel

private theorem y1 : Works (digits "2001220122") (digits "200121202") [false] 1 := by
  apply Field.single;decide +kernel

theorem follow (v : Bool) : Works (mark v) (Field.register v) finish 4 := by
  intro x s n
  cases v
  · exact z0.follow (z1.follow (z2.follow (z3.follow z4)))
  · exact y0.follow (y1.follow (z1.follow (z2.follow z3)))

theorem Ready.finishRun (p : Ready x n h b c z s) :
    Running (steps x 98) (n+192) 0 z ∧ drop (steps x 98) (n+192)=s := by
  obtain ⟨a,t⟩ := Live.split p.result
  have v : trace (steps x 50) (n+116) 50=prior := a
  have y : drop (steps x 50) (n+116)=prefixTape finish (reserve 4 s) := by
    rw [Repeat.before,v,p.2.2,inlet,Repeat.packed]
  obtain ⟨u,r⟩ := packet (follow z) (by omega) ⟨t⟩ y
  have e : drop (steps x 50) (n+192)=reserve 4 s := Field.endStock y
  have j : trace (steps (steps x 50) 48) (n+192) 48=stack 4 := u
  rw [show 98=50+48 by decide,steps_add]
  exact ⟨⟨rfl,r⟩,by rw [Repeat.before,j,e,reserve,Repeat.packed]⟩

theorem receive (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b c s) (z : Bool) :
    let y := steps (RingScan.replace (steps x 46) (n+39) z) 98
    Running y (n+192) 0 z ∧ drop y (n+192)=s :=
  ((dispatch hn f p).assign z).finishRun

theorem release (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b c s) :
    Running (steps x 144) (n+192) 0 (writeC h b c) ∧ drop (steps x 144) (n+192)=s := by
  rw [show 144=46+98 by decide,steps_add]
  exact (dispatch hn f p).finishRun

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
