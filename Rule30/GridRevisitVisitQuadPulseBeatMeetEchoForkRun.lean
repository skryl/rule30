import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkGate

/-!
A literal two-input implication gate controlling a reusable counter. It preserves the entire count on one branch and clears it on the other. The two markers differ even when the incoming count itself is zero.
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

variable {x y s : Tape} {n i : Nat} {u v a : Bool}

private theorem test (b : Carry) (t : Trace) :
    examine 12 0x3c62 (b::t) touch (digits "201220"++bridge)=true := by
  have e : examine 12 0x3c62 [b] touch (digits "201220"++bridge)=true := by
    cases b <;> decide +kernel
  cases b <;> exact e

namespace Header

theorem issue (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Future (steps y 6) (n+34) bridge ∧
    drop (steps y 6) (n+34)=fillTrace (stack 1) s := by
  let y := RingScan.replace (steps x 6) (n+16) true
  obtain ⟨w,g⟩ := folded hn h d
  have k : examine 12 0x3c62 (trace y (n+20) 4) touch (digits "201220"++bridge)=true := by
    rw [trace]; exact test _ _
  have f := examine_ok (l:=12) (by omega : 2≤n+20) w rfl (leading hn h d) k
  obtain ⟨p,q⟩ := Live.split (u:=(digits "201220").reverse) (a:=bridge) f
  rw [show n+34=n+20+(12+2) by omega]
  refine ⟨q,?_⟩
  have t : trace (steps y 6) (n+20+14) 6=(digits "201220").reverse := p
  change drop (steps y 6) (n+20+14)=_
  change drop y (n+20+14)=_ at g
  rw [Repeat.before,t,g,←fill_append]
  rfl

end Header

theorem issue (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Future (steps y 6) (n+34) bridge ∧
    drop (steps y 6) (n+34)=prefixTape tail (reserve 13 s) := by
  obtain ⟨g,l⟩ := Header.issue (s:=more s) hn h d
  refine ⟨g,l.trans ?_⟩
  rw [more,shiftStock,show 14=13+1 by rfl,Clamp.release]

theorem intervention (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Running (steps y 162) (n+262) 0 false ∧ drop (steps y 162) (n+262)=s := by
  let y := RingScan.replace (steps x 6) (n+16) true
  obtain ⟨g,l⟩ := issue hn (lead h) d
  obtain ⟨q,r⟩ := packet reset (by omega) ⟨g⟩ l
  have z := Field.endStock l
  rw [show Field.width tail=228 by rfl] at q r z
  change Running (steps y 162) (n+262) 0 false ∧ drop (steps y 162) (n+262)=s
  rw [show 162=6+156 by rfl,steps_add,show n+262=n+34+228 by omega]
  refine ⟨⟨rfl,r⟩,?_⟩
  rw [Repeat.before,show trace (steps (steps y 6) 156) (n+34+228) 156=stack 13 from q,z,reserve,Repeat.packed]

theorem keep (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (d : drop x n=load false true s) :
    Running (steps x 168) (n+262) i true ∧ drop (steps x 168) (n+262)=s := by
  change drop x n=prefixTape core (reserve 14 s) at d
  obtain ⟨p,z⟩ := Live.split h
  rw [Fifteen.At,stack,Field.train_size] at p
  rw [stack,Field.train_size] at z
  have t : drop (steps x (12*i)) n=prefixTape core (fillTrace (stack i) (reserve 14 s)) := by
    rw [Repeat.before,p,d];exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet pass hn ⟨z⟩ t
  have f : Running x (n+Field.width core) (14+i) true := by
    rw [Nat.add_comm 14 i]
    constructor
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from g,Field.across p t,Nat.add_comm i 14,append_train]
    rw [Nat.mul_add,steps_add];exact y
  rw [show Field.width core=262 by rfl] at f
  have b : trace (steps x 168) (n+262) 168=stack 14 := f.pulses.split.1
  have e : drop x (n+262)=reserve 14 s := Field.endStock d
  exact ⟨f.delay,by rw [Repeat.before,b,e,reserve,Repeat.packed]⟩

theorem run (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (d : drop x n=load u v s) :
    steps x 6 (n+16)=fire u v ∧
    Running (steps x 168) (n+262) (if fire u v then 0 else i) (!fire u v) ∧
    drop (steps x 168) (n+262)=s := by
  have g := gate hn (lead h) d
  refine ⟨g,?_⟩
  cases a : fire u v with
  | false =>
    cases u <;> cases v <;> first | contradiction | exact keep hn h d
  | true =>
    have e : RingScan.replace (steps x 6) (n+16) true=steps x 6 := by
      funext j
      rw [RingScan.replace]
      split
      · subst j;exact (g.trans a).symm
      rfl
    have r := intervention hn h d
    dsimp only at r
    rw [e,←steps_add] at r
    exact r

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
