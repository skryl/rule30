import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoFork

/-!
The generated bit is at offset 16. Its two raw operands enter separately at offsets 6 and 8. All other cells in the 262-ray header are common.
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

variable {x y s : Tape} {n : Nat} {a u v : Bool}

namespace Header

def load (u v : Bool) (s : Tape) :=
  Rec.concat (word u v).testBit 20 (Rec.concat (0x3e28 : Nat).testBit 14 s)

private theorem lane (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    Future x (n+20) (head true) ∧
    drop x (n+20)=Rec.concat (0x3e28 : Nat).testBit 14 s ∧
    Window (steps x 6) n 20 (Repeat.manyBits (head a).reverse (word u v)).testBit := by
  obtain ⟨r,g⟩ := Stage.unpack (w:=(word u v).testBit) (l:=20)
    (s:=Rec.concat (0x3e28 : Nat).testBit 14 s) d
  have z : examine 18 (word u v) (trace x n 4) (head a) (head true)=true := by
    rw [past_irrelevant (u:=head a) (by cases a <;> decide) _ _ _ []]
    cases a <;> cases u <;> cases v <;> decide +kernel
  refine ⟨examine_ok (l:=18) hn r rfl h z,g,?_⟩
  have l : trace (steps x 6) n 6=(head a).reverse := by cases a <;> exact h
  intro i hi
  change drop (steps x 6) n i=_
  rw [Repeat.before,l,←Repeat.many_ok]
  exact fillLocalMany (x:=drop x n) (y:=(word u v).testBit) r _ _ hi

theorem gate (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    steps x 6 (n+16)=fire u v := by
  rw [(lane hn h d).2.2 16 (by decide)]
  cases a <;> cases u <;> cases v <;> decide +kernel

theorem leading (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Future y (n+20) touch := by
  let y := RingScan.replace (steps x 6) (n+16) true
  have g (j : Nat) (l : 15≤j) (r : j<20) : y (n+j)=true := by
    rw [show y (n+j)=_ from RingScan.replace.eq_1 _ _ _ _]
    split
    · rfl
    rw [(lane hn h d).2.2 j r]
    have b : j=15 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
    rcases b with rfl|rfl|rfl|rfl <;> cases a <;> cases u <;> cases v <;> decide +kernel
  change trace (steps y 3) (n+20) 3=[cold,cold,hot]
  simp only [trace,steps,RingScan.recover]
  rw [show n+20=n+18+2 by omega,Growth.decode,Growth.decode,Growth.decode]
  simp only [push,g 19 (by decide) (by decide),g 18 (by decide) (by decide),
    g 17 (by decide) (by decide),g 16 (by decide) (by decide),g 15 (by decide) (by decide)]
  rfl

theorem folded (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Window y (n+20) 14 (0x3c62 : Nat).testBit ∧
    drop y (n+20+14)=fillTrace (head true).reverse s := by
  obtain ⟨f,b,_⟩ := lane hn h d
  obtain ⟨w,z⟩ := Stage.unpack b
  let y := RingScan.replace (steps x 6) (n+16) true
  have same : drop y (n+20)=drop (steps x 6) (n+20) := by
    funext j;exact if_neg (by omega : n+20+j≠n+16)
  have l : examine 12 0x3e28 (trace x (n+20) 4) (head true) (head true)=true := by
    rw [past_irrelevant (u:=head true) (by decide) _ _ _ []]
    decide +kernel
  have m : Future x (n+20+14) (head true) := examine_ok (l:=12) (by omega) w rfl f l
  refine ⟨?_,?_⟩
  · intro i hi
    change drop y (n+20) i=_
    rw [same,Repeat.before,show trace (steps x 6) (n+20) 6=(head true).reverse from f,
      fillLocalMany (x:=drop x (n+20)) (y:=(0x3e28 : Nat).testBit) w _ _ hi]
    have e : ∀j : Fin 14,fillTrace (head true).reverse (0x3e28 : Nat).testBit j.val=
        (0x3c62 : Nat).testBit j.val := by decide +kernel
    exact e ⟨i,hi⟩
  · change drop y _=_
    rw [Rec.split,same,←Rec.split,Repeat.before,
      show trace (steps x 6) (n+20+14) 6=(head true).reverse from m,z]

end Header

theorem gate (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    steps x 6 (n+16)=fire u v := by
  exact Header.gate (s:=more s) hn h d

theorem leading (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Future y (n+20) touch := by
  exact Header.leading (s:=more s) hn h d

theorem folded (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    let y := RingScan.replace (steps x 6) (n+16) true
    Window y (n+20) 14 (0x3c62 : Nat).testBit ∧
    drop y (n+20+14)=fillTrace (head true).reverse (more s) := by
  exact Header.folded (s:=more s) hn h d

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
