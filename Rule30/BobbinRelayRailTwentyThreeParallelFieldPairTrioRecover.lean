import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBare

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Equalize the two outputs of an Echo clamp. The 426-ray
word adds 26 pulses from the released marker O₃ and 22
from O₂. A common 312-tick interval consumes the difference,
exposing the control as M₀ or M₁ with the same following stock.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Recover
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (gathered)

def route := parse "100100100100100100100100000"
def load (s : Tape) := prefixTape route (reserve 26 s)

private theorem m0 : Works (digits "202121212") (digits "20021222120") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem m1 : Works (digits "20021222120") (digits "20020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m2 : Works (digits "20020202") (digits "2021220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m3 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem m4 : Works (digits "200212121") (digits "20020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m5 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m6 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m7 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem m8 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m9 : Works (digits "20020201222") (digits "20020200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem m10 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m11 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m12 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem m13 : Works (digits "1222") (digits "200212200") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem m14 : Works (digits "200212200") (digits "20020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m15 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem m16 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem m17 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m18 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem m19 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single
  decide +kernel

theorem released : Works (token 2) (Field.register false) route 26 := by
  have head : Works _ _ _ _ := m0.follow (m1.follow (m2))
  have loop : Works _ _ _ _ := m3.follow (m4.follow (m2))
  have tail : Works _ _ _ _ := m3.follow (m4.follow (m5.follow (m6.follow (m7.follow (m8)))))
  have twice : Works _ _ _ _ := loop.follow loop
  intro x s n
  exact head.follow (twice.follow (twice.follow (twice.follow tail)))

theorem waiting : Works (token 0) (Field.register true) route 22 := by
  have head : Works _ _ _ _ := m9.follow (m10.follow (m11))
  have loop : Works _ _ _ _ := m12.follow (m13.follow (m14.follow (m15.follow (m10.follow (m11)))))
  have tail : Works _ _ _ _ := m12.follow (m16.follow (m17.follow (m18.follow (m11.follow (m19)))))
  intro x s n
  exact head.follow (loop.follow (loop.follow (loop.follow tail)))

theorem low (hn : 2≤n) (h : Future x n (digits "202121212")) (d : drop x n=load s) :
    Running (steps x 312) (n+426) 0 false ∧ drop (steps x 312) (n+426)=s := by
  obtain ⟨g,q⟩ := packet released hn ⟨h⟩ d
  have e : drop x (n+426)=reserve 26 s := Field.endStock d
  have l : trace (steps x 312) (n+426) 312=stack 26 := g
  exact ⟨⟨rfl,q⟩,by rw [Repeat.before,l,e,reserve,Repeat.packed]⟩

theorem marked (hn : 2≤n) (h : Running x n (4*(i+1)) false) (d : drop x n=load s) :
    Running (steps x 312) (n+426) (4*i) true ∧ drop (steps x 312) (n+426)=s := by
  have a : Meter.State x n (4*(i+1)) (false,false) := ⟨h.pulses,h.mark⟩
  have q := a.through (q:=(false,true)) waiting hn d
  rw [show Field.width route=426 from rfl,show 4*(i+1)+22=26+4*i by omega] at q
  have e : drop x (n+426)=reserve 26 s := Field.endStock d
  have l : trace (steps x 312) (n+426) 312=stack 26 := q.initial.split.1
  exact ⟨⟨q.delay.initial,q.delay.launch⟩,by rw [Repeat.before,l,e,reserve,Repeat.packed]⟩

theorem high (hn : 2≤n) (h : Future x n ((stack (4*(i+1))).reverse++fence))
    (d : drop x n=load s) :
    Running (steps x 312) (n+426) (4*i) true ∧ drop (steps x 312) (n+426)=s := by
  obtain ⟨p,u⟩ := Live.split h
  rw [At,stack,train_size] at p
  rw [stack,train_size] at u
  apply marked hn _ d
  refine ⟨p,⟨?_⟩⟩
  rw [show fence=Field.register false++fence.drop 11 by rfl] at u
  apply gathered
  intro j l
  have e := Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.sample u (t:=j) (by simp;omega)
  rw [List.getElem_append_left l] at e
  exact e

end Recover

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
