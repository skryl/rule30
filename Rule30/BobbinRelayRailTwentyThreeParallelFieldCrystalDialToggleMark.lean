import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialToggle

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Re-entry after the controlled toggle, with one literal control and an
arbitrary preserved continuation.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Toggle
open Pair
variable {a₁ : Bool} {p : Pair.Bits}

def load (a : Bool) (s : Tape) :=
  Crystal.plate 42 (word a) prior (prefixTape Dual.bridge (reserve 5 s))

private theorem path0 : Works (digits "212212020") (digits "1212") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path1 : Works (digits "1212") (digits "1222") [true] 1 := by
  apply Field.single; decide +kernel

private theorem path2 : Works (digits "212121212") (digits "20212121") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path3 : Works (digits "2121201212") (digits "212221") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path4 : Works (digits "212221") (digits "20012121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem path5 : Works (digits "20012121") (digits "2020202") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path6 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path7 : Works (digits "21200212") (digits "200212201221201") [false] 0 := by
  apply Field.single; decide +kernel

private theorem path8 : Works (digits "200212201221201") (digits "202021") [true] 2 := by
  apply Field.single; decide +kernel

private theorem path9 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single; decide +kernel

theorem restore (p : Pair.Bits) : Works (signal p) (label p) Dual.bridge 5 := by
  intro x s n
  obtain ⟨a,b⟩ := p
  cases a <;> cases b
  · exact path3.follow (path4.follow (path5.follow (path6.follow (Link.e6.follow (Link.e26)))))
  · exact path2.follow (Link.e62.follow (Link.e34.follow (Link.e19.follow (Link.e39.follow (Link.e6)))))
  · exact path7.follow (path8.follow (path9.follow (Link.e2.follow (Link.e26.follow (Link.e17)))))
  · exact path0.follow (path1.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow (Link.e37)))))

theorem step (hn : 2≤n) (h : Mark x n (label p)) (d : drop x n=load a₁ s) :
    Mark (steps x 84) (n+132) (label (command a₁ p)) ∧ drop (steps x 84) (n+132)=s := by
  obtain ⟨f,r⟩ := Piece.clock (emit a₁ p) hn h.future d
  obtain ⟨q,z⟩ := packet (restore (command a₁ p)) (by omega) ⟨f⟩ r
  rw [show 84=prior.length+12*5 by rfl,steps_add]
  have y : drop (steps x prior.length) (n+132)=reserve 5 s := endStock r
  have t : trace (steps (steps x prior.length) (12*5)) (n+132) (12*5)=stack 5 := q
  exact ⟨z,by rw [Repeat.before,t,y,reserve,Repeat.packed]⟩

theorem pin (a : Bool) (s : Tape) (j : Nat) :
    load a s j=if j=1 then a else load false s j := by
  have q : ∀j : Fin 42, (word a).testBit j.val=
      if j.val=1 then a else (word false).testBit j.val := by
    cases a <;> decide +kernel
  rw [load,load,Crystal.plate,Crystal.plate,Rec.concat,Rec.concat]
  by_cases l : j<42
  · rw [if_pos l,if_pos l]
    exact q ⟨j,l⟩
  rw [if_neg l,if_neg l,if_neg (by omega : j≠1)]

end Toggle

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
