import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDual

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common six-tile receiver emits both result bits as one physical
Pair label, preserving the entire continuation.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Dual
open Adder Pair
variable {a₁ b₁ c₁ : Bool}

def encode (p : Pair.Bits) : Pair.Bits := (p.1, p.2 ^^ p.1)

def bridge := parse "010000"
def load (a b : Bool) (s : Tape) :=
  Crystal.plate 56 (word a b) prior (prefixTape bridge (reserve 5 s))

private theorem path0 : Works (digits "222121212") (digits "20212121") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path1 : Works (digits "22012212") (digits "2012") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path2 : Works (digits "2012") (digits "20020200") [true] 1 := by
  apply Field.single; decide +kernel

private theorem path3 : Works (digits "22202121212") (digits "20021220122121") [false] 0 := by
  apply Field.single; decide +kernel

private theorem path4 : Works (digits "20021220122121") (digits "202021") [true] 2 := by
  apply Field.single; decide +kernel

private theorem path5 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single; decide +kernel

private theorem path6 : Works (digits "220212012") (digits "1222") [false] 1 := by
  apply Field.single; decide +kernel

theorem restore (p : Pair.Bits) : Works (signal p) (label (encode p)) bridge 5 := by
  intro x s n
  obtain ⟨a,b⟩ := p
  cases a <;> cases b
  · exact path1.follow (path2.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26)))))
  · exact path0.follow (Link.e62.follow (Link.e34.follow (Link.e19.follow (Link.e39.follow (Link.e6)))))
  · exact path6.follow (Link.e44.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow (Link.e37)))))
  · exact path3.follow (path4.follow (path5.follow (Link.e2.follow (Link.e26.follow (Link.e17)))))

theorem step (hn : 2≤n) (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) :
    Mark (steps x 96) (n+146) (label (encode (value a₁ b₁ c₁))) ∧
    drop (steps x 96) (n+146)=s := by
  obtain ⟨f,r⟩ := Piece.clock (emit a₁ b₁ c₁) hn h.future d
  obtain ⟨q,z⟩ := packet (restore (value a₁ b₁ c₁)) (by omega) ⟨f⟩ r
  rw [show 96=prior.length+12*5 by rfl,steps_add]
  have y : drop (steps x prior.length) (n+146)=reserve 5 s := endStock r
  have t : trace (steps (steps x prior.length) (12*5)) (n+146) (12*5)=stack 5 := q
  exact ⟨z,by rw [Repeat.before,t,y,reserve,Repeat.packed]⟩

end Dual

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
