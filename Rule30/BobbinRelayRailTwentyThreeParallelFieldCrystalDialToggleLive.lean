import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialToggleMark

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Apply the single-position toggle directly to the generated two-bit
arithmetic output. The live carry is the gate's negative control. The
next digit is prewound through one fixed history.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Toggle
open Pair Adder
variable {a₁ b₁ c₁ e₁ : Bool}

def following (a b e : Bool) (s : Tape) := Dual.load a b (load e s)
def result (a b c e : Bool) :=
  let h := carryBit a b c
  (h,(!(sum a b c)) ^^ h ^^ ((!h) && e))

theorem live (hn : 2≤n) (h : Mark x n (register c₁))
    (d : drop x n=following a₁ b₁ e₁ s) :
    steps x 41 (n+55)=sum a₁ b₁ c₁ ∧ steps x 98 (n+145)=carryBit a₁ b₁ c₁ ∧
    Mark (steps x 180) (n+278) (label (result a₁ b₁ c₁ e₁)) ∧
    drop (steps x 180) (n+278)=s := by
  obtain ⟨l,r⟩ := Dual.observe hn h d
  obtain ⟨m,f⟩ := Dual.step hn h d
  have u := step (by omega) m f
  rw [←steps_add,Nat.add_assoc] at u
  exact ⟨l,r,u⟩

theorem installed (a b e : Bool) (s : Tape) (j : Nat) :
    following a b e s j=if j=4 then a else if j=5 then b else following false false e s j :=
  Dual.pins _ _ _ _

end Toggle

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
