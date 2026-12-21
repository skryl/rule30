import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayMark
import Rule30.ComplexityShieldFrame

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The 120-tick adder can be followed by a pulse barrier. At time zero
every resulting block depends only on its own two operands. Shielding
has a large cost because the barrier counts every earlier pulse.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.BoundaryPulse Pair.Trio.Logic Store Flow Shield

theorem chars (s : Tape) (l : Nat) : Prefix (Rec.concat s l) l := by
  exact ⟨fun _ => Rec.tail _ _ _, fun _ _ _ h=>(if_pos h).trans (if_pos h).symm⟩

theorem rawShape : Frame Raw.load 138 85 := by
  exact Frame.staged (chars Raw.word.testBit 8) ((Frame.wait [cold]).thenDo
    ((Frame.plain (prefixLength Raw.bridge)).delay 7))

theorem shape (a b : Bool) : Frame (plate a b) 189 120 := by
  exact Frame.staged (chars (bits a b).testBit 51)
    ((Frame.wait before).thenDo ((Frame.wait after).thenDo rawShape))

def next (j : Nat) := 10*(10+j)
def span (j : Nat) := 189+168*(10+j)
def duration (j : Nat) := 120+108*(10+j)
def full (j : Nat) (a b : Bool) (s : Tape) := plate a b (barrier (10+j) s)

theorem advance (j : Nat) : 12*j+duration j=12*next j := by
  unfold duration next;omega

theorem separate (j : Nat) (a b : Bool) :
    ∃p : Tape → Tape,Prefix p (span j) ∧
      ∀s, reserve j (full j a b s)=p (reserve (next j) s) :=
  Frame.install (d:=10) (shape a b) j

variable {a₁ b₁ c₁ : Bool}

theorem stage (h : Mark x n (register c₁)) (d : drop x n=full j a₁ b₁ s) :
    steps x 10 (n+6)=sum a₁ b₁ c₁ ∧
    steps x 10 (n+8)=carryBit a₁ b₁ c₁ ∧
    Mark (steps x (duration j)) (n+span j) (register (carryBit a₁ b₁ c₁)) ∧
    drop (steps x (duration j)) (n+span j)=s := by
  obtain ⟨g,q,m,v⟩ := run h d
  have c : Running (steps x 120) (n+189) 0 (carryBit a₁ b₁ c₁) := ⟨rfl,m⟩
  obtain ⟨r,t⟩ := repair (10+j) (by omega) c v
  rw [←steps_add,Nat.add_assoc] at r t
  exact ⟨g,q,r.mark,t⟩

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
