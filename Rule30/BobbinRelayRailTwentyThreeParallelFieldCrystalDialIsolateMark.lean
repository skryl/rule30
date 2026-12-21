import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialIsolateFlow
import Rule30.BobbinLogicTailBoundaryPulseRaw

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The actual generated carry becomes an ordinary M-register with arbitrary
material following it. The intervention theorem also covers the whole
handoff. The suffix and gate date never depend on the carry.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Isolate
open Adder Pair.BoundaryPulse
variable {a₁ b₁ c₁ : Bool}

def plate (a b c : Bool) (s : Tape) := load a b c (Raw.load s)

theorem position (a b c : Bool) (s : Tape) (j : Nat) :
    plate a b c s j=if j=0 then a else if j=2 then b else if j=5 then c
      else plate false false false s j := by
  rw [plate,plate,load,load,Rec.concat,Rec.concat]
  by_cases h : j<61
  · rw [if_pos h,if_pos h,pins,pins]
    by_cases u : j=0
    · rw [if_pos u,if_pos u]
    by_cases v : j=2
    · simp [u,v]
    by_cases w : j=5
    · simp [u,v,w]
    simp [u,v,w]
  simp [h,show j≠0 by omega,show j≠2 by omega,show j≠5 by omega]

theorem deliver {z : Bool} (g : x (n+60)=(!z)) (d : drop x (n+61)=Raw.load s) :
    Mark (steps x 85) (n+199) (register z) ∧ drop (steps x 85) (n+199)=s := by
  have m := Raw.run (by omega : 2≤n+61) d
  rwa [show n+61-1=n+60 by omega,g,Bool.not_not,Nat.add_assoc] at m

theorem intervention (hn : 2≤n) (h : Distance x n 6) (d : drop x n=plate a₁ b₁ c₁ s) (z : Bool) :
    let y := steps (change (steps x 24) n z) 125
    Mark y (n+199) (register z) ∧ drop y (n+199)=s := by
  obtain ⟨g,c⟩ := selected hn h d z
  have m := deliver g c
  rw [←steps_add] at m
  exact m

theorem run (hn : 2≤n) (h : Distance x n 6) (d : drop x n=plate a₁ b₁ c₁ s) :
    steps x 24 (n+8)=carryBit a₁ b₁ c₁ ∧
    Mark (steps x 149) (n+199) (register (carryBit a₁ b₁ c₁)) ∧
    drop (steps x 149) (n+199)=s := by
  obtain ⟨a,g,c⟩ := natural hn h d
  have m := deliver g c
  rw [←steps_add] at m
  exact ⟨a,m⟩

end Isolate

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
