import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayFlow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Closed carry handoff in 120 ticks. The next M-register has the same
interface as the input and the requested continuation is exact. The
low sum remains an ordinary raw bit on the way.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.BoundaryPulse
variable {a₁ b₁ c₁ : Bool}

theorem position (a b : Bool) (s : Tape) (j : Nat) :
    plate a b s j=if j=1 then a else if j=6 then b else plate false false s j := by
  rw [plate,plate,load,load,Rec.concat,Rec.concat]
  by_cases h : j<51
  · rw [if_pos h,if_pos h,pins,pins]
    by_cases v : j=1
    · simp [v]
    by_cases w : j=6
    · simp [v,w]
    simp [v,w]
  simp [h,show j≠1 by omega,show j≠6 by omega]

theorem deliver {z : Bool} (g : x (n+50)=(!z)) (d : drop x (n+51)=Raw.load s) :
    Mark (steps x 85) (n+189) (register z) ∧ drop (steps x 85) (n+189)=s := by
  have m := Raw.run (by omega : 2≤n+51) d
  rwa [show n+51-1=n+50 by omega,g,Bool.not_not,Nat.add_assoc] at m

theorem intervention (h : Mark x n (register c₁)) (d : drop x n=plate a₁ b₁ s) (z : Bool) :
    let y := steps (Isolate.change (steps x 10) n z) 110
    Mark y (n+189) (register z) ∧ drop y (n+189)=s := by
  obtain ⟨g,c⟩ := selected h d z
  have m := deliver g c
  rw [←steps_add] at m
  exact m

theorem run (h : Mark x n (register c₁)) (d : drop x n=plate a₁ b₁ s) :
    steps x 10 (n+6)=sum a₁ b₁ c₁ ∧
    steps x 10 (n+8)=carryBit a₁ b₁ c₁ ∧
    Mark (steps x 120) (n+189) (register (carryBit a₁ b₁ c₁)) ∧
    drop (steps x 120) (n+189)=s := by
  obtain ⟨a,b,g,c⟩ := natural h d
  have m := deliver g c
  rw [←steps_add] at m
  exact ⟨a,b,m⟩

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
