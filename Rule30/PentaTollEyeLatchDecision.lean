import Rule30.PentaTollEyeLatchRepair

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

open Station (Mode Card)
open Chart (Pair)

/-- The first card tests the recovered control. Every later card
regenerates the answer, with state 2 as the stationary alarm. -/
def choice (g : Pair → Bool) : Card :=
  ⟨.report,fun p => address false (g p),false⟩

def decision : Program
  | 0 => (choice Prod.fst).slot
  | _+1 => (choice Prod.snd).slot

def result (p : Pair) : Nat → Five.State
  | 0 => address p.1 p.2
  | _+1 => address false p.1

theorem move (g : Pair → Bool) (p : Pair) :
    Carries (choice g).slot (address p.1 p.2) (address false (g p)) :=
  (choice g).carries p

theorem steps (p : Pair) : Toll.Runs decision 0 (result p) := by
  intro k
  rw [Nat.zero_add]
  cases k with
  | zero => exact move Prod.fst p
  | succ k => exact move Prod.snd (false,p.1)

theorem recurring : Repeats decision 1 1 := by
  refine ⟨by decide,?_⟩
  intro i l
  cases i
  · omega
  rfl

theorem decisionMade (p : Pair) (k : Nat) : result p (k+1)=2 ↔ p.1=true := by
  rcases p with ⟨_|_,_|_⟩ <;> rw [result] <;> decide +kernel

theorem opens (p : Pair) (h : Ready x decision 0 (address p.1 p.2)) (t : Nat) :
    plate.fires (run x t) ↔ ∃k,t=anchor k ∧ p.1=true := by
  rw [Ready.spatial (s:=result p) h (steps p)]
  simp only [decisionMade]

end Rule30.Penta.Toll.EyeLatch
