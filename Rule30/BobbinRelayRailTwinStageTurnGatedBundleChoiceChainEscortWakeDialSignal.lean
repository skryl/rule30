import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialPair

/-!
Use two slots per original label. Branches target an odd slot exactly when they enter a halting instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

namespace Signal
open Two.Ray (Table Label)

variable {m : Nat}

def pad (m : Nat) := 2*m+1

def lift (u : Table m) (q : Label m) : Label (pad m) :=
  ⟨2*q.val + (if u q=.halt then 1 else 0), by
    have := q.isLt
    unfold pad
    split <;> omega⟩

def lower (q : Label (pad m)) : Label m :=
  ⟨q.val/2,by have h := q.isLt;unfold pad at h;omega⟩

theorem recover (u : Table m) (q : Label m) : lower (lift u q)=q := by
  apply Fin.ext
  dsimp only [lower,lift]
  split <;> omega

def mapped (u : Table m) : Two.Instr (Label m) → Two.Instr (Label (pad m))
  | .incX q => .incX (lift u q)
  | .incY q => .incY (lift u q)
  | .decX n z => .decX (lift u n) (lift u z)
  | .decY n z => .decY (lift u n) (lift u z)
  | .halt => .halt

def table (u : Table m) : Table (pad m) := fun q => mapped u (u (lower q))

def pairedState (u : Table m) (c : Two.Ray.State m) : Two.Ray.State (pad m) :=
  ⟨lift u c.pc,c.x,c.y⟩

theorem commutes (u : Table m) (c : Two.Ray.State m) :
    Two.step (table u) (pairedState u c)=pairedState u (Two.step u c) := by
  simp only [Two.step,table,pairedState,recover]
  cases h : u c.pc <;> simp only [mapped] <;> split <;> rfl

theorem same (u : Table m) (c : Two.Ray.State m) :
    Two.stopped (table u) (pairedState u c) ↔ Two.stopped u c := by
  simp only [Two.stopped,table,pairedState,recover]
  cases u c.pc <;> simp [mapped]

theorem simulates (u : Table m) (c : Two.Ray.State m) :
    Halts (Two.step (table u)) (Two.stopped (table u)) (pairedState u c) ↔
    Halts (Two.step u) (Two.stopped u) c := by
  apply exists_congr
  intro n
  induction n generalizing c with
  | zero => exact same u c
  | succ n ih => rw [iterateSource,iterateSource,commutes,ih]

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
