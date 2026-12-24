import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellExample

/-!
Reserve unused residue classes as directional beacons while preserving all instructions and both counters.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table Label State)

variable {m : Nat}

def pad (m : Nat) := 147*m+146

def lift (q : Label m) : Label (pad m) :=
  ⟨147*q.val+21,by have := q.isLt;unfold pad;omega⟩

def lower (q : Label (pad m)) : Label m :=
  ⟨q.val/147,by have h := q.isLt;unfold pad at h;omega⟩

def mapped : Two.Instr (Label m) → Two.Instr (Label (pad m))
  | .incX q => .incX (lift q)
  | .incY q => .incY (lift q)
  | .decX n z => .decX (lift n) (lift z)
  | .decY n z => .decY (lift n) (lift z)
  | .halt => .halt

def table (u : Table m) : Table (pad m) := fun q =>
  if q.val%7=0 then mapped (u (lower q))
  else if q.val%7=1 then .incX q else .halt

def state (c : Two.Ray.State m) : Two.Ray.State (pad m) := ⟨lift c.pc,c.x,c.y⟩

theorem recover (q : Label m) : lower (lift q)=q := by
  apply Fin.ext;dsimp only [lower,lift];omega

theorem line (u : Table m) (q : Label m) : table u (lift q)=mapped (u q) := by
  rw [table,if_pos (by dsimp only [lift];omega),recover]

theorem commutes (u : Table m) (c : Two.Ray.State m) :
    Two.step (table u) (state c)=state (Two.step u c) := by
  simp only [Two.step,state,line]
  cases h : u c.pc <;> simp only [mapped] <;> split <;> rfl

theorem same (u : Table m) (c : Two.Ray.State m) :
    Two.stopped (table u) (state c) ↔ Two.stopped u c := by
  simp only [Two.stopped,state,line]
  cases u c.pc <;> simp [mapped]

theorem simulates (u : Table m) (c : Two.Ray.State m) :
    Halts (Two.step (table u)) (Two.stopped (table u)) (state c) ↔
    Halts (Two.step u) (Two.stopped u) c := by
  have e (n : Nat) (x : Two.Ray.State m) :
      iterateSource (Two.step (table u)) (state x) n=state (iterateSource (Two.step u) x n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [iterateSource,commutes,ih,iterateSource]
  simp only [Halts,e,same]

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
