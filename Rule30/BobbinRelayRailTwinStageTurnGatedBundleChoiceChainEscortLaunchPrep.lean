import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchAlarm

/-!
The two-instruction prologue consumes a unit from each counter. This fixes the initial low digit across all programs and inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Launch

open Two.Ray (Label Table)
variable {m : Nat}

def lift (q : Label m) : Label (m+2) := ⟨q.val+2,by have := q.isLt;omega⟩

def mapped : Two.Instr (Label m) → Two.Instr (Label (m+2))
  | .incX q => .incX (lift q)
  | .incY q => .incY (lift q)
  | .decX n z => .decX (lift n) (lift z)
  | .decY n z => .decY (lift n) (lift z)
  | .halt => .halt

def prep (u : Table m) (e : Label m) : Table (m+2) := fun q =>
  if q.val=0 then .decX ⟨1,by omega⟩ ⟨1,by omega⟩
  else if q.val=1 then .decY (lift e) (lift e)
  else mapped (u ⟨q.val-2,by have := q.isLt;omega⟩)

def copy (s : Two.Ray.State m) : Two.Ray.State (m+2) := ⟨lift s.pc,s.x,s.y⟩
def boot (m x : Nat) : Two.Ray.State (m+2) := ⟨⟨0,by omega⟩,x+1,1⟩

theorem mappedAt (u : Table m) (e q : Label m) :
    prep u e (lift q)=mapped (u q) := by
  unfold prep lift
  simp

theorem nextAt (u : Table m) (e : Label m) (s : Two.Ray.State m) :
    Two.step (prep u e) (copy s)=copy (Two.step u s) := by
  simp only [Two.step,copy,mappedAt]
  cases h : u s.pc <;> simp only [mapped] <;> split <;> rfl

theorem stopAt (u : Table m) (e : Label m) (s : Two.Ray.State m) :
    Two.stopped (prep u e) (copy s) ↔ Two.stopped u s := by
  simp only [Two.stopped,copy,mappedAt]
  cases u s.pc <;> simp [mapped]

theorem copied (u : Table m) (e : Label m) (s : Two.Ray.State m) :
    Halts (Two.step (prep u e)) (Two.stopped (prep u e)) (copy s) ↔
    Halts (Two.step u) (Two.stopped u) s := by
  apply exists_congr
  intro n
  induction n generalizing s with
  | zero => exact stopAt u e s
  | succ n ih => rw [iterateSource,iterateSource,nextAt,ih]

theorem startup (u : Table m) (e : Label m) (x : Nat) :
    Halts (Two.step (prep u e)) (Two.stopped (prep u e)) (boot m x) ↔
    Halts (Two.step u) (Two.stopped u) ⟨e,x,0⟩ := by
  have y : Two.step (prep u e) (Two.step (prep u e) (boot m x))=copy (m:=m) ⟨e,x,0⟩ := by
    simp [Two.step,boot,prep,copy]
  rw [←copied u e,←y]
  constructor
  · rintro ⟨n,t⟩
    match n with
    | 0 => simp [iterateSource,Two.stopped,prep,boot] at t
    | 1 => simp [iterateSource,Two.stopped,Two.step,prep,boot] at t
    | n+2 => exact ⟨n,t⟩
  rintro ⟨n,t⟩
  exact ⟨n+2,t⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
