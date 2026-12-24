import Rule30.CouplerStripeSelectBankVoteEastStripResult

/-! The actual slot is one pair past the earlier sender,
plus the number of complete equal pairs. The marker side retains
the low bit of the first disagreement index. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

def target (p : Point) (k : Nat) : Point :=
  ⟨p.tick*4,p.slot+1+k/2,decide (k%2=0)⟩

theorem marker (p : Point) (k : Nat) : Bridge.marker (target p k)=place p k := by
  rw [Bridge.level,Bridge.marker,Depth.spot]
  by_cases e : k%2=0
  · simp [target,e];omega
  simp [target,e]
  omega

theorem depth (p : Point) (k : Nat) :
    Depth.slot (target p k).slot=place p (2*(k/2)+2) := by
  rw [Bridge.level,Depth.slot]
  simp only [target]
  omega

theorem pair (p : Point) (k : Nat) : Bridge.pair p (target p k)=2*(k/2) := by
  unfold Bridge.pair
  simp only [target]
  omega

theorem timed (p : Point) (k : Nat) : Route.Timed p (target p k) :=
  ⟨0,by simp [target,Route.tick]⟩

theorem grows (p : Point) (k : Nat) : p.slot<(target p k).slot := by
  simp only [target]
  omega

theorem uniqueMarker (p : Point) (i k : Nat) : target p i=target p k ↔ i=k := by
  constructor
  · intro e
    have z := congrArg Bridge.marker e
    rw [marker,marker,Bridge.level,Bridge.level] at z
    omega
  rintro rfl
  rfl

theorem terminal (p : Point) {n k : Nat} (l : k≤2*n) :
    (target p k).slot=p.slot+1+n ↔ k=2*n := by
  simp only [target]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Index
