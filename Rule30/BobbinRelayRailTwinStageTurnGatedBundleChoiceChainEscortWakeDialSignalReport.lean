import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialSignalTurn

/-!
Read the moving bit at an actual clock turn. No data scan at the final visit is needed to raise a report. Unsynchronized lows occur forever.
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

variable {M : Machine} {x : Row} {G i k : Nat} {p b : Point} {u : Nat} {e : Int}

def Report (x : Row) (G d : Nat) (e : Int) :=
  ∃k p b,Visit x G d k p ∧ knocks x G d p b ∧ ray x (e-4) b.1=false

theorem somewhere (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p)
    (l : Halts M.next M.done (iterateSource M.next i k)) :
    ∃j q,Visit x G M.d j q ∧ M.done (iterateSource M.next i j) := by
  obtain ⟨n,a⟩ := l
  induction n generalizing p k with
  | zero => exact ⟨k,p,r,a⟩
  | succ n ih =>
    by_cases y : M.done (iterateSource M.next i k)
    · exact ⟨k,p,r,y⟩
    obtain ⟨_,_,_,t⟩ := continuation h g v f r y
    apply ih t
    rw [Spine.extend]
    exact a

theorem sound (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (z : Aligned M G i) (a : Header x e u) (l : u%8=7) :
    Report x G M.d e ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,b,r,y,s⟩
    exact ⟨k,(observes h g v f z a l r y).mp s⟩
  intro t
  obtain ⟨k,p,r,w⟩ := somewhere h g v f Visit.first t
  have y := (only h g v f r).mpr (rfl : start M G i k p=start M G i k p)
  exact ⟨_,_,_,r,y,(observes h g v f z a l r y).mpr w⟩

theorem unguarded (a : Header x e u) (l : u%8=7) (n : Nat) :
    ∃t>n,ray x (e-4) t=false := by
  refine ⟨8*n+4,by omega,?_⟩
  rw [(clock a _).2,fourth,show (u+(8*n+4))%8=3 by omega]
  decide

end Signal

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
