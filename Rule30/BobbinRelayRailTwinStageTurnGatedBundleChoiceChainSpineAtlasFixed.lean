import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasLoad

/-! From an arbitrary installed row, a different external starting point on the fixed line can represent any counter program and input. The choice of point is essential. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Rule30.DoubleRelay.Bobbin

abbrev labels := (Two.Quotient.layout Universal.alphabet Universal.interpreter).length
abbrev Input := Two.Ray.State labels

def start (z : Nat) : Input := ⟨Universal.entry,z,0⟩
def loadAt (i k z : Nat) := slot labels i k (start z)

theorem every (i k z : Nat) :
    Ends (rowAt program fixedWidth i) fixedWidth program.d (loadAt i k z) ↔
      Halts (Two.step Universal.program) (Two.stopped Universal.program) (start z) :=
  restart Universal.program i k (start z)

theorem universal (i k : Nat) (p : Two.CM.Table) (s : Two.CM.State) :
    Ends (rowAt program fixedWidth i) fixedWidth program.d (loadAt i k (Charged.instanceCode p s))
      ↔ Two.CM.Terminates p s := by
  rw [every,start,Charged.instanceCode,Universal.fixed,Two.CM.correct,Two.CM.partialRun]

theorem placed (i k z : Nat) : k≤(loadAt i k z).1 ∧ On fixedWidth (loadAt i k z) :=
  ⟨beyond i k (start z),(loaded Universal.program i k (start z)).1⟩

theorem elsewhere (z k : Nat) (p : Two.CM.Table) (s : Two.CM.State) :
    ∃q : Point, k≤q.1 ∧ On fixedWidth q ∧
      (Ends (installed z) fixedWidth program.d q ↔ Two.CM.Terminates p s) := by
  let v := Charged.instanceCode p s
  exact ⟨loadAt (entry z) k v,(placed _ _ _).1,(placed _ _ _).2,universal (entry z) k p s⟩

theorem pair (z k : Nat) :
    ∃p q : Point, k≤p.1 ∧ k≤q.1 ∧ On fixedWidth p ∧ On fixedWidth q ∧
      Ends (installed z) fixedWidth program.d p ∧ ¬Ends (installed z) fixedWidth program.d q := by
  obtain ⟨p,b,e,t⟩ := elsewhere z k Two.CM.example3 ⟨0,1,0⟩
  obtain ⟨q,c,f,u⟩ := elsewhere z k Two.CM.example3 ⟨0,0,0⟩
  exact ⟨p,q,b,c,e,f,t.mpr ((Two.CM.example3_result 1 0).mpr (by decide)),
    fun h => Nat.lt_irrefl _ ((Two.CM.example3_result 0 0).mp (u.mp h))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
