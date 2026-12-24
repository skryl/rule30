import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasLane
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasFixed

/-! A literal stop command occurs arbitrarily late even on the installed encoding of a divergent two-counter computation. The false reports come from other starts, never the certified external route. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

open Rule30.DoubleRelay.Bobbin

theorem doneAfter (h : M.done j) (i k : Nat) :
    ∃n,k≤n ∧ M.done (i+n) := by
  let b := i+k
  have a := Nat.le_mul_of_pos_left b M.pos
  have v : i+k≤j+M.d*b := by unfold b at *;omega
  refine ⟨j+M.d*b-i,by omega,?_⟩
  rw [Nat.add_sub_of_le (show i≤j+M.d*b by omega),Machine.done,shift]
  exact h

theorem another (h : Room M G) (v : 2≤G) (t : M.done j) (i k : Nat) :
    ∃n,k≤n ∧ k≤(point G M.d n).1 ∧ Live (rowAt M G i) M G (i+n) (point G M.d n) ∧
      stop (rowAt M G i) G M.d (point G M.d n) ∧ lit (rowAt M G i) G M.d i n := by
  obtain ⟨n,b,a⟩ := doneAfter t i k
  have f := all h i n
  exact ⟨n,b,Nat.le_trans b (goes (Balanced.positive h) M.pos n),f,(stopped h v f).mpr a,
    (lane h _ _).mpr a⟩

def infiniteCode := Charged.instanceCode Two.CM.example3 ⟨0,0,0⟩

theorem forever : ¬detects (installed infiniteCode) := by
  intro e
  have t := (correct Two.CM.example3 ⟨0,0,0⟩).mp e
  exact Nat.lt_irrefl _ ((Two.CM.example3_result 0 0).mp t)

theorem hasStop : ∃j,program.done j := by
  let z := Charged.instanceCode Two.CM.example3 ⟨0,1,0⟩
  have t : detects (installed z) := (correct Two.CM.example3 ⟨0,1,0⟩).mpr
    ((Two.CM.example3_result 1 0).mpr (by decide))
  have e : 2≤fixedWidth := Nat.le_add_left _ _
  have h : Halts program.next program.done (entry z) :=
    (execute (room Universal.program) (growing Universal.program) e (entry z)).mp t
  obtain ⟨n,f⟩ := h
  exact ⟨_,f⟩

theorem signals (z k : Nat) :
    ∃n,k≤n ∧ k≤(point fixedWidth program.d n).1 ∧
      Live (installed z) program fixedWidth (entry z+n) (point fixedWidth program.d n) ∧
      stop (installed z) fixedWidth program.d (point fixedWidth program.d n) ∧
      lit (installed z) fixedWidth program.d (entry z) n := by
  obtain ⟨j,s⟩ := hasStop
  have e : 2≤fixedWidth := Nat.le_add_left _ _
  exact another (room Universal.program) e s (entry z) k

theorem falseHits (k : Nat) :
    let x := installed infiniteCode
    ¬detects x ∧ ∃n,k≤n ∧ k≤(point fixedWidth program.d n).1 ∧
      lit x fixedWidth program.d (entry infiniteCode) n ∧
      stop x fixedWidth program.d (point fixedWidth program.d n) ∧
      ∀m,¬Visit x fixedWidth program.d m (point fixedWidth program.d n) := by
  obtain ⟨n,b,u,_,t,l⟩ := signals infiniteCode k
  exact ⟨forever,n,b,u,l,t, fun _ v => forever (onPath v (.hit t))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
