import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgePlain

/-! Only two congruence classes of light rays can be read. Agreement on them suffices for any number of trips. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def matchesAt (d : Nat) (f g : Field) :=
  ∀t s,f (t,Paths.width d*s)=g (t,Paths.width d*s) ∧
    f (t,Paths.width d*s+1120)=g (t,Paths.width d*s+1120)

def aligned (d : Nat) (p : Point) := ∃s,p.2=Paths.width d*s

variable {M : Machine} {f g : Field} {p q : Point} {d a b r z n : Nat}

theorem preserve (h : matchesAt d f g) (e : aligned d p) :
    matchesAt d (movePoint f p) (movePoint g p) := by
  obtain ⟨k,l⟩ := e
  intro t s
  dsimp only [movePoint,Paths.join]
  rw [l,←Nat.mul_add,←Nat.add_assoc,←Nat.mul_add]
  exact h _ _

theorem queryEq (h : matchesAt d f g) : query f d r z ↔ query g d r z := by
  have l (i : Nat) : f (Paths.gate d i)=g (Paths.gate d i) :=
    (h (cost d*i+15*i) i).1
  have v (i : Nat) : f (Paths.lag d r i)=g (Paths.lag d r i) :=
    (h (cost d*(r+i)+15*r+780) (r+i)).2
  simp only [query,l,v]

theorem tripEq (h : matchesAt d f g) : trip f d a b z p ↔ trip g d a b z p := by
  simp only [trip,queryEq h]

theorem tripAlign (e : trip f d a b z p) : aligned d p := by
  obtain ⟨r,m,n,v,k,rfl⟩ := e
  rw [Paths.marker,Paths.pad,plus]
  exact ⟨_,rfl⟩

theorem combine (h : aligned d p) (l : aligned d q) : aligned d (Paths.join p q) := by
  obtain ⟨i,v⟩ := h
  obtain ⟨j,w⟩ := l
  refine ⟨i+j,?_⟩
  dsimp only [Paths.join]
  rw [v,w,Nat.mul_add]

theorem roundAlign (e : roundTrip f M p) : aligned M.d p := by
  obtain ⟨_,_,_,l,v,rfl⟩ := e
  exact combine (tripAlign l) (tripAlign v)

theorem roundEq (h : matchesAt M.d f g) : roundTrip f M p ↔ roundTrip g M p := by
  constructor
  · rintro ⟨j,u,v,s,t,rfl⟩
    exact ⟨j,u,v,(tripEq h).mp s,(tripEq (preserve h (tripAlign s))).mp t,rfl⟩
  rintro ⟨j,u,v,s,t,rfl⟩
  exact ⟨j,u,v,(tripEq h).mpr s,(tripEq (preserve h (tripAlign s))).mpr t,rfl⟩

theorem pathAlign (e : Visit f M n p) : aligned M.d p := by
  induction e with
  | first => exact ⟨0,by simp⟩
  | step v _ ih => exact combine (roundAlign v) ih

theorem pathEq (h : matchesAt M.d f g) : Visit f M n p ↔ Visit g M n p := by
  induction n generalizing f g p with
  | zero =>
    constructor <;> intro e <;> cases e <;> exact .first
  | succ n ih =>
    constructor
    · intro e
      cases e with
      | step v u => exact .step ((roundEq h).mp v) ((ih (preserve h (roundAlign v))).mp u)
    intro e
    cases e with
    | step v u => exact .step ((roundEq h).mpr v) ((ih (preserve h (roundAlign v))).mpr u)

theorem outcomeEq (h : matchesAt M.d f g) : received f M ↔ received g M := by
  constructor
  · rintro ⟨n,u,v,r,w⟩
    exact ⟨n,u,(pathEq h).mp v,r,(queryEq (preserve h (pathAlign v))).mp w⟩
  rintro ⟨n,u,v,r,w⟩
  exact ⟨n,u,(pathEq h).mpr v,r,(queryEq (preserve h (pathAlign v))).mpr w⟩

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
