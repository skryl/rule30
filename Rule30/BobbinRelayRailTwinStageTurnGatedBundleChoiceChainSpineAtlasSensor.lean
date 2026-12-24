import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasWatch

/-! Even a reader allowed to inspect each complete block before updating its finite state has an explicit bound on its first possible acceptance. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

structure Sensor (n : Nat) (α : Type) where
  start : Fin n
  next : Fin n → α → Fin n
  test : Fin n → α → Prop

namespace Sensor

variable {n d : Nat} {α : Type} (s : Sensor n α) (input : Nat → α)

def state : Nat → Fin n
  | 0 => s.start
  | i+1 => s.next (state i) (input i)

def hit (k : Nat) := s.test (s.state input k) (input k)

theorem copy (e : ∀i≥d,∀j≥d,input i=input j)
    {i j : Nat} (u : d≤i) (v : d≤j) (q : s.state input i=s.state input j) (k : Nat) :
    s.state input (i+k)=s.state input (j+k) := by
  induction k with
  | zero => exact q
  | succ k ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,state,state,ih,e (i+k) (by omega) (j+k) (by omega)]

theorem repeatState (d : Nat) :
    ∃i j,d≤i ∧ i<j ∧ j≤d+n ∧ s.state input i=s.state input j := by
  obtain ⟨a,b,l,v,h⟩ := Cascade.duplicate n (fun k => (s.state input (d+k)).val)
    (fun k => (s.state input (d+k)).isLt)
  exact ⟨d+a,d+b,by omega,by omega,by omega,Fin.ext h⟩

theorem shorten (e : ∀i≥d,∀j≥d,input i=input j) (k : Nat) :
    ∃j<d+n, s.hit input k ↔ s.hit input j := by
  obtain ⟨a,b,l,v,w,h⟩ := s.repeatState input d
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k<d+n
    · exact ⟨k,z,Iff.rfl⟩
    let t := k-b
    have f : k=b+t := by unfold t;omega
    obtain ⟨j,c,u⟩ := ih (a+t) (by omega)
    have q : s.hit input (a+t) ↔ s.hit input (b+t) := by
      rw [hit,hit,s.copy input e l (by omega) h t,e (a+t) (by omega) (b+t) (by omega)]
    exact ⟨j,c,by rw [f];exact q.symm.trans u⟩

theorem deadline (e : ∀i≥d,∀j≥d,input i=input j) :
    (∃k,s.hit input k) ↔ ∃j<d+n,s.hit input j := by
  constructor
  · rintro ⟨k,t⟩
    obtain ⟨j,c,u⟩ := s.shorten input e k
    exact ⟨j,c,u.mp t⟩
  rintro ⟨j,_,t⟩
  exact ⟨j,t⟩

end Sensor

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
