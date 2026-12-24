import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRead
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeRebase

/-! Use exactly the same contact and padding rule with an arbitrary field of sample bits. For every physical pass the travelling threshold gives the same trigger, digit and next origin. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

abbrev Field := Point → Bool

def trip (o : Field) (d a b z : Nat) (p : Point) :=
  ∃r m n, query o d r z ∧ Paths.marker d a m=follower d r n ∧
    p=Paths.join (Paths.marker d a m) (Paths.pad d z a b)

def roundTrip (o : Field) (M : Machine) (u : Point) :=
  ∃z p q, trip o M.d M.d (residual M.d z) z p ∧
    trip (movePoint o p) M.d (Relay.order M z).a (Relay.order M z).b z q ∧
    u=Paths.join p q

def flashAt (o : Field) (d : Nat) := ∃r,query o d r 0

variable {d a b i z : Nat} {p q u : Point} {M : Machine} {y : Row}

theorem sameTrip (h : 0<d) (g : admits y d i) :
    transit y d a b z p ↔ trip (atPoint d i) d a b z p := by
  simp only [transit,trip,sameReads h g]

theorem stay (h : 0<d) (g : admits y d i) (v : fetch y d z p) :
    movePoint (atPoint d i) p=atPoint d i := by
  have t := newPhase h g v
  rw [(fetchLaw h g v).2.1,Nat.add_comm,Nat.mod_add_div] at t
  exact t

theorem cycleMatched (g : admits y M.d i) :
    cycle y M u ↔ roundTrip (atPoint M.d i) M u := by
  constructor
  · rintro ⟨z,v,w,f,e,rfl⟩
    have h := (fetchLaw M.pos g f).2.2.2
    refine ⟨z,v,w,(sameTrip M.pos g).mp f,?_,rfl⟩
    rw [stay M.pos g f]
    exact (sameTrip M.pos h).mp e
  rintro ⟨z,v,w,f,e,rfl⟩
  have t : fetch y M.d z v := (sameTrip M.pos g).mpr f
  have l := (fetchLaw M.pos g t).2.2.2
  rw [stay M.pos g t] at e
  exact ⟨z,v,w,t,(sameTrip M.pos l).mpr e,rfl⟩

theorem go (g : admits y M.d i) (v : cycle y M u) :
    movePoint (atPoint M.d i) u=atPoint M.d (M.next i) := by
  obtain ⟨z,p,q,f,e,rfl⟩ := v
  have t := fetchLaw M.pos g f
  have j : movePoint (atPoint M.d i) (Paths.join p q)=
      movePoint (movePoint (atPoint M.d i) p) q := by
    funext x
    simp only [movePoint,Paths.join,Nat.add_assoc]
  rw [j,stay M.pos g f,newPhase M.pos t.2.2.2 e,Relay.order,decoded g f,Machine.next]
  cases M.lookup i with
  | none =>
    change atPoint _ (M.d*(i/M.d)+residual M.d z)=atPoint _ i
    rw [t.2.1,Nat.add_comm,Nat.mod_add_div]
  | some => rfl

theorem display (h : 0<d) (g : admits y d i) :
    signal y d ↔ flashAt (atPoint d i) d := by
  rw [divisibility h g,flashAt]
  simp only [←sameReads h g,fullReading h g]
  have e : complement d i=0 ↔ i%d=0 := by rw [←(phaseAt h i).1,exactHit h i]
  constructor
  · exact fun v => ⟨_,rfl,(e.mpr v).symm⟩
  rintro ⟨_,_,v⟩
  exact e.mp v.symm

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
