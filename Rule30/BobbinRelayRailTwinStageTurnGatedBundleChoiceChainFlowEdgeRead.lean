import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgeSamples

/-! The first low of the reading probe and the first high of its bounded scan are identical in the travelling threshold and the true dividend orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

variable {d i r z : Nat} {y : Row}

def query (o : Point → Bool) (d r z : Nat) :=
  (∀k<r,o (Paths.gate d k)=true) ∧ o (Paths.gate d r)=false ∧
  (∀k<z,o (lag d r k)=false) ∧ o (lag d r z)=true ∧ z<d

theorem formula (h : 0<d) (i : Nat) :
    (d+1)*hit d i=(d+1)*i+hit d i+complement d i := by
  rw [hit,Nat.mul_add,Nat.succ_mul d (ceiling d i)]
  have v := (atHit h i).2
  rw [(phaseAt h i).1] at v
  omega

theorem crossing (h : 0<d) (i r : Nat) :
    atPoint d i (Paths.gate d r)=true ↔ r<hit d i := by
  rw [Paths.gate,body]
  have t := formula h i
  have u := (phaseAt h i).2
  constructor
  · intro v
    apply Nat.lt_of_not_ge
    intro g
    have e := Nat.mul_le_mul_left d g
    rw [Nat.succ_mul d r] at v
    rw [Nat.succ_mul d (hit d i)] at t
    omega
  intro v
  have e := Nat.mul_le_mul_left d (Nat.succ_le_of_lt v)
  rw [Nat.mul_succ] at e
  rw [Nat.succ_mul d r]
  rw [Nat.succ_mul d (hit d i)] at t
  omega

theorem flash (h : 0<d) (i z : Nat) :
    atPoint d i (lag d (hit d i) z)=true ↔ complement d i≤z := by
  rw [Paths.lag,Edge.after,formula h]
  omega

theorem threshold (h : 0<d) (i : Nat) :
    query (atPoint d i) d (hit d i) (complement d i) := by
  refine ⟨fun _ v => (crossing h _ _).mpr v,?_,?_,(flash h _ _).mpr (Nat.le_refl _),(phaseAt h i).2⟩
  · exact Bool.eq_false_iff.mpr (fun g => Nat.lt_irrefl _ ((crossing h _ _).mp g))
  intro k v
  exact Bool.eq_false_iff.mpr (fun g => Nat.not_le_of_lt v ((flash h _ _).mp g))

theorem agreesOn {o : Point → Bool} {u v : Nat}
    (a : query o d r z) (b : query o d u v) : r=u ∧ z=v := by
  have l : r=u := by
    rcases Nat.lt_trichotomy r u with g|g|g
    · have t := b.1 r g;rw [a.2.1] at t;contradiction
    · exact g
    have t := a.1 u g;rw [b.2.1] at t;contradiction
  subst u
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy z v with g|g|g
  · have t := b.2.2.1 z g;rw [a.2.2.2.1] at t;contradiction
  · exact g
  have t := a.2.2.1 v g;rw [b.2.2.2.1] at t;contradiction

theorem sameReads (h : 0<d) (g : admits y d i) :
    Paths.reads y d r z ↔ query (atPoint d i) d r z := by
  rw [fullReading h g]
  constructor
  · rintro ⟨rfl,rfl⟩;exact threshold h _
  exact fun t => agreesOn t (threshold h _)

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
