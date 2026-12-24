import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowCompile

/-! The raw halt cell. Each reached origin launches the same first-low scan. Exactly 780 ticks later and 340 sites west a single bit tests the current label. Reaching the origin still requires the external pair. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

def signal (y : Row) (d : Nat) :=
  ∃r, first y d r ∧ answer y d r=true

theorem asCell (y : Row) (d : Nat) (p : Point) :
    signal (move y p) d ↔ ∃r,
      (∀k<r,Rule30.run y (p.1+date d k) (place d k+↑p.1-↑p.2)=true) ∧
      Rule30.run y (p.1+date d r) (place d r+↑p.1-↑p.2)=false ∧
      Rule30.run y (p.1+date d r+780) (place d r-340+↑p.1-↑p.2)=true := by
  simp only [signal,move,first,event,answer,resumed,Nat.add_assoc,and_assoc]

theorem divisibility {d i : Nat} {y : Row} (h : 0<d) (g : admits y d i) :
    signal y d ↔ i%d=0 := by
  obtain ⟨f,n,B,u,rfl⟩ := g
  rw [←Nat.dvd_iff_mod_eq_zero]
  exact yes u h

def detects (y : Row) (M : Machine) := ∃n p,Reached y M n p ∧ signal (move y p) M.d

variable {m : Nat} {p : Two.Ray.Table m} {c : Two.Ray.State m}
    {y : Row} {n : Nat} {u : Point}

theorem invariant (h : reserved p) (g : admits y (table p).d (code c))
    (r : Reached y (table p) n u) :
    admits (move y u) (table p).d (code (iterateSource (Two.step p) c n)) := by
  rw [←simulate h]
  exact (law g r).2

theorem flags (h : reserved p) (g : admits y (table p).d (code c))
    (r : Reached y (table p) n u) :
    signal (move y u) (table p).d ↔ Two.stopped p (iterateSource (Two.step p) c n) := by
  rw [divisibility (table p).pos (invariant h g r),Two.stopped,h]
  exact marked _

theorem equivalence (h : reserved p) (g : admits y (table p).d (code c)) :
    detects y (table p) ↔ Halts (Two.step p) (Two.stopped p) c := by
  constructor
  · rintro ⟨n,u,r,e⟩
    exact ⟨n,(flags h g r).mp e⟩
  rintro ⟨n,e⟩
  obtain ⟨u,r⟩ := arrive (M:=table p) g n
  exact ⟨n,u,r,(flags h g r).mpr e⟩

def seed (p : Two.CM.Table) (s : Two.CM.State) :=
  machine (table (Two.CM.program p)).d (code (Two.CM.start p s))

theorem exact (p : Two.CM.Table) (s : Two.CM.State) :
    detects (seed p s) (table (Two.CM.program p)) ↔ Two.CM.Terminates p s := by
  rw [seed,equivalence (labels p) (starts _ (code (Two.CM.start p s))),
    Two.CM.correct,Two.CM.partialRun]

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
