import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRepeat

/-! The n-th visit reads the n-th base-d digit, least significant first. All positions are in the initial coordinate system. The reader is external and the row evolves without intervention. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {d i n t w r z : Nat}

theorem digit (h : 0<d) (a : Visit (machine d i) d n t w)
    (e : report (view (machine d i) t w) d r z) :
    z<d ∧ residual d z=(i/d^n)%d := by
  have v := (repeatLaw h (starts d i) a).2
  have g := agrees (admitReport h v) e
  obtain ⟨rfl,rfl⟩ := g
  exact ⟨(phaseAt h _).2,(division h _).2 _ _ (produced h _) |>.2.2⟩

theorem physical (h : 0<d) (a : Visit (machine d i) d n t w) :
    ∀k≤i/d^n, Rule30.run (machine d i) (t+15*k) (↑(t+15*k : Nat)+408-↑w)=(k != i/d^n) := by
  intro k l
  have e := visible (repeatLaw h (starts d i) a).2 k l
  rw [resumed] at e
  rw [←e];congr 1 <;> omega

theorem repeated (h : 0<d) (i n : Nat) :
    let y := machine d i
    ∃t w,Visit y d n t w ∧ n≤t ∧
      (∀u v,Visit y d n u v → t=u ∧ w=v) ∧
      (∀k≤i/d^n,Rule30.run y (t+15*k) (↑(t+15*k : Nat)+408-↑w)=(k != i/d^n)) ∧
      (∃r z,report (view y t w) d r z) ∧
      (∀r z,report (view y t w) d r z → z<d ∧ residual d z=(i/d^n)%d) := by
  obtain ⟨t,w,a⟩ := existsVisit h (starts d i) n
  obtain ⟨v,g⟩ := repeatLaw h (starts d i) a
  exact ⟨t,w,a,v,fun _ _ => deterministic a,physical h a,⟨_,_,admitReport h g⟩,fun _ _ => digit h a⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
