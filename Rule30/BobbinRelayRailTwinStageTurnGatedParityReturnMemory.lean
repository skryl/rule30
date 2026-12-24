import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnApart

/-!
After any number of physical gates the finite word alone distinguishes both
unbounded inputs, the guard operand and elapsed time. Coordinates are unnecessary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {N i j r s t u : Nat} {c f : Bool}

theorem square (p : i≤N) (q : j≤N) (a : r≤N) (b : s≤N)
    (h : record N i j c t=record N r s f u) :
    i=r ∧ j=s ∧ c=f ∧ t=u := by
  obtain ⟨l,e⟩ := unique (lifted p q c).root (lifted a b f).root h
  obtain ⟨g,x,y⟩ := determined p q a b e
  have d := (balance p q).1
  rw [x,y] at d
  have z := (balance a b).1
  have w : i+j=r+s := by omega
  unfold pre at x
  have k : j=s := by omega
  rw [k,g] at l
  exact ⟨by omega,k,g,by omega⟩

theorem persistent (h : record (i+j) i j c t=record (r+s) r s f u) :
    i=r ∧ j=s ∧ c=f ∧ t=u := by
  have p : i≤i+j := by omega
  have q : j≤i+j := by omega
  have a : r≤r+s := by omega
  have b : s≤r+s := by omega
  obtain ⟨l,e⟩ := unique (lifted p q c).root (lifted a b f).root h
  obtain ⟨g,x,y⟩ := determined p q a b e
  have d := (balance p q).1
  rw [x,y] at d
  have z := (balance a b).1
  unfold bias at d z
  have w : i+j=r+s := by omega
  unfold pre at x
  have k : j=s := by omega
  rw [k,g] at l
  exact ⟨by omega,k,g,by omega⟩

theorem forever (i j : Nat) (c : Bool) :
    Active (initial (i+j) i j c) (base (i+j) i j c) (billing j c) (frame j c) :=
  orbit (by omega) (by omega) c

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
