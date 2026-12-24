import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitResult

/-! A forward observer can recover both residual magnitudes from each stage. The rear is read by the length of a run of positive markers, so this uses a variable number of later stages. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {f : Tape → Tape} {n B i j r a d : Nat}

def positive (y : Row) (r : Nat) := ∃c, records y r c true

theorem present (p : Supports f n B i j) (r : Nat) :
    positive (launch f n B j) r ↔ r<j := by
  have h := trace p r
  constructor
  · rintro ⟨c,g⟩
    have eq := (unique h g).2
    simp at eq
    omega
  intro t
  exact ⟨_,by rw [show true=(j-r != 0) by symm;simp;omega];exact h⟩

def decoded (y : Row) (r a d : Nat) :=
  records y r (credit a d) (d != 0) ∧
  (∀z<d,positive y (r+z)) ∧ ¬positive y (r+d)

theorem recover (p : Supports f n B i j) (r : Nat) :
    decoded (launch f n B j) r a d ↔ a=value i j r ∧ d=j-r := by
  constructor
  · rintro ⟨h,b,c⟩
    have e : d=j-r := by
      rw [present p] at c
      by_cases u : j-r<d
      · have g := (present p _).mp (b _ u)
        omega
      omega
    subst d
    have k := (unique h (trace p r)).1
    rw [←advance] at k
    unfold credit at k
    exact ⟨by omega,rfl⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨by rw [advance];exact trace p _,fun z l => (present p _).mpr (by omega),?_⟩
  rw [present p]
  omega

theorem step (p : Supports f n B i j) (h : decoded (launch f n B j) r a d) :
    decoded (launch f n B j) (r+1) (credit a d) (d-1) := by
  obtain ⟨rfl,rfl⟩ := (recover p r).mp h
  exact (recover p _).mpr ⟨advance i j r,by omega⟩

theorem grows (p : Supports f n B i j) (m : Nat) :
    decoded (launch f n B j) (j+m) (i+m) 0 :=
  (recover p _).mpr (by unfold value;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
