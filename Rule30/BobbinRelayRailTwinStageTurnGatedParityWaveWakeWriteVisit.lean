import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteMatch

/-!
For either desired old target there is a visit giving the same physical control and lower register value, one half-period apart.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {T t n p : Nat}

theorem visit (h : Drifted x o T) (l : readyAt x o T n≤t) (b : Bool) :
    ∃s,(s=t ∨ s=t+period n) ∧
      (∀i<n,read x o T s i=read x o T t i) ∧
      Gate x o (address x o T n) s (control x o (address x o T n) t) b := by
  have m := (taps h n).2.2.2
  have z := actual (m t l).2
  by_cases e : rail x o t (address x o T n)=b
  · refine ⟨t,Or.inl rfl,fun i _ => rfl,?_⟩
    rw [←e]
    exact z
  refine ⟨t+period n,Or.inr rfl,(roll h l).1,?_⟩
  have y : (!rail x o t (address x o T n))=b := by
    cases v : rail x o t (address x o T n) <;> cases b <;> simp [v] at e ⊢
  rw [←y]
  exact reverse z m l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
