import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireInput

/-!
Changing a departure bit changes the later control and target, with the physical guard and old target preserved.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

variable {x y : Row} {o i d : Int} {t k : Nat} {a b : Bool}

theorem transfer (g : rise i k=d-2)
    (h : East x y o t i) (v : rail y o t i=(!rail x o t i))
    (w : Gate x o d (t+k) a b) : Gate y o d (t+k) (!a) b := by
  have e := follow h k
  rw [g] at e
  have j : rail y o (t+k) (d-2)=(!rail x o (t+k) (d-2)) := by
    rw [←g,carry,carry,v,←fixed h k]
    cases rail x o t i <;> cases mask x o t i k <;> rfl
  have z := Write.actual ((e (d-1) (by omega)).symm.trans w.1)
  rw [j,w.2.1,←e d (by omega),w.2.2.1] at z
  exact z

def Transmits (x : Row) (o : Int) (t : Nat) (i : Int) (k : Nat) (d : Int) :=
  let y := flipAt x (point o t i)
  East x y o t i ∧ rail y o t i=(!rail x o t i) ∧
  ∃a b,Gate x o d (t+k) a b ∧ Gate y o d (t+k) (!a) b

theorem causal (g : rise i k=d-2) (w : Gate x o d (t+k) a b) :
    Transmits x o t i k d := by
  obtain ⟨e,v⟩ := depart x o t i
  exact ⟨e,v,a,b,w,transfer g e v w⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
