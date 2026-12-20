import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationSafe

/-!
At the stationary read, the extra site on the west complements
between the two programs. Each complete extra lap toggles it on
both branches. The final 22 prehistory windows cross the joint
between the moving counter and the short plate.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open LampStop.Octave.Half.Band (Layer)
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false

def initial : Word := ⟨⟨false,false,true⟩,true⟩
def command (b : Bool) := if b then Mode.run initial else Mode.block initial
def wide (b z : Bool) := 2*(command b).seed+z.toNat
def endWord (b z : Bool) :=
  if b then marker+z.toNat else 0xd03a4+(!z).toNat
def crossing (b : Bool) (u : Nat) :=
  2^22*Table.layer (25+u)+(command b).phase u

theorem finish (b z : Bool) :
    wide b z<2^23 ∧ Layer free 23 (wide b z) 2327=endWord b z := by
  cases b <;> cases z <;> decide +kernel

theorem lap (b z : Bool) : Layer free 23 (wide b z) 4352=wide b (!z) := by
  cases b <;> cases z <;> decide +kernel

theorem clean (b : Bool) : ∀q : Fin 22,
    ((crossing b (2326-q.val)) >>> q.val)%2^23≠marker := by
  cases b <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
