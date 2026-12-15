import Rule30.DoublePulseCode
import Rule30.DoublePortCore

/-!
A finite controller is the only possible source of a time code before
the program. All 64 ports are checked, including windows straddling
the first controller bit and the blank half-line.
-/
namespace Rule30.Double.Pulse
open Rotor.Front.Pair.Compass.Four (sweep)

private def lead (u : Port) (j : Nat) :=
  if j<28 then (sweep 1 u.code (48-j)).testBit j else false

set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private theorem lead_table (u : Port) (j : Fin 28) :
    decode (fun i => lead u (j.val+i))=0 := by
  revert u
  apply Port.all
  revert j
  decide +kernel

theorem decode_before (s : State) (X : Nat → Bool)
    (h : ∀ j, X j=if j<28 then (power (1968-j) s.code).testBit j else false)
    (j : Nat) : decode (fun i => X (j+i))=0 := by
  by_cases l : j<28
  · let u := (iterateSource State.next s 30).port
    have a (i : Nat) (_ : i<9) : X (j+i)=lead u (j+i) := by
      rw [h, lead]
      split
      · rw [show 1968-(j+i)=64*30+(48-(j+i)) by omega,power_plus,
          power_sweep,power_sweep,s.steps]
        rfl
      · rfl
    rw [decode_eq a]
    exact lead_table u ⟨j,l⟩
  apply decode_dark
  rw [Nat.add_zero,h,if_neg l]

end Rule30.Double.Pulse
