import Rule30.DoubleWideTable
import Rule30.DoublePortWide

/-!
The inverse controller phase is 62 commands and 34 ticks.
Reducing by the whole commands permits direct use of the 30-ray
table, independently of the mask or the two register sizes.
-/
namespace Rule30.Double.Wide
open Rotor.Front.Pair.Compass.Four (sweep)
variable (m : Mask.Table) (s : State)

private theorem early_sweep {j : Nat} (h : j<30) :
    power (4002-j) (code m s)=sweep 1 (code m (iterateSource (Mask.step m) s 62)) (34-j) := by
  rw [show 4002-j=64*62+(34-j) by omega,power_plus,power_sweep,power_sweep,code_steps]

theorem clean (j : Fin 30) :
    (sweep 1 (code m s) (4002-j.val) >>> j.val)%512≠167 := by
  obtain ⟨u,d,e⟩ := Wide.split m (iterateSource (Mask.step m) s 62)
  rw [← power_sweep,early_sweep m s j.isLt,e]
  exact early_clear u d j

theorem decode_before (X : Nat → Bool)
    (h : ∀ j, X j=if j<30 then (power (4002-j) (code m s)).testBit j else false)
    (j : Nat) : Pulse.decode (fun i => X (j+i))=0 := by
  by_cases l : j<30
  · obtain ⟨u,d,e⟩ := Wide.split m (iterateSource (Mask.step m) s 62)
    have r (i : Nat) (_ : i<9) : X (j+i)=early (4*u.code+d.val) (j+i) := by
      rw [h,early]
      split
      · rename_i p
        rw [early_sweep m s p,e]
      · rfl
    rw [Pulse.decode_eq r]
    exact early_decode u d ⟨j,l⟩
  apply Pulse.decode_dark
  rw [Nat.add_zero,h,if_neg l]

end Rule30.Double.Wide
