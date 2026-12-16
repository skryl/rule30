import Rule30.TrackBeaconCopies
import Rule30.TrackBeaconWhole

/-! On the same infinite physical trajectory there are arbitrarily
late exact whole-row restarts, in order, of genuine halting and
nonhalting compiler inputs. The apparent reports disagree. -/
namespace Rule30.TrackBeacon
open Ruler (frame)
set_option Elab.async false

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem alternating (T : Nat) :
    ∃t u x y,T<t ∧ t<u ∧ T<x ∧ T<y ∧
      frame (install p s) t=install halt ⟨0,x,0⟩ ∧
      frame (install p s) u=install loop ⟨0,y,0⟩ ∧
      (∀a : Stage,a.Notice clock (frame (install p s) t)) ∧
      (∀a : Stage,¬a.Notice clock (frame (install p s) u)) ∧
      (∃K,Train clock (frame (install p s) t) K) ∧
      (∀i,i≤4 → ¬Report clock (frame (install p s) u) i) := by
  obtain ⟨t,x,l,k,e⟩ := (Scheme.beacon.alternating p s T).1
  obtain ⟨u,y,f,g,h⟩ := (Scheme.beacon.alternating p s t).2
  simp only [Scheme.beacon] at e h
  refine ⟨t,u,x,y,l,f,k,Nat.lt_trans l g,e,h,?_⟩
  change frame (install p s) t=install halt ⟨0,x,0⟩ at e
  change frame (install p s) u=install loop ⟨0,y,0⟩ at h
  rw [e,h]
  exact ⟨fun a => (a.fixed ..).mpr (stopsNow _),
    fun a z => never _ ((a.fixed ..).mp z),(fixedBurst ..).mpr (stopsNow _),
    fun i hi z => never _ ((fixed loop _ hi).mp z)⟩

end Rule30.TrackBeacon
