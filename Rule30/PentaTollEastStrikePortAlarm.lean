import Rule30.PentaTollEastStrikePortAdmission

namespace Rule30.Penta.Toll.East.StrikePort
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

/-! The standard spatial detector is exact at every tick
from the start of the modified Strike turn. The two cases
both return to slot 1 on the original unedited clock. -/

open Meter (spins spinCost spinApply)

def target := Strike.control 36 (spins 34) (Strike.pack Strike.rest Strike.stock)
def preload := Holly.batch lead target

variable {x : Row} {i : Digit}

theorem execute (g : Loaded x target i) :
    Strike.Region (run x 19) 524269 (high i=true) ∧ Strike.Base (run x 524288) 1 := by
  have p : Strike.Takes (run x 19) (Strike.pack Strike.rest Strike.stock)
      (Strike.image 0 (high i)) 36 72 7 (spins 34) :=
    ⟨by decide,g.launch⟩
  have r : Strike.Region (run x 19) 14896 (Strike.signal 0 (high i)) :=
    p.region (by decide) (by decide) (by decide) (fun _ => rfl)
      (by simp [Strike.signal]) (by decide)
  have b : Holly.Held (run (run x 19) 14896)
      (Strike.pack Strike.rest Strike.stock) (Strike.startPhase 0 (high i)) := by
    have f := p.read (by rw [spinCost])
    rw [spinApply] at f
    exact f
  have a := Strike.extend (y:=Strike.stock) Strike.rest r b
  rw [Strike.lengthRest,Strike.writes,←run_add,
    show Meter.tick (high i) 0=1 by cases high i <;> decide,
    Strike.marks,show Meter.good (524288*(0 : Strike.Slot).val) ↔ True by unfold Meter.good;decide,and_true] at a
  exact a

theorem allTicks (g : Loaded x target i) (t : Nat) :
    Strike.alarm.fires (run x t) ↔ t=978 ∧ high i=true := by
  obtain ⟨r,b⟩ := execute g
  by_cases e : t<19
  · exact iff_of_false (fun a => Strike.stop (s:=19) r.blank (Strike.confirms a)
      (by omega) (by omega)) (by omega)
  by_cases f : t<524288
  · have q := b.contact.blank
    rw [←run_add,show 524288+19=19+(524269+19) by decide,run_add] at q
    have u := r.decode q (t:=t-19) (by omega)
    rw [←run_add,show 19+(t-19)=t by omega] at u
    rw [u,show t-19=959 ↔ t=978 by omega]
  have y := b.silent (t-524288)
  rw [←run_add,show 524288+(t-524288)=t by omega] at y
  exact iff_of_false y (by omega)

end Rule30.Penta.Toll.East.StrikePort
