import Rule30.PentaTollEastStrikeGridBeats

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! The first segment ends after 113211 ticks. The second
begins with a guaranteed marker and supplies the same phase
to the returning transfer on both input histories. -/

structure Zone (x : Row) (b : Bool) : Prop where
  pin : run x 19 (-8)=b
  signal : Strike.Region (run x 19) 113192 (b=true)
  guard : Strike.Region (run x 113230) 326232 (true=true)

variable {x y : Row} {i : StrikePort.Digit}

theorem route (h : Two.Feedback.Five.Held x (path y) (StrikePort.state i)) :
    Zone x (StrikePort.high i) ∧ Holly.Held (run x 439462) y 2 := by
  obtain ⟨p,g⟩ := first (y:=Strike.pack early (marker (Strike.pack late y))) h
  have a := train (cs:=early) (y:=marker (Strike.pack late y)) g
  rw [lengths.1,merge] at a
  have b := train (cs:=late) (y:=y) (fixed (y:=Strike.pack late y) a.2)
  rw [lengths.2,arrive,←run_add,←run_add] at b
  exact ⟨⟨p,a.1,b.1⟩,b.2⟩

variable {b : Bool}

theorem Zone.primary (z : Zone x b) {t : Nat} (l : t<113230) :
    Strike.alarm.fires (run x t) ↔ t=978 ∧ b=true := by
  by_cases e : t<19
  · exact iff_of_false (fun a => Strike.stop (s:=19) z.signal.blank (Strike.confirms a)
      (by omega) (by omega)) (by omega)
  have q := z.guard.blank
  rw [show 113230=19+(113192+19) by decide,run_add] at q
  have u := z.signal.decode q (t:=t-19) (by omega)
  rw [←run_add,show 19+(t-19)=t by omega] at u
  rw [u,show t-19=959 ↔ t=978 by omega]

theorem Zone.secondary (z : Zone x b) {t : Nat} (l : 113230≤t) (u : t<436096) :
    Strike.alarm.fires (run x t) ↔ t=114189 := by
  constructor
  · intro h
    rw [show t=113230+(t-113230) by omega,run_add] at h
    rcases z.guard.only _ (by omega) (Strike.confirms h) with ⟨e,_⟩|e <;> omega
  rintro rfl
  have h := z.guard.shows rfl
  rw [←run_add] at h
  exact h

end Rule30.Penta.Toll.East.StrikeGrid
