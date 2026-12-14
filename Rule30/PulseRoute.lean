import Rule30.PulseBand
import Rule30.PulseKeepT
import Rule30.PulseKeepF
import Rule30.PulseSetT
import Rule30.PulseSetF
import Rule30.PulseCoast

/-!
The active signal lies at one of two offsets. A load either preserves
it or advances both cases to the same position.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler keepTCheck keepFCheck setTCheck setFCheck coastCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000
variable {y : Row}


private theorem keepT0 (h : Mark entry 0 keepTWord 2331 y) :
    Mark middle 505 coastWord 2152 (frame y 540) ∧ Shared y 0 540 := by
  obtain ⟨k,r⟩ := h.travel keepT (q:=0) (i:=78) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

private theorem keepF0 (h : Mark entry 0 keepFWord 2350 y) :
    Mark middle 486 coastWord 2152 (frame y 540) ∧ Shared y 0 540 := by
  obtain ⟨k,r⟩ := h.travel keepF (q:=0) (i:=78) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

private theorem setT0 (h : Mark entry 0 setTWord 2331 y) :
    Mark middle 505 coastWord 2152 (frame y 540) ∧ Shared y 0 540 := by
  obtain ⟨k,r⟩ := h.travel setT (q:=0) (i:=78) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

private theorem setF0 (h : Mark entry 0 setFWord 2350 y) :
    Mark middle 505 coastWord 2152 (frame y 540) ∧ Shared y 0 540 := by
  obtain ⟨k,r⟩ := h.travel setF (q:=0) (i:=78) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

theorem coast486 (h : Mark middle 486 coastWord 2152 y) :
    Mark entry 972 approachWord 2331 (frame y 240) ∧ Shared y 540 240 := by
  obtain ⟨k,r⟩ := h.travel coast (q:=540) (i:=12) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

theorem coast505 (h : Mark middle 505 coastWord 2152 y) :
    Mark entry 991 approachWord 2331 (frame y 240) ∧ Shared y 540 240 := by
  obtain ⟨k,r⟩ := h.travel coast (q:=540) (i:=12) (by decide +kernel) (by decide)
  exact ⟨k.change (by decide +kernel),r⟩

theorem keepTEnd (h : Mark entry 0 keepTWord 2331 y) :
    Mark entry 991 approachWord 2331 (frame y 780) ∧ Shared y 0 780 := by
  obtain ⟨a,u⟩ := keepT0 h
  obtain ⟨b,v⟩ := coast505 a
  rw [← add] at b
  exact ⟨b,u.combine v⟩

theorem keepFEnd (h : Mark entry 0 keepFWord 2350 y) :
    Mark entry 972 approachWord 2331 (frame y 780) ∧ Shared y 0 780 := by
  obtain ⟨a,u⟩ := keepF0 h
  obtain ⟨b,v⟩ := coast486 a
  rw [← add] at b
  exact ⟨b,u.combine v⟩

theorem setTEnd (h : Mark entry 0 setTWord 2331 y) :
    Mark entry 991 approachWord 2331 (frame y 780) ∧ Shared y 0 780 := by
  obtain ⟨a,u⟩ := setT0 h
  obtain ⟨b,v⟩ := coast505 a
  rw [← add] at b
  exact ⟨b,u.combine v⟩

theorem setFEnd (h : Mark entry 0 setFWord 2350 y) :
    Mark entry 991 approachWord 2331 (frame y 780) ∧ Shared y 0 780 := by
  obtain ⟨a,u⟩ := setF0 h
  obtain ⟨b,v⟩ := coast505 a
  rw [← add] at b
  exact ⟨b,u.combine v⟩

end Rule30.Rotor.Front.Pulse
