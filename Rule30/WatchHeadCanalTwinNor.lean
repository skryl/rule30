import Rule30.WatchHeadCanalTwinNorTable

/-! A NOR output panel for any completed Twin station. The panel
uses both saved bits and requires no control of any higher cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Packet
open ForwardLoom.Braid.Trio (stored)
open Rule30.CyclicScan.Twin (Bits)
open TwinGate.Rail (closes blocked)
set_option Elab.async false

def Ready (x : Row) (b : Int) (z : Bits) :=
  Lower x b 11 ∧ Has x (b+1) 22 panel ∧ Has x (b+23) 11 (stored z.1 z.2 true)

def accepts (z : Bits) := !(z.1 || z.2)

variable {x : Row} {b : Int} {z : Bits}

theorem Ready.initialized (h : Ready x b z) : (initial z.1 z.2).holds x b := by
  have u := h.2.2
  rw [show b+23=b+1+↑(22:Nat) by omega] at u
  have w := h.2.1.append u
  rcases z with ⟨a,c⟩
  cases a <;> cases c
  · exact ⟨12,by decide,w⟩
  · exact ⟨14,by decide,w⟩
  · exact ⟨44,by decide,w⟩
  exact ⟨46,by decide,w⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem checkedOn :
    check 11 (initial false false) (passage false false)=true ∧
    (passage false false).length=78 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem checkedOff : ∀a c : Bool,accepts (a,c)=false →
    closes 11 (initial a c) (passage a c)=true ∧
    (passage a c).length=48 := by decide +kernel

theorem Ready.on (h : Ready x b z) (a : accepts z=true) :
    trace x b 11 78 ∧ Pulse (run x 78) b := by
  have q : z=(false,false) := by
    rcases z with ⟨u,v⟩;cases u <;> cases v <;> first | rfl | contradiction
  subst z
  have e := verified h.1 h.initialized checkedOn.1
  rw [checkedOn.2] at e
  exact ⟨e.1,e.1.2.phase (by decide),e.2⟩

theorem Ready.off (h : Ready x b z) (a : accepts z=false) : Off x b :=
  blocked h.1 h.initialized (checkedOff _ _ a).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
