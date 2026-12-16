import Rule30.CompassBellApertureSevenSoundPortRivetPinPanel

/-! Five ticks to a pulse on high. On low a seven-tick guard
closes the aperture permanently, even with no guard bit
between the initial pin and its eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin
open Ballot

variable {x : Row} {b : Int} {r : Bool}

theorem Contact.matches (h : Contact x b r) : Gate.Match x b (width r) 6 (code r) := by
  intro i g
  by_cases l : i≤b
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i=b-↑j := ⟨(b-i).toNat,by omega⟩
    rw [h.1,lower]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
  rw [upper,h.2 _ (by omega)]

theorem Contact.send (h : Contact x b true) :
    trace x b 6 5 ∧ Pulse (run x 5) b :=
  h.matches.emit (by decide +kernel) (by decide)

theorem Contact.lock (h : Contact x b false) :
    trace x b 6 7 ∧ Locked (run x 7) b 13 :=
  h.matches.lock (by decide +kernel) (by decide)

theorem Contact.off (h : Contact x b false) : Off x b :=
  h.lock.1.off h.lock.2.forever

theorem Ready.field (h : Ready x b) : Lower (run x 34) b 8 := by
  have c := h.contact
  rw [show 34=32+2 by decide,run_add]
  cases v : x (b+34) <;> rw [v] at c
  · exact (c.lock.1.1 2 (by decide)).1
  exact (c.send.1.1 2 (by decide)).1

theorem Ready.signal (h : Ready x b) (g : x (b+34)=true) (n : Nat) :
    Pulse (run x (37+129*n)) (b-41*↑n) ∧
    ∀t : Nat,32≤t → t<37+129*n → ¬hit (run x t) (b-41*↑n) := by
  have c := h.contact
  rw [g] at c
  have a := deliver c.send.1 c.send.2 n
  refine ⟨?_,fun t l r=>?_⟩
  · rw [show 37+129*n=32+(5+129*n) by omega,run_add]
    exact a.2
  rw [show t=32+(t-32) by omega,run_add]
  exact a.1.2 _ (by omega)

theorem Ready.silent (h : Ready x b) (g : x (b+34)=false) (n t : Nat)
    (l : 32≤t) : ¬hit (run x t) (b-41*↑n) := by
  have c := h.contact
  rw [g] at c
  rw [show t=32+(t-32) by omega,run_add]
  exact c.off _ _

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
