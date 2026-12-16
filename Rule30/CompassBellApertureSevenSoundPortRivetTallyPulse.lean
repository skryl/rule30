import Rule30.CompassBellApertureSevenSoundPortRivetTallyWire
import Rule30.CompassBellApertureSevenSoundPortRivetTallyAligned

/-! Both positive contact words reach the next western station
with exactly the same regenerated packet. Every earlier tick
is dark. An arbitrary eastern continuation is permitted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

variable {x : Row} {d : Int} {m : Bool} {p : Data} {s t : Nat}

theorem westTrace (h : trace x d s t) : trace x (d-41) (s+1) t := by
  refine ⟨?_,h.2.west.phase (by omega)⟩
  intro i l
  have z := (h.1 i l).1
  exact ⟨z.west.phase (by omega),z.behind⟩

theorem Contact.place (h : Contact x d m true) : (entry m).holds x (d-41) := by
  have a : ∀i : Fin 41,(0x13f683f2b4d:Nat).testBit i.val=ground 8 (40-i.val) :=
    by decide +kernel
  have l : Has x (d-41+1) 41 0x13f683f2b4d := by
    intro i u
    rw [show d-41+1+↑i=d-↑(40-i:Nat) by omega,h.lower]
    exact a ⟨i,u⟩
  have u := h.code
  rw [show d+1=d-41+1+↑(41:Nat) by omega] at u
  cases m
  · exact ⟨2,by decide,l.append u⟩
  exact ⟨20,by decide,l.append u⟩

theorem Contact.packet (h : Contact x d m true) :
    trace x (d-41) 9 132 ∧ Pulse (run x 132) (d-41) := by
  have a := linkCheck (ys:=rest) (connect m) (by rw [length];exact common)
  have b := verified h.lower.west h.place a
  rw [List.length_append,length,List.length_cons,extent] at b
  exact ⟨b.1,b.1.2.phase (by decide),b.2⟩

theorem Control.transmit (h : Control x d p true) :
    trace x (d-41) 4 137 ∧ Pulse (run x 137) (d-41) := by
  obtain ⟨s,t⟩ := h.contact
  obtain ⟨u,v⟩ := t.packet
  rw [←run_add] at v
  exact ⟨joinTrace (westTrace s) u (by decide),v⟩

theorem Control.silent (h : Control x d p false) : Off x d :=
  h.contact.1.off h.contact.2.off

theorem Start.transmit (h : Start x d p) (u : unequal p=true) :
    trace x (d-41) 9 158 ∧ Pulse (run x 158) (d-41) := by
  obtain ⟨s,t⟩ := h.contact
  rw [u] at t
  obtain ⟨a,b⟩ := t.packet
  rw [←run_add] at b
  exact ⟨joinTrace (westTrace s) a (by decide),b⟩

theorem Start.silent (h : Start x d p) (u : unequal p=false) : Off x d := by
  obtain ⟨a,b⟩ := h.contact
  rw [u] at b
  exact a.off b.off

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
