import Rule30.CompassBellApertureSevenSoundPortRivetTallyVerdict

/-! The sender and remote receiver both have first-loss
alarms and vertical alarms. Their delays differ by exactly
1,677 ticks for every period of the spatial separation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def station (n : Nat) : Int := 533*↑(n+1:Nat)
def steps (n : Nat) := 13*(n+1)-1
def laps (n : Nat) := 129*(n+1)
def nearby (y : Nat → Row) (d : Int) := fun i=>near (y i) d

variable {x : Row} {d : Int} {m g : Bool} {n : Nat} {y : Nat → Row}

theorem Orbit.sender (h : Orbit y d m g) : Clock (nearby y d) := by
  refine ⟨?_,h.contact.localReady.1,?_⟩
  · intro t l i
    rw [nearby,near,show d+(0-↑i)=d-↑i by omega,h.before _ l]
  intro t
  simp only [nearby,h.law,nearRun]

theorem Orbit.senderVerdict (h : Orbit y d m g) : Verdict (nearby y d) 0 g := by
  cases g with
  | true =>
    exact h.sender.ring (h.sender.contact.loss
      ⟨fun _ l=>by omega,h.contact.localReady.2⟩)
  | false =>
    apply h.sender.rest
    apply (Reef.quietOf h.sender.contact ?_).1
    intro t
    have e := h.contact.off 0 t
    rw [nearby,nearRun]
    simpa [near,hit] using e

theorem west (n : Nat) : station n-41*↑(steps n)=41 := by
  unfold station steps;omega

theorem untouched (h : Lower x (station n) 8) : Reef.Fresh x := by
  have e := Fork.westward h (steps n)
  rw [west] at e
  exact Reef.normal (e.phase (by unfold steps;omega))

theorem Orbit.receiver (h : Orbit y (station n) m g) : Clock y := by
  refine ⟨?_,(untouched h.contact.lower).toReady,h.law⟩
  intro t l
  have a := Fork.westward (h.before t l) (13*(n+1))
  rw [show station n-41*↑(13*(n+1):Nat)=0 by unfold station;omega] at a
  exact a.phase (by omega)

theorem Contact.arrival (h : Contact x (station n) m true) :
    Canal.First x 0 (13*laps n+3) ∧ Pulse (run x (13*laps n+3)) 0 := by
  have b := deliver h.packet.1 h.packet.2 (steps n)
  rw [show station n-41-41*↑(steps n)=0 by have := west n;omega,
    show 132+129*steps n=13*laps n+3 by unfold steps laps;omega] at b
  exact b

theorem Orbit.receiverVerdict (h : Orbit y (station n) m g) : Verdict y (laps n) g := by
  cases g with
  | true =>
    have u := h.receiver.contact
    exact h.receiver.ring (u.loss (u.receives.mp h.contact.arrival.1))
  | false =>
    apply h.receiver.rest
    have u := h.contact.off (13*(n+1))
    rw [show station n-41*↑(13*(n+1):Nat)=0 by unfold station;omega] at u
    exact (Reef.quietOf h.receiver.contact u).1

def Both (y : Nat → Row) (n : Nat) (g : Bool) :=
  Verdict (nearby y (station n)) 0 g ∧ Verdict y (laps n) g

theorem Orbit.both (h : Orbit y (station n) m g) : Both y n g :=
  ⟨h.senderVerdict,h.receiverVerdict⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
