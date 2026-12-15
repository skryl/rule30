import Rule30.CompassBellCrestTempoFieldCarryRondoSound

/-! A single fixed reader suffices for arbitrary launching distance and arbitrarily late first delivery. Its first marker determines the exact oscillator failure. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Compare (base origin)
open Carol (time place distance slot date Band)
open Watched.Control.Seven.Edge.Sound (Break)

def inlet (j : Nat) := time j+1168+129*(distance j-1)
def stamp (j : Nat) := inlet j+24

variable {x : Row} {j n : Nat}

theorem standby (t : Nat) : Lower (run base t) 41 (t+12) := by
  have h := Canal.Fork.westward (Watched.Control.Seven.Edge.Sound.Port.restored 1 t) 12
  exact h

theorem absent (t : Nat) : pins 0 (run base t)≠key := missing (standby t)

theorem chime (n : Nat) :
    Wired (Canal.Chime.board (13*(n+1)) true) (1168+129*(13*n+12)) := by
  obtain ⟨r,p⟩ := Canal.Chime.packet (13*(n+1))
  have v := (initial r p).travel (13*n+12)
  rw [show Canal.site (13*(n+1))-41*↑(13*n+12:Nat)=41 by unfold Canal.site;omega] at v
  have w := Canal.Fork.westward (Canal.Chime.base (13*(n+1)) true) (13*(n+1))
  rw [show Canal.site (13*(n+1))-41*↑(13*(n+1):Nat)=0 by unfold Canal.site;omega] at w
  exact ⟨w.phase (by omega),v,by omega⟩

theorem localArrival (a : Band x j true) : Arrival (run x (time j)) (place j) 1168 := by
  obtain ⟨r,p⟩ := Canal.Chime.packet (distance j)
  rw [Carol.position] at r p
  exact initial ((a.hot.trim (by omega)).trace r) (p.copy ((a.hot.move 1168).trim (by omega)))

theorem distancePos (j : Nat) : 0<distance j := by
  unfold distance Carol.rank Beacon.depth
  omega

theorem stationIn (j : Nat) : place j-41*↑(distance j-1:Nat)=41 := by
  have := distancePos j
  rw [←Carol.position];unfold Canal.site;omega

theorem dates (j : Nat) : date j=stamp j+106 := by
  have := distancePos j
  unfold date stamp inlet distance Carol.rank at *
  omega

theorem wired (a : Band x j true) : Wired x (inlet j) := by
  have q := (localArrival a).travel (distance j-1)
  rw [stationIn] at q
  have d := distancePos j
  refine ⟨Beacon.Past.lower a.before,⟨?_,?_⟩,?_⟩
  · intro t l
    by_cases h : t<time j
    · have g := Beacon.Past.guard (t:=t) a.before (by unfold time at h;omega)
      exact ⟨_,(g.trim (by decide : (41:Int)≤435)).copy (standby t)⟩
    rw [show t=time j+(t-time j) by omega,run_add]
    exact q.1 _ (by unfold inlet at l;omega)
  · rw [inlet,show time j+1168+129*(distance j-1)=time j+(1168+129*(distance j-1)) by omega,run_add]
    exact q.2
  unfold inlet time Beacon.epoch distance Carol.rank at *
  omega

theorem detected (a : Band x j true) :
    First x 0 (stamp j) ∧ Break x (stamp j+106) :=
  ⟨(wired a).first,(wired a).loss⟩

end Rule30.ForwardLoom.Rondo
