import Rule30.TrackChimeDividerGate

/-! The whole output train of writer i is the input train for
writer i+1. The gates only use incoming pulses, a latched choice
and the local active flag. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word line cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

def stamp (i : Nat) := Ray.launchAt p w Drum.once i
def span (i : Nat) := Drum.tail (Cone.half p w i) (line p w i)
def Good (i : Nat) (f : Wire) := Train f (stamp p w i) (span p w i)

def gate (u : Nat) (a : Word) (b : Option Bool) (f : Wire) :=
  delay (Sieve.stream p w u) (filter a b f) (Sieve.count b)

theorem ready (i : Nat) :
    Cone.half p w i*2^Ray.depth (line p w i).head? ∣ stamp p w i := by
  obtain ⟨a,z,_⟩ := Sieve.exponent p w Drum.once i
  rw [stamp,z,Sieve.index,Nat.pow_add,←Sieve.scale]
  exact Nat.dvd_mul_right _ _

theorem exactPeriod (i : Nat) :
    ∀m,Sieve.stream p w (Sieve.duration p w i) m=true ↔
      Cone.half p w i*2^Ray.depth (line p w i).head? ∣ m := by
  intro m
  rw [Sieve.frequency,Sieve.index,Nat.pow_add,←Sieve.scale]

theorem nextTime (i : Nat) :
    let a := p.rules (cursor p i)
    let u := line p w i
    let b := u.head?
    stamp p w i+delayBits a b*span p w i+Sieve.count b*(Cone.half p w i*2^Ray.depth b)=
      stamp p w (i+1) := by
  dsimp only
  rw [span,Nat.add_assoc,accounting,stamp,stamp,Drum.upcoming]
  simp only [HiddenTile.Ivy.Fifo.table,Nat.add_assoc]

theorem nextPeriod (i : Nat) :
    multiplier (p.rules (cursor p i)) (line p w i).head?*span p w i=span p w (i+1) := by
  rw [span,span,HiddenTile.Ivy.Fifo.tick,Drum.scaling,Drum.size]
  rfl

theorem relay (i : Nat) {f : Wire} (h : Good p w i f) :
    Good p w (i+1) (gate p w (Sieve.duration p w i)
      (p.rules (cursor p i)) (line p w i).head? f) := by
  have m := multiple (Cone.half p w i) (p.rules (cursor p i)) (line p w i)
  have s := Nat.mul_pos (show 0<Cone.half p w i by have := Cone.large p w i;omega)
    (Nat.two_pow_pos (Ray.depth (line p w i).head?))
  have e := slow s (exactPeriod p w i)
    (selected (p.rules (cursor p i)) (line p w i).head? h)
    (Nat.dvd_add (ready p w i) m.1) m.2 (Sieve.count (line p w i).head?)
  have t := nextTime p w i
  dsimp only at t
  rw [t,nextPeriod] at e
  exact e

end Rule30.TrackChime.Divider
