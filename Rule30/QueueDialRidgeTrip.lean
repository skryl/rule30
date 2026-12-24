import Rule30.QueueDialRidgeBack

/-! A trip has one turn and no distant reflecting wall. At the turn
take the first local pulse on or after arrival, then k further ones.
The descending waits exactly restore the phase of the original
query, giving a delay of (k+2) times the turn station's period. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def trip (x : Row) (s q k u : Nat) :=
  ∃a t,align x s q a ∧ wait (layer x q) a k t ∧ back x s q t u

theorem turns (s q k : Nat) (p : 0<s) :
    Ripple.date q (prior s q+1+k)=turn (s+2^q*(k+2)) q := by
  rw [turn,offset s q _ p]
  congr 1;omega

theorem timed (s q k u : Nat) (p : 0<s) :
    trip root s q k u ↔ u=s+2^q*(k+2) := by
  have g := returned s (s+2^q*(k+2)) q (k+2) u p rfl (by omega)
  constructor
  · rintro ⟨a,t,e,w,b⟩
    rw [aligned s q a p] at e
    subst a
    rw [Ripple.counted (network q),turns _ _ _ p] at w
    subst t;exact g.mp b
  intro h
  exact ⟨_,_,(aligned s q _ p).mpr rfl,
    (Ripple.counted (network q) _ _ _).mpr (turns _ _ _ p).symm,g.mpr h⟩

theorem after (s q k u : Nat) (p : 0<s) (g : trip root s q k u) : s<u := by
  rw [(timed s q k u p).mp g]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
