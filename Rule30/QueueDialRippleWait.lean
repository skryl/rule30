import Rule30.QueueDialRippleSelect

/-! At the selected station send a pulse immediately, then another
after one or five subsequent arrivals. The pulse count is bounded
independently of the input. The separation is measured only here
in the proof. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def next (f : Stream) (t u : Nat) :=
  t<u ∧ f u≠none ∧ ∀j,t<j → j<u → f j=none

def wait (f : Stream) (t : Nat) : Nat → Nat → Prop
  | 0,u => u=t
  | k+1,u => ∃v,next f t v ∧ wait f v k u

variable {q : Nat} {f : Stream} (g : valid q f)
include g

theorem first (a u : Nat) : next f (date q a) u ↔ u=date q (a+1) := by
  have h := (order q a (a+1)).mpr (by omega)
  have l : f (date q (a+1))≠none := by
    obtain ⟨c,z⟩ := present (2^q*(a+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    rw [current g,show label q (a+1)=some c from z];simp
  constructor
  · rintro ⟨y,f1,f2⟩
    rcases Nat.lt_trichotomy u (date q (a+1)) with e|e|e
    · exact False.elim (f1 (between g a u y e))
    · exact e
    exact False.elim (l (f2 _ h e))
  rintro rfl;exact ⟨h,l,between g a⟩

theorem counted (a k u : Nat) : wait f (date q a) k u ↔ u=date q (a+k) := by
  induction k generalizing a with
  | zero => simp [wait]
  | succ k ih =>
    rw [wait]
    simp only [first g]
    constructor
    · rintro ⟨v,rfl,h⟩
      rw [show a+(k+1)=a+1+k by omega]
      exact (ih _).mp h
    intro h
    exact ⟨_,rfl,(ih _).mpr (by rw [h,show a+(k+1)=a+1+k by omega])⟩

omit g in
theorem apart (s q : Nat) (h : accepts root s q) (k u : Nat) :
    wait (layer root q) (6*s+q) k u ↔ u=6*s+q+6*(2^q*k) := by
  obtain ⟨a,e,_⟩ := (criterion ..).mp h
  rw [show 6*s+q=date q a by unfold date;omega,counted (network q),advance]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
