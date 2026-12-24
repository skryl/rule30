import Rule30.QueueDialSieveCascade

/-! The same binary histories tell the query when it has reached an
unused station and supply the single bit to keep for its return.
One missing older pulse also identifies the empty command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def recent (f : Stream) (s q : Nat) := past (net f q) (6*s+q)
def unused (f : Stream) (s q : Nat) := recent f s q 0=none
def virgin (f : Stream) (s q : Nat) := unused f s q ∧ ∀r<q,¬unused f s r

def store (f : Stream) (s q : Nat) :=
  let h := recent f s q
  (h 0).isSome && !gate q h

theorem missing (s q i : Nat) (p : 0<s) :
    recent feed s q i=none ↔ Ridge.prior s q≤i := by
  rw [recent,chain,historyAt _ _ p,view,absent];omega

theorem emptySlot (s q : Nat) (p : 0<s) : unused feed s q ↔ Ridge.unused root s q := by
  rw [unused,missing _ _ _ p,Ridge.detectable _ _ p]
  have h := Ridge.bounds s q p
  constructor
  · intro g
    rw [show Ridge.prior s q=0 by omega,Nat.mul_one] at h;exact h.2
  intro e
  by_cases l : 0<Ridge.prior s q
  · have := Nat.le_mul_of_pos_right (2^q) l;omega
  omega

theorem reached (s q : Nat) (p : 0<s) : virgin feed s q ↔ Ridge.virgin root s q := by
  simp only [virgin,Ridge.virgin,emptySlot s _ p]

theorem recorded (s q : Nat) (p : 0<s) :
    (store feed s q).toNat=(Ridge.saved root s q).toNat := by
  dsimp only [store]
  rw [Ridge.stored _ _ p,recent,chain,historyAt s q p]
  by_cases e : Ridge.prior s q=0
  · rw [e,show view q 0 0=none from (absent q 0).mpr rfl];rfl
  have l : (view q (Ridge.prior s q) 0).isSome=true := by
    have h : view q (Ridge.prior s q) 0≠none :=
      fun y => e ((absent q (Ridge.prior s q)).mp y)
    cases g : view q (Ridge.prior s q) 0 with
    | none => contradiction
    | some c => rfl
  rw [l,Bool.true_and]
  have f := passes q (Ridge.prior s q) (by omega)
  cases h : gate q (view q (Ridge.prior s q)) <;>
    rw [h] at f <;> simp at f ⊢ <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
