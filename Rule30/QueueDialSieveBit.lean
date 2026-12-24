import Rule30.QueueDialRidgeResult

/-! Keep just the first bit of each comparison packet, beginning
with the first positive age. An absent pulse is distinguished from
both values on the timed wire. There is no fresh-ray bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def bit : Light → Light
  | none => none
  | some c => if c=0 then some 1 else some 0

def wire (f : Stream) : Stream := fun t => bit (f t)

theorem binary (c : Light) : bit c=none ∨ bit c=some 0 ∨ bit c=some 1 := by
  cases c with
  | none => simp [bit]
  | some c => rw [bit];split <;> simp

theorem gap (c : Light) : bit c=none ↔ c=none := by
  cases c with
  | none => simp [bit]
  | some c => rw [bit];split <;> simp

def value (q a : Nat) := bit (Ripple.label q a)
def view (q a i : Nat) := value q (a-i)

theorem absent (q a : Nat) : value q a=none ↔ a=0 := by
  rw [value,gap]
  by_cases g : a=0
  · rw [g,Ripple.blank];simp
  obtain ⟨c,h⟩ := Ripple.present (2^q*a) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  rw [Ripple.label,h];simp [g]

theorem alternate (q : Nat) (e : q%3≠1) :
    bit (Ripple.tone q 0)≠bit (Ripple.tone q 1) := by
  simp only [Ripple.tone,bit]
  split <;> split <;> simp_all <;> omega

theorem pulse (q a : Nat) (e : q%3=1) (g : a%8=4) : value q a=some 1 := by
  rw [value,Ripple.four _ _ g,Ripple.tone,bit,if_pos (by omega)]

theorem multiple (q a : Nat) (e : q%3=1) (g : value q a=some 1) :
    0<a ∧ a%4=0 := by
  have l : a≠0 := by
    intro h
    rw [(absent _ _).mpr h] at g;contradiction
  rw [value] at g
  by_cases h : a%2=1
  · rw [Ripple.odd q a h,Ripple.tone,bit,if_neg (by omega)] at g;contradiction
  by_cases f : a%4=2
  · rw [Ripple.two q a f,Ripple.tone,bit,if_neg (by omega)] at g;contradiction
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
