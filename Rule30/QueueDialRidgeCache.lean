import Rule30.QueueDialRidgePhase

/-! A passing query stores one bit locally. This bit records whether
the preceding color was held at this station. Empty history detects
the first unused station. Neither operation uses a numerical clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def look (x : Row) (s q : Nat) := history (layer x q) (6*s+q)

def unused (x : Row) (s q : Nat) := (look x s q).first=none

def saved (x : Row) (s q : Nat) :=
  let h := look x s q
  h.first.isSome && !Ripple.pass q h.first h.third

theorem before (s q : Nat) (p : 0<s) :
    look root s q=history (layer root q) (Ripple.date q (prior s q+1)) := by
  obtain ⟨y,l⟩ := slot s q p
  exact (Ripple.stable _ _ _ l (fun t a b =>
    Ripple.between (network q) (prior s q) t (by omega) b)).symm

theorem old (s q : Nat) (p : 0<s) :
    let a := prior s q
    (look root s q).first=Ripple.label q a ∧
    (look root s q).third=Ripple.label q (a-2) := by
  rw [before s q p,Ripple.memory (network q)]
  dsimp only
  rw [show prior s q+1-1=prior s q by omega,
    show prior s q+1-3=prior s q-2 by omega]
  exact ⟨rfl,rfl⟩

theorem detectable (s q : Nat) (p : 0<s) :
    unused root s q ↔ s≤2^q := by
  rw [unused,(old s q p).1]
  have h := bounds s q p
  by_cases e : prior s q=0
  · rw [e,Ripple.blank]
    rw [e,Nat.mul_one] at h;exact iff_of_true rfl h.2
  obtain ⟨c,y⟩ := Ripple.present (2^q*prior s q)
    (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have := Nat.le_mul_of_pos_right (2^q) (show 0<prior s q by omega)
  rw [Ripple.label,y]
  exact iff_of_false (by simp) (by omega)

theorem stored (s q : Nat) (p : 0<s) :
    (saved root s q).toNat=prior s q%2 := by
  dsimp only [saved]
  rw [(old s q p).1,(old s q p).2]
  by_cases e : prior s q=0
  · rw [e,Ripple.blank];rfl
  obtain ⟨c,y⟩ := Ripple.present (2^q*prior s q)
    (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have h : (Ripple.label q (prior s q)).isSome=true := by rw [Ripple.label,y];rfl
  rw [h,Bool.true_and]
  have f := Ripple.gate q (prior s q) (by omega)
  cases splitB : Ripple.pass q (Ripple.label q (prior s q)) (Ripple.label q (prior s q-2)) <;>
    rw [splitB] at f <;> simp at f ⊢ <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
