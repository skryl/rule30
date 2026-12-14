import Rule30.CompassShuttleFind

/-!
For any nonempty appendant, the increment at the scale of the old
last symbol is even and independent of that symbol. A single
program constant suffices for the duration of the leftward run.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open Ring (body digit scale launch)

def half (v : Word) := (body (false::v)-202)/2

theorem added (v : Word) (h : v≠[]) :
    6<half v ∧ ∀ b, body [b]+2*half v=body (b::v) := by
  have a := Ring.large h
  have u := Ring.digits false v.head?
  have z := Ring.grows false h
  have e := (Ring.shape (false::v)).2
  unfold half
  constructor
  · rw [body] at e z ⊢;omega
  intro b
  rw [Ring.weight,body,body]
  have f : digit b v.head?=digit false v.head?+2*b.toNat := by simp [digit]
  rw [f]
  rw [body] at e z
  omega

theorem offset (j : Nat) (u : Word) (b : Bool) {v : Word} (h : v≠[]) :
    launch j (u++[b])+2*(scale (j+u.length)*half v)=launch j (u++b::v) := by
  obtain ⟨d,_,_,p⟩ := Ring.split j u b
  rw [p [],p v,←(added v h).2 b,Nat.mul_add,Nat.mul_left_comm 2]
  omega

theorem long (k : Nat) {v : Word} (h : v≠[]) :
    scale k*6<scale k*half v :=
  Nat.mul_lt_mul_of_pos_left (added v h).1 (Ring.positive _)

end Rule30.Rotor.Front.Pair.Compass.Shuttle
