import Rule30.CopperGuardSuffixObserver

/-!
A live gate outputs a permission bit on every physical tick.
Combining it with a stateless probe uses exactly the same state set.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}

open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)

structure Gate (m : Nat) where
  init : Word → Fin m
  step : Nat → Row → Fin m → Fin m × Bool

abbrev Probe := Nat → Row → Bool

variable (g : Gate m) (r : Probe) (L : Layout) (w : Word)

def state : Nat → Fin m
  | 0 => g.init w
  | t+1 => (g.step (L.clock w+t) (frame (L.code.row w) t) (state t)).1

def grants (t : Nat) := (g.step (L.clock w+t) (frame (L.code.row w) t) (state g L w t)).2

def monitor : Sensor m where
  init := g.init
  step a x i := let u := g.step a x i
                if u.2 && r a x then none else some u.1

def issued (t : Nat) := watch (monitor g r) (L.code.row w) (L.clock w) (g.init w) t
def selected (t : Nat) := grants g L w t && r (L.clock w+t) (frame (L.code.row w) t)

theorem timing (t : Nat) :
    issued g r L w t=some (state g L w t) ∨
    ∃ k, k<t ∧ selected g r L w k=true := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rcases ih with h|⟨k,a,b⟩
    · by_cases e : selected g r L w t=true
      · exact .inr ⟨t,by omega,e⟩
      left
      unfold issued at *
      rw [watch,h,Option.some_bind]
      exact if_neg e
    exact .inr ⟨k,by omega,b⟩

theorem detection :
    alarm (monitor g r) L w ↔ ∃t, grants g L w t=true ∧
      r (L.clock w+t) (frame (L.code.row w) t)=true := by
  constructor
  · rintro ⟨t,h⟩
    change issued g r L w t=none at h
    rcases timing g r L w t with a|⟨k,_,b⟩
    · rw [a] at h
      contradiction
    exact ⟨k,Bool.and_eq_true_iff.mp b⟩
  rintro ⟨t,b⟩
  have e : selected g r L w t=true := Bool.and_eq_true_iff.mpr b
  have live : issued g r L w t=none ∨ issued g r L w t=some (state g L w t) := by
    clear b e
    induction t with
    | zero => exact .inr rfl
    | succ t ih =>
      unfold issued at *
      rw [watch]
      rcases ih with h|h
      · rw [h]; exact .inl rfl
      rw [h,Option.some_bind]
      by_cases u : selected g r L w t=true
      · exact .inl (if_pos u)
      exact .inr (if_neg u)
  rcases live with h|h
  · exact ⟨t,h⟩
  refine ⟨t+1,?_⟩
  change issued g r L w (t+1)=none
  unfold issued at *
  rw [watch,h,Option.some_bind]
  exact if_pos e

end Rule30.Copper.GuardSuffix
