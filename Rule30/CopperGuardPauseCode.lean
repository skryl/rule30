import Rule30.CopperGuardPause

/-!
Only finitely many offsets of a hold pulse in a long blank
interval can matter. Keep its exact offset below the threshold
and its residue class thereafter.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

variable {α : Type} {m : Nat}

def index (m a : Nat) := if a<m then a else m+(a-m)%cycle m

theorem bound (m a : Nat) : index m a<m+cycle m := by
  have := Nat.mod_lt (a-m) (positive m)
  unfold index
  split <;> omega

theorem small (m a : Nat) : index m a≤a := by
  have := Nat.mod_le (a-m) (cycle m)
  unfold index
  split <;> omega

def label (m a : Nat) : Fin (m+cycle m) := ⟨index m a,bound m a⟩

theorem residue (m a : Nat) : a=index m a+cycle m*((a-m)/cycle m) := by
  have := Nat.mod_add_div (a-m) (cycle m)
  unfold index
  split <;> omega

variable (b : Bound α m) (f g : α → α)
include b

theorem before (x : α) (a : Nat) :
    iterateSource f x a=iterateSource f x (index m a) := by
  by_cases h : a<m
  · rw [index,if_pos h]
  have q : m≤index m a := by rw [index,if_neg h];omega
  exact (congrArg (iterateSource f x) (residue m a)).trans (repeated b f x q _)

theorem balance (x : α) (a : Nat) :
    iterateSource f (g (iterateSource f x a)) m=
      iterateSource f (g (iterateSource f x (index m a))) (m+(a-index m a)) := by
  rw [before b f x a,show a-index m a=cycle m*((a-m)/cycle m) by
        have := residue m a;omega,repeated b f _ (Nat.le_refl _) _]

end Rule30.Copper.GuardPause
