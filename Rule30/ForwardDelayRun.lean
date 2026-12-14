import Rule30.ForwardDelayEvent

/-!
The tested command index is only a finite trial bound. One command
moves the sensor to the next starting view and updates three timing
units from a finite slot and the raw reading. There is no elapsed-time
register, address table, saved input, or deferred appendant.
-/
namespace Rule30.ForwardDelay
open Rotor.Front.Pair.Compass
open Queue (panel code data)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardSlice (Device device)
open ForwardQueue (goal Within)

/-- The sensor is read at the present command before any update. -/
def check (d : Device) (m : Option Nat) : Rig → Nat → Bool
  | s,0 => s.vote m
  | s,n+1 =>
    s.vote m || match s.sense.value with
      | none => false
      | some b => check d m (s.advance d b) n

def trial (size d : Nat) (x : Row) (v : Nat) (m : Option Nat) :=
  let table := setup size d x
  check table m (arm table v x)

def detect (size d B : Nat) (x : Row) (m : Option Nat) :=
  trial size d x (magnitude x B) m

variable {p : Program} {v : Config p} {s : Rig} {w : Word} {B : Nat}

theorem Active.exact (h : Active v s) (m : Option Nat) (n : Nat) :
    check (device p) m s n=true ↔ Within m v n := by
  induction n generalizing s v with
  | zero => rw [check,h.detect,ForwardQueue.now]
  | succ n ih =>
    rw [check,Bool.or_eq_true,h.detect]
    cases u : s.sense.value with
    | some b =>
      dsimp only
      rw [ih (h.moved u),ForwardQueue.onward]
    | none =>
      have e : v.tape.head?=none := h.head.symm.trans u
      simp [Within,ForwardSlice.silent e]
      exact fun _ => ⟨0,Nat.zero_le _⟩

theorem byStep (g : Span.covers ((code p).row w) B) (m : Option Nat) (n : Nat) :
    detect p.size (data p).length B ((code p).row w) m n=true ↔
      Within m (initial p w) n := by
  rw [detect,trial,initialScale g,header]
  exact (ready p w).exact m n

theorem observed (g : Span.covers ((code p).row w) B) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔
      ∃ n, detect p.size (data p).length B ((code p).row w) m n=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(byStep g m n).mpr ⟨n,Nat.le_refl _,h⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨k,_,v⟩ := (byStep g m n).mp h
  exact ⟨k,v⟩

end Rule30.ForwardDelay
