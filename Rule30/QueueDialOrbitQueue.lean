import Rule30.QueueDialOrbitAppend

/-! Each symbol of a fixed rule independently reacquires the rear
from the next arriving records. The rear size is used only in
the proof, never passed between appends. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "root" => Beacon.code.row []

def write (x : Row) : Word → Nat → Nat → Prop
  | [],s,t => t=s
  | b::w,s,t => ∃u,burst x s b u ∧ write x w u t

theorem causal (x : Row) (w : Word) (s t : Nat) (g : write x w s t) : s≤t := by
  induction w generalizing s with
  | nil => rw [write] at g;omega
  | cons b w ih =>
    obtain ⟨u,f,h⟩ := g
    exact Nat.le_trans (Nat.le_of_lt (forward x s b u f)) (ih u h)

theorem added (j : Nat) (v : Word) (b : Bool) :
    release j (v++[b])=release j v+Pin.span j v*(4+2*b.toNat) := by
  rw [release,Queue.append,body,body,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm,
    Nat.mul_add,release,Pin.span,Nat.pow_add,←Nat.mul_assoc]
  rfl

theorem written (n : Nat) (v w : Word) (t : Nat) :
    write root w (release (3*n) v) t ↔ t=release (3*n) (v++w) := by
  induction w generalizing v with
  | nil => simp [write]
  | cons b w ih =>
    rw [write]
    simp only [appended,←added]
    constructor
    · rintro ⟨u,rfl,h⟩
      simpa using (ih (v++[b])).mp h
    intro h
    exact ⟨_,rfl,(ih _).mpr (by simpa using h)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
