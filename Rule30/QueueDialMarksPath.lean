import Rule30.QueueDialMarksStep

/-! Each step begins on the row that closed its predecessor.
No new instruction begins when the finite controller has
reached a halt label. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Two (Config Instr)

variable {Q : Type}

def path (x : Row) (p : Q → Instr Q) (s : Nat) (m : Config Q) : Nat → Nat → Config Q → Prop
  | 0,t,v => t=s ∧ v=m
  | k+1,t,v => ∃u z,move x p s m u z ∧ path x p u z k t v

def date (n : Nat) (p : Q → Instr Q) (s : Nat) (c : Config Q) : Nat → Nat
  | 0 => s
  | k+1 => date n p (finish n p s c) (Two.step p c) k

def active (p : Q → Instr Q) (c : Config Q) (k : Nat) :=
  ∀i<k,¬Two.stopped p (iterateSource (Two.step p) c i)

theorem forward (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    active p c (k+1) ↔ ¬Two.stopped p c ∧ active p (Two.step p c) k := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun i e => h (i+1) (by omega)⟩
  rintro ⟨a,h⟩ i l
  cases i with
  | zero => exact a
  | succ i => exact h i (by omega)

variable (n : Nat) (j : Int) (p : Q → Instr Q)

theorem invariant (s : Nat) (c : Config Q) (k t : Nat) (v : Config Q) :
    path (field n j) p s (marks c) k t v ↔ active p c k ∧ t=date n p s c k ∧
      v=marks (iterateSource (Two.step p) c k) := by
  induction k generalizing s c with
  | zero => simp [path,date,active,iterateSource]
  | succ k ih =>
    rw [path,forward,date,iterateSource]
    constructor
    · rintro ⟨u,z,g,h⟩
      obtain ⟨a,rfl,rfl⟩ := (step ..).mp g
      obtain ⟨b,f,e⟩ := (ih _ _).mp h
      exact ⟨⟨a,b⟩,f,e⟩
    rintro ⟨⟨a,b⟩,f,e⟩
    exact ⟨_,_,(step ..).mpr ⟨a,rfl,rfl⟩,(ih _ _).mpr ⟨b,f,e⟩⟩

theorem increasing (s : Nat) (c : Config Q) (k : Nat) :
    date n p s c k < date n p s c (k+1) := by
  induction k generalizing s c with
  | zero => exact later n p s c
  | succ k ih => exact ih _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
